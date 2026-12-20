"""Test the distance from each fixed six-letter core to outside codes."""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from time import perf_counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify120 import GROUP as ACTIONS, CORES, transform, require, indices as bits


def image(w, op):
    table, step = op
    return w.translate(table)[::step]


def signatures(x):
    for i in range(len(x)):
        yield x[:i] + x[i+1:]
        for j in range(i+1, len(x)):
            yield x[:i] + "." + x[i+1:j] + "." + x[j+1:]


def alpha_solver(closed):
    @lru_cache(maxsize=240000)
    def alpha(live):
        if not live:
            return 0
        part = todo = live & -live
        while todo:
            v = (todo & -todo).bit_length()-1
            added = closed[v] & live & ~part
            todo = (todo & (todo-1)) | added
            part |= added
        if part != live:
            return alpha(part) + alpha(live ^ part)
        high = 0
        for v in bits(live):
            size = (closed[v] & live).bit_count()
            if size <= 2:
                return 1 + alpha(live & ~closed[v])
            if size > high:
                pivot, high = v, size
        return max(1 + alpha(live & ~closed[pivot]), alpha(live ^ (1 << pivot)))
    return alpha


def permute(mask, shift):
    return sum(1 << shift[i] for i in bits(mask))


def images(words, group):
    rank = {v: i for i, v in enumerate(words)}
    return [[rank[image(w, op)] for w in words] for op in group]


def outside(core, radius):
    started = perf_counter()
    require(1 <= radius <= 15, "radius")
    old = sorted(core)
    group = [op for op in ACTIONS if transform(core, op) == core]
    old_images = images(old, group)
    labels = {s: 1 << i for i, w in enumerate(old) for s in signatures(w)}
    require(len(labels) == sum(len(set(signatures(x))) for x in core), "core distances")
    free, paid = [], []
    for w in map("".join, product("0123", repeat=6)):
        if w in core:
            continue
        mask = 0
        for s in signatures(w):
            mask |= labels.get(s, 0)
        if not mask:
            free.append(w)
        elif mask.bit_count() <= radius:
            paid.append((mask.bit_count(), w, mask))
    paid.sort()
    free_images = images(free, group)
    keys = defaultdict(int)
    for i, w in enumerate(free):
        for s in signatures(w):
            keys[s] |= 1 << i

    def conflicts(w, table):
        mask = 0
        for s in signatures(w):
            mask |= table.get(s, 0)
        return mask

    alpha = alpha_solver([conflicts(w, keys) for w in free])
    all_free = (1 << len(free))-1
    cap = alpha(all_free)
    require(len(core)+cap == 120, "core optimum")
    bans = [conflicts(w, keys) for _, w, _ in paid]
    keys.clear()
    units = [1 << i for i in range(len(paid))]
    for i, (_, w, _) in enumerate(paid):
        for s in signatures(w):
            keys[s] |= units[i]
    bad = [conflicts(w, keys) for _, w, _ in paid]
    keys.clear()
    shifts = images([w for _, w, _ in paid], group)
    minimum = list(map(min, zip(*shifts)))
    block = [m for _, _, m in paid]
    incident = [[] for _ in old]
    for i, m in enumerate(block):
        for j in bits(m):
            incident[j].append(i)

    # Each slot has five bits. On an incidence row for j charge all
    # blockers except j. At lookup time add back the previously paid
    # blockers. A top bit is set iff the remaining cost fits. Slot values
    # stay between 1 and 31, so adjacent slots cannot affect each other.
    lookup = []
    for j, row in enumerate(incident):
        shared = [0]*len(old)
        ones = init = 0
        for q, i in enumerate(row):
            slot = 1 << (5*q)
            ones |= slot
            init |= (17-paid[i][0])*slot
            for z in bits(block[i] ^ (1 << j)):
                shared[z] |= slot
        lookup.append(([init+ones*c for c in range(radius+1)], ones << 4, shared, row))

    def rejected(picked):
        forbidden=0
        for i in bits(picked):
            forbidden|=bad[i]
        return forbidden

    nodes, positive, neutral = 0, [], 0
    excluded = bytearray(len(paid))
    def visit(used, once, blocked, lost, h, picked):
        nonlocal nodes, neutral
        nodes += 1
        b = used.bit_count()
        require(b <= radius, "blocker budget")
        if (not once or h == 1) and h >= b:
            cost = cap-alpha(all_free ^ lost)
            require(h-b < cost, "single component meets bound")
            if h == b:
                neutral += 1
            else:
                positive.append((b, h-b, used, lost, picked))
        # A singly covered old word needs a second neighbor. If all are
        # covered twice, any extension that keeps the component connected
        # has to touch the set already reached.
        take = once & -once if once else used
        undo = []
        while take:
            bit = take & -take
            take ^= bit
            base, top, shared, row = lookup[bit.bit_length()-1]
            score = base[radius-b]
            other = used ^ bit
            while other:
                first = other & -other
                other ^= first
                score += shared[first.bit_length()-1]
            allowed = score & top
            while allowed:
                unit = allowed & -allowed
                allowed ^= unit
                i = row[(unit.bit_length()-1)//5]
                if minimum[i] < root or excluded[i] or blocked & units[i]:
                    continue
                m = block[i]
                visit(used | m, (once & ~m) | (m & ~used), blocked | bad[i], lost | bans[i], h+1, picked | units[i])
                excluded[i] = 1
                undo.append(i)
        for t in undo:
            excluded[t] = 0

    # Each connected component may be moved by the stabilizing symmetries.
    # Choose the least possible starting index among all its images.
    for root, mask in enumerate(block):
        if minimum[root] == root:
            visit(mask, mask, bad[root], bans[root], 1, units[root])
    print("core", len(core), "radius", radius, "connected nodes", nodes,
          "neutral", neutral, "positive", len(positive), "time", round(perf_counter()-started, 2), flush=True)

    # Retain exact cross-component conflicts.
    smaller, best = set(), [0]*(radius+1)
    # Put a largest component first. Each other component uses at
    # most half the total budget. Keep all its possible orientations.
    for b, gain, used, lost, picked in positive:
        best[b] = max(best[b], gain)
        if b*2 <= radius:
            for a, d, p in zip(old_images, free_images, shifts):
                smaller.add((b, gain, permute(used, a), permute(lost, d), permute(picked,p)))
    for i in range(1, radius+1):
        best[i] = max(best[j]+best[i-j] for j in range(1, i+1))
        best[i] = max(best[i], best[i-1])
    smaller = sorted(smaller)
    tested = 0

    def check(i, used, lost, gain, largest, forbid):
        nonlocal tested
        tested += 1
        left = radius-used.bit_count()
        loss = cap-alpha(all_free ^ lost)
        require(gain < loss, "several components meet bound")
        if gain+best[left] < loss:
            return
        for k in range(i, len(smaller)):
            b, extra, add, remove, more = smaller[k]
            if b > min(largest, left):
                break
            if not used & add and not forbid & more and gain+extra+best[left-b] >= loss:
                check(k+1, used | add, lost | remove, gain+extra, largest, forbid|rejected(more))

    for b, gain, used, lost, picked in positive:
        check(0, used, lost, gain, b, rejected(picked))
    print("combination nodes", tested, "total time", round(perf_counter()-started, 2), flush=True)
    alpha.cache_clear()
    return nodes, neutral, len(positive), tested


EXPECTED = {
    "a120": (12, (1490496, 0, 0, 0)),
    "b96":  (8, (11449332, 163667, 277644, 278984)),
    "c120": (12, (2006698, 0, 0, 0)),
    "d116": (12, (5490628, 0, 0, 0)),
    "e120": (12, (6058719, 0, 0, 0)),
    "f120": (12, (1726357, 0, 0, 0)),
}


def verify(labels):
    require(set(CORES) == set(EXPECTED), "families")
    for label in labels or CORES:
        radius, reference = EXPECTED[label]
        print("starting", label, "radius", radius, flush=True)
        core = frozenset(CORES[label].split())
        values = outside(core, radius)
        require(values == reference, "search counts")
        print(label, "outside codes of size >=120 omit at least", radius+1,
              "core words", flush=True)


if __name__ == "__main__":
    verify(sys.argv[1:])
