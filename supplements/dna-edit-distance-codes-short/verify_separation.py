"""Independently verify separation of three families of optimal completions."""
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import product
from time import perf_counter
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify import GROUP, image, signatures, require, bits
from verify374 import witness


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


def images(words):
    rank = {v: i for i, v in enumerate(words)}
    return [[rank[image(w, op)] for w in words] for op in GROUP]


def connected_native(program, threads, radius, old, paid, minimum, bad, bans, consider):
    """Run the same enumeration using byte rows in components.cpp."""
    import subprocess
    data = [f"{radius} {len(old)} {len(paid)}", " ".join(str(int(w, 4)) for w in old)]
    for i, (n, w, m) in enumerate(paid):
        data.append(" ".join(map(str, (int(w, 4), minimum[i], n, *bits(m)))))
    result = None
    emitted = 0
    with subprocess.Popen([str(Path(program).resolve()), str(threads)],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as proc:
        proc.stdin.write("\n".join(data)+"\n")
        proc.stdin.close()
        for line in proc.stdout:
            op, *values = line.split()
            require(result is None, "trailing native output")
            if op == "done":
                roots, result, total = map(int, values)
                require(roots == sum(i == j for i, j in enumerate(minimum)), "root count")
                require(total == emitted and result >= max(roots, total), "native totals")
                continue
            require(op == "match" and values, "native event")
            ids = list(map(int, values))
            used = once = blocked = lost = 0
            for i in ids:
                require(0 <= i < len(paid) and minimum[i] >= ids[0], "root order")
                require(not blocked >> i & 1, "conflicting pair")
                hit = paid[i][2]
                if used:
                    require(hit & (once & -once if once else used), "connected traversal")
                once = (once & ~hit) | (hit & ~used)
                used |= hit
                blocked |= bad[i]
                lost |= bans[i]
            require(1 <= used.bit_count() <= min(len(ids), radius), "native budget")
            require(not once or len(ids) == 1, "single blocker")
            consider(used, lost, len(ids))
            emitted += 1
        require(proc.wait() == 0 and result is not None, "native exit status")
    return result


def outside(core, radius, target=374, program=None, threads=1, trace=None):
    started = perf_counter()
    require(1 <= radius <= 15, "radius")
    old = sorted(core)
    old_images = images(old)
    labels = {s: 1 << i for i, w in enumerate(old) for s in signatures(w)}
    require(len(labels) == sum(len(set(signatures(x))) for x in core), "core distances")
    free, paid = [], []
    for w in map("".join, product("0123", repeat=7)):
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
    free_images = images(free)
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
    require(len(core)+cap == target, "core optimum")
    bans = [conflicts(w, keys) for _, w, _ in paid]
    keys.clear()
    units = [1 << i for i in range(len(paid))]
    for i, (_, w, _) in enumerate(paid):
        for s in signatures(w):
            keys[s] |= units[i]
    bad = [conflicts(w, keys) for _, w, _ in paid]
    keys.clear()
    shifts = images([w for _, w, _ in paid])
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

    nodes, positive, neutral = 0, [], 0

    def consider(used, lost, h):
        nonlocal neutral
        b = used.bit_count()
        if trace is not None:
            trace[(used, lost, h)] += 1
        cost = cap-alpha(all_free ^ lost)
        require(h-b < cost, "another completion found")
        if h == b:
            neutral += 1
        else:
            positive.append((b, h-b, used, lost))

    excluded = bytearray(len(paid))
    def visit(used, once, blocked, lost, h):
        nonlocal nodes
        nodes += 1
        b = used.bit_count()
        require(b <= radius, "blocker budget")
        if (not once or h == 1) and h >= b:
            consider(used, lost, h)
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
                i = row[unit.bit_length()//5-1]
                if minimum[i] < root or excluded[i] or blocked & units[i]:
                    continue
                m = block[i]
                visit(used | m, (once & ~m) | (m & ~used), blocked | bad[i], lost | bans[i], h+1)
                excluded[i] = 1
                undo.append(i)
        for t in undo:
            excluded[t] = 0

    # Each connected component may be moved by the six symmetries.
    # Choose the least possible starting index among all its images.
    if program is not None:
        nodes = connected_native(program, threads, radius, old, paid, minimum, bad, bans, consider)
    else:
        for root, mask in enumerate(block):
            if minimum[root] == root:
                visit(mask, mask, bad[root], bans[root], 1)
    print("core", len(core), "radius", radius, "connected nodes", nodes,
          "neutral", neutral, "positive", len(positive), "time", round(perf_counter()-started, 2), flush=True)

    # Allow even mutually conflicting new words between distinct components.
    # This relaxation can only overestimate the attainable size.
    smaller, best = set(), [0]*(radius+1)
    # Put a largest component first. Each other component uses at
    # most half the total budget. Keep all its possible orientations.
    for b, gain, used, lost in positive:
        best[b] = max(best[b], gain)
        if b*2 <= radius:
            for a, d in zip(old_images, free_images):
                smaller.add((b, gain, permute(used, a), permute(lost, d)))
    for i in range(1, radius+1):
        best[i] = max(best[j]+best[i-j] for j in range(1, i+1))
        best[i] = max(best[i], best[i-1])
    smaller = sorted(smaller)
    tested = 0

    def check(i, used, lost, gain, largest):
        nonlocal tested
        tested += 1
        left = radius-used.bit_count()
        loss = cap-alpha(all_free ^ lost)
        require(gain < loss, "possible combination needs closer analysis")
        if gain+best[left] < loss:
            return
        for k in range(i, len(smaller)):
            b, extra, add, remove = smaller[k]
            if b > min(largest, left):
                break
            if not used & add and gain+extra+best[left-b] >= loss:
                check(k+1, used | add, lost | remove, gain+extra, largest)

    for b, gain, used, lost in positive:
        check(0, used, lost, gain, b)
    print("combination nodes", tested, "total time", round(perf_counter()-started, 2), flush=True)
    alpha.cache_clear()
    return nodes, neutral, len(positive), tested


def verify():
    a, b, c, d = (witness("Code374" + suffix + ".lean") for suffix in ("", "b", "c", "d"))
    d = frozenset(image(x, ("0321", False)) for x in d)

    def common(x, y):
        return frozenset.intersection(*(frozenset(image(w, op) for w in x & y) for op in GROUP))

    first = common(a, b)
    release = {image(w, g) for w in ("0011310", "1130113", "0101201") for g in GROUP}
    second = common(c, d) - release
    require((len(first), len(second)) == (363, 324), "core sizes")
    require(outside(first, 11) == (8563239, 5, 0, 0), "first search counts")
    require(outside(second, 9) == (11714053, 9670, 10271, 10689), "second search counts")
    print("Any code of size at least 374 outside the two families")
    print("omits at least 12 words of each first core and 10 of each second core.")


def verify_fourth():
    f = witness("Code374f.lean")
    fourth = frozenset.intersection(*(frozenset(image(w, op) for w in f) for op in GROUP))
    require(len(fourth) == 370, "fourth core")
    require(outside(fourth, 14) == (78265943, 0, 0, 0), "fourth search counts")
    print("Any code of size at least 374 outside the fourth family")
    print("omits at least 15 words of each fourth core.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fourth", action="store_true", help="check the fourth family separately")
    if parser.parse_args().fourth:
        verify_fourth()
    else:
        verify()
