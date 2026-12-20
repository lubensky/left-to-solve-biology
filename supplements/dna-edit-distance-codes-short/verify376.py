"""Read the two Lean data blocks, check the exact extension and enumerate completions."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify import GROUP, bits, distance, image, require, signatures
from verify374 import transformed
from verify_extension import candidates
from verify_families import OPS
from verify_separation import alpha_solver


def read(n, expected=None, suffix=""):
    text = (HERE / f"Code{n}{suffix}.lean").read_text(encoding="utf-8")
    block = text.split("def words : List Word := [", 1)[1].split("\n]\n", 1)[0]
    matches = re.findall(r"\[([ACGT](?:,[ACGT]){6})\]", block)
    alphabet = str.maketrans("ACGT", "0123")
    result = frozenset(x.replace(",", "").translate(alphabet) for x in matches)
    require(len(matches) == len(result) == n, "list length")
    distances = Counter(distance(x, y) for x, y in combinations(result, 2))
    require(min(distances) == 3 and sum(distances.values()) == n*(n-1)//2, "pair distances")
    if expected is not None:
        require(distances == dict(zip(range(3, 8), expected)), "histogram")
    print(f"Code{n}{suffix}", "words", sum(distances.values()), "pairs", sorted(distances.items()))
    return result


def completions(core, expected):
    free, graph = candidates(core)
    closed = [adj | (1 << v) for v, adj in enumerate(graph)]
    alpha = alpha_solver(closed)
    full = (1 << len(free)) - 1
    n = alpha(full)
    stats = (len(free), sum(x.bit_count() for x in graph) // 2, n)
    require(stats == expected and len(core) + n == 376, "fixed maximum")
    found = set()

    def visit(live, choice, need):
        if not need:
            code = core | {free[i] for i in bits(choice)}
            require(code not in found, "duplicate completion")
            found.add(code)
            return
        if alpha(live) < need:
            return
        bit = live & -live
        v = bit.bit_length() - 1
        visit(live ^ bit, choice, need)
        visit(live & ~closed[v], choice | bit, need - 1)

    visit(full, 0, n)
    alpha.cache_clear()
    print("Fixed", len(core), "free", stats[0], "edges", stats[1],
          "best addition", n, "choices", len(found))
    return found


def deletions(representatives, labeled):
    # A direct extension check for every one-word deletion.
    catalog = {}
    occurrences = Counter()
    for c in representatives:
        owner = {}
        for x in c:
            for sig in set(signatures(x)):
                require(sig not in owner, "conflict in code")
                owner[sig] = x
        copies = Counter()
        for w in map("".join, product("0123", repeat=7)):
            blocked = {owner[sig] for sig in signatures(w) if sig in owner}
            require(blocked, "a 377th word is possible")
            if len(blocked) == 1:
                x, = blocked
                copies[x] += 1
                require((c - {x}) | {w} in labeled, "unlisted 376-word completion")
        if c == representatives[0]:
            require(copies["3000020"] == 1, "unique original extension")
        # Each word has fixed width. Delete the same word from every
        # sorted image by removing exactly seven adjacent characters.
        images = []
        for g in OPS:
            pairs = sorted((image(w, g), w) for w in c)
            data = "".join(v for v, w in pairs)
            images.append((data, {w: 7*j for j, (v, w) in enumerate(pairs)}))
        for x in c:
            orbit = {s[:pos[x]] + s[pos[x]+7:] for s, pos in images}
            key = min(orbit)
            stat = len(orbit), copies[x]
            require(copies[x] > 0 and catalog.setdefault(key, stat) == stat, "extension count")
            occurrences[key] += 1
    dist = Counter()
    for key, (size, count) in catalog.items():
        require(48 * occurrences[key] == size * count, "parent multiplicity")
        dist[count] += size
    require(sum(k * v for k, v in dist.items()) == 384*376, "all deletions")
    print("Subcodes", sum(dist.values()), "classes", len(catalog), "extensions", sorted(dist.items()))
    print("Orbit and extension counts",sorted(Counter(catalog.values()).items()))
    return sum(dist.values()), len(catalog), dict(dist)


def verify():
    first = read(375, (7879, 18737, 25918, 15086, 2505))
    code = read(376, (7916, 18800, 26057, 15188, 2539))
    require(code == first | {"3000020"}, "one-word extension")
    six = transformed(code, GROUP)
    shared = frozenset.intersection(*six)
    core = shared - {image("0013201", g) for g in GROUP}
    require((len(six), len(shared), len(core)) == (6, 357, 351), "intersection")
    require(completions(core, (64, 186, 25)) == six, "351 completions")
    require(completions(shared, (49, 117, 19)) == six, "357 completions")
    labeled = transformed(code, OPS)
    require(len(labeled) == 48 and six <= labeled, "orbit size")
    print("The 375-word list extends by TAAAAGA. All six completions lie in one 48-element orbit.")
    # Another three-word orbit is replaceable in full-size codes.
    release = {image("0110110", g) for g in GROUP}
    small = core - release
    inner = shared - release
    require((len(small), len(inner)) == (348, 354), "expanded cores")
    family = completions(small, (70, 195, 28))
    require(completions(inner, (55, 126, 22)) == family, "same 48 choices")
    require(len(family) == 48 and six <= family, "family size")
    require(frozenset.intersection(*family) == inner, "common part")
    additional = [read(376, suffix=s) for s in "bcdefgh"]
    require(all(v in family for v in additional), "family membership")
    all_images = {}
    for c in [code, *additional]:
        orbit = transformed(c, OPS)
        all_images[min(tuple(sorted(v)) for v in orbit)] = orbit
    require(family <= set.union(*all_images.values()), "coverage")
    require(len(all_images) == 8 and all(len(v) == 48 for v in all_images.values()), "classes")
    require(len(set.union(*all_images.values())) == 384, "labeled codes")
    print("Expanded family with 384 labeled codes of size 376 in eight classes.")
    counts = deletions([code, *additional], set.union(*all_images.values()))
    require(counts == (143808, 2996, {1: 143232, 2: 576}), "375-word subsets")
    return inner, family, all_images


if __name__ == "__main__":
    verify()
