"""Verify the fifth family of quaternary edit codes with 374 words."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify import GROUP, image, bits, require
from verify374 import witness, transformed
from verify_extension import candidates
from verify_families import OPS
from verify_separation import alpha_solver, outside
from verify_swaps import other, start, verify as previous

RELEASE = ("0001121", "0012320", "1000213")


def common(*codes):
    return frozenset.intersection(*(v for code in codes for v in transformed(code, GROUP)))


def remove(core, representatives):
    drop = {image(w, g) for w in representatives for g in GROUP}
    require(drop <= core, "released orbits")
    return core - drop


def enumerate_choices(core, i, j):
    # Second count. Visit each of the 8,748 completions explicitly
    # and group its variable part under the six core symmetries.
    words, graph = candidates(core)
    require(len(words) == 43, "free words")
    closed = [adj | (1 << v) for v, adj in enumerate(graph)]
    alpha = alpha_solver(closed)
    full = (1 << len(words)) - 1
    require(alpha(full) == 20, "maximum completion size")
    index = {x: v for v, x in enumerate(words)}
    images = [[1 << index[image(x, op)] for x in words] for op in GROUP]
    counts = Counter()
    seen = set()

    def visit(live, choice, need):
        if not need:
            require(choice not in seen, "duplicate")
            seen.add(choice)
            keys = [sum(t[v] for v in bits(choice)) for t in images]
            counts[min(keys)] += 1
            return
        if alpha(live) < need:
            return
        bit = live & -live
        v = bit.bit_length() - 1
        visit(live ^ bit, choice, need)
        visit(live & ~closed[v], choice | bit, need - 1)

    visit(full, 0, 20)
    alpha.cache_clear()
    for code in (i, j):
        require(core <= code and sum(1 << index[x] for x in code - core) in seen,
                "witness belongs to this family")
    require(len(seen) == 8748 and len(counts) == 1461, "explicit count")
    require(Counter(counts.values()) == {3: 6, 6: 1455}, "orbit lengths")


def verify(all_families=False, radius=False):
    a, b, c, d, e, f, g, h, i, j = (
        witness("Code374" + suffix + ".lean") for suffix in ("", *"bcdefghij"))
    codes = (a, b, c, d, e, f, g, h, i, j)
    orbits = [transformed(code, OPS) for code in codes]
    require([len(t) for t in orbits] == [24, 24, 48, 48, 48, 24, 48, 48, 48, 24],
            "witness classes")
    require(all(x.isdisjoint(y) for x, y in combinations(orbits, 2)), "ten different classes")
    require(frozenset(w[::-1] for w in j) == j, "reversal")

    center = common(i)
    core = remove(center, RELEASE)
    require((len(center), len(core), len(center - j)) == (372, 354, 6), "nested cores")
    copies, labeled, classes = other((i,), 354,
        [(4, 3, 2, 3)] * 3 + [(31, 54, 14, 324)], [8748, 18, 0, 0, 0, 0], RELEASE)
    require((labeled, classes) == (69984, 1461), "fifth family")
    enumerate_choices(core, i, j)

    d = frozenset(image(v, ("0321", False)) for v in d)
    old = [common(a, b), remove(common(c, d), ("0011310", "1130113", "0101201")),
           start(e), common(f)]
    require([len(v) for v in old] == [363, 324, 240, 370], "previous cores")
    # At most three omissions from an old core are possible. Even
    # the smallest pairwise union here is much too large for overlap.
    sizes = [min(len(u | v) for u in copies for v in transformed(x, OPS)) for x in old]
    require(sizes == [696, 660, 573, 700] and min(sizes) - 3 > 374, "different families")
    require(min(len(u | v) for u, v in combinations(copies, 2)) == 684, "different copies")
    print(labeled, "additional labeled codes of size 374 in", classes, "classes", flush=True)

    if radius:
        require(outside(core, 9) == (712327, 62, 130, 146), "separation")
        print("A code of size at least 374 outside the fifth family omits at least",
              "ten words of each fifth core.", flush=True)
    if all_families:
        before, previous_classes = previous()
        require((before + labeled, previous_classes + classes) == (31087512, 647661), "totals")
        print(before + labeled, "labeled codes of size 374 in", previous_classes + classes, "classes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="repeat the complete four-family count")
    parser.add_argument("--radius", action="store_true", help="check the nine-exchange result")
    args = parser.parse_args()
    verify(args.all, args.radius)
