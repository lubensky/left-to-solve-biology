"""Count two disjoint families of codes with 374 words by exact enumeration."""
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify import GROUP, bits, distance, fixed_optimum, image, require, signatures
from verify374 import transformed, witness

OPS = tuple(("".join(p), rev) for p in permutations("0123") for rev in (False, True))


def parts(graph):
    todo = set(range(len(graph)))
    while todo:
        comp = [todo.pop()]
        for v in comp:
            adjacent = todo.intersection(bits(graph[v]))
            comp.extend(sorted(adjacent))
            todo.difference_update(adjacent)
        yield comp


def enumerate_component(graph, comp):
    # Coefficient i counts all independent sets of cardinality i, even those
    # below the maximum. Use a polynomial product on disjoint subgraphs.
    @lru_cache(None)
    def polynomial(m):
        if not m:
            return (1,)
        piece = queue = m & -m
        while queue:
            b = queue & -queue
            new = graph[b.bit_length()-1] & m & ~piece
            piece |= new
            queue = (queue ^ b) | new
        if piece != m:
            x, y = polynomial(piece), polynomial(m ^ piece)
            out = [0]*(len(x)+len(y)-1)
            for i, a in enumerate(x):
                for j, b in enumerate(y):
                    out[i+j] += a*b
            return tuple(out)
        v = max(bits(m), key=lambda j: ((graph[j] & m).bit_count(), j))
        rest = m ^ (1 << v)
        x, y = polynomial(rest), polynomial(rest & ~graph[v])
        out = list(x) + [0]*max(0, len(y)+1-len(x))
        for i, value in enumerate(y):
            out[i+1] += value
        return tuple(out)

    histogram = polynomial(sum(1 << v for v in comp))
    polynomial.cache_clear()
    edges = sum(graph[i].bit_count() for i in comp)//2
    require(histogram[0] == 1 and histogram[1] == len(comp), "empty and singleton sets")
    require(histogram[2] == len(comp)*(len(comp)-1)//2 - edges, "pairs")
    return len(comp), edges, len(histogram)-1, histogram[-1]


def check_family(members, expected_core, expected_parts, expected_fixed, release=()):
    core = frozenset.intersection(*(t for c in members for t in transformed(c, GROUP)))
    released = {image(w, op) for w in release for op in GROUP}
    require(released <= core, "released orbits")
    core = core.difference(released)
    require(len(core) == expected_core, "core size")
    copies = transformed(core, OPS)
    require(len(copies) == 8 and transformed(core, GROUP) == {core}, "core stabilizer")
    covered = {s for w in core for s in signatures(w)}
    candidates = sorted(w for w in map("".join, product("0123", repeat=7))
                        if covered.isdisjoint(signatures(w)))
    for c in members:
        require(core <= c and (c-core) <= set(candidates), "members")
    graph = [0]*len(candidates)
    for i, j in combinations(range(len(candidates)), 2):
        if distance(candidates[i], candidates[j]) < 3:
            graph[i] |= 1 << j
            graph[j] |= 1 << i

    details = sorted(enumerate_component(graph, comp) for comp in parts(graph))
    require(details == expected_parts, "independent-set enumeration")
    largest, ways = len(core), 1
    for _, _, maximum, count in details:
        largest += maximum
        ways *= count
    require(largest == 374, "maximum given the core")
    fixed = []
    for op in GROUP:
        k, count = fixed_optimum(candidates, graph, op)
        fixed.append(count if len(core)+k == largest else 0)
    require(fixed == expected_fixed and fixed[0] == ways, "fixed completions")
    require(sum(fixed) % 6 == 0, "Burnside")
    print("core", len(core), "components", details, "fixed", fixed)
    return copies, len(copies)*ways, sum(fixed)//6


def verify():
    a, b, c, d = (witness("Code374" + s + ".lean") for s in ("", "b", "c", "d"))
    images = [transformed(code, OPS) for code in (a, b, c, d)]
    require([len(s) for s in images] == [24, 24, 48, 48], "class sizes")
    require(all(x.isdisjoint(y) for x, y in combinations(images, 2)), "distinct witnesses")
    d = frozenset(image(w, ("0321", False)) for w in d)
    require(len(c & d) == 362, "alignment")
    p, x, r = check_family((a, b), 363, [(25, 42, 11, 6)], [6, 6, 0, 0, 0, 0])
    check_family((c, d), 342, [(7, 12, 2, 9)] + 3*[(21, 34, 10, 24)],
                           [124416, 0, 0, 0, 0, 0])
    q, y, s = check_family((c, d), 324, [(31, 66, 14, 129), (75, 126, 36, 22016)],
                           [2840064, 0, 0, 0, 0, 0], ("0011310", "1130113", "0101201"))
    require(len(p | q) == 16, "different core images")
    require(min(len(i | j) for i, j in combinations(p | q, 2)) == 627, "incompatible cores")
    require((x, r, y, s) == (48, 2, 22720512, 473344), "totals")
    print(x+y, "labeled codes of size 374 in", r+s, "classes")


if __name__ == "__main__":
    verify()
