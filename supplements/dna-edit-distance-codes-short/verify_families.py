"""Count four disjoint families of codes with 374 words by exact enumeration."""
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


def reaches(adj, mask, k):
    while True:
        if k <= 0:
            return True
        if mask.bit_count() < k:
            return False
        pivot = fold = -1
        high = 0
        scan = mask
        while scan:
            bit = scan & -scan
            scan ^= bit
            v = bit.bit_length()-1
            near = adj[v] & mask
            degree = near.bit_count()
            if degree <= 1:
                mask ^= bit | near
                k -= 1
                break
            if degree == 2:
                fold = v
            if degree > high:
                high, pivot = degree, v
        else:
            if fold >= 0:
                # If the two ends of the path are adjacent, take the
                # middle vertex. Otherwise the folded vertex denotes
                # choosing both ends, its absence denotes the middle.
                pair = adj[fold] & mask
                a = (pair & -pair).bit_length()-1
                b = pair.bit_length()-1
                mask ^= pair
                k -= 1
                if adj[a] >> b & 1:
                    mask ^= 1 << fold
                    continue
                new = (adj[a] | adj[b]) & (mask ^ (1 << fold))
                adj = adj.copy()
                adj[fold] = new
                for j in bits(new):
                    adj[j] |= 1 << fold
                continue
            # A partition into cliques bounds the independent set.
            left = mask
            left_k = k
            while left and left_k:
                part = left
                while part:
                    bit = part & -part
                    left ^= bit
                    part &= adj[bit.bit_length()-1]
                left_k -= 1
            if left_k:
                return False
            rest = mask ^ (1 << pivot)
            if reaches(adj, rest, k):
                return True
            mask = rest & ~adj[pivot]
            k -= 1


def top_coefficient(graph, comp, goal):
    mask = sum(1 << v for v in comp)
    require(not reaches(graph, mask, goal + 1), "larger completion")

    @lru_cache(maxsize=500000)
    def count(m, k):
        # No larger solution exists. At every recursive call the
        # remaining optimum is at most k. An isolated vertex is therefore
        # mandatory in every solution reaching k.
        if not k:
            return 1
        if m.bit_count() < k:
            return 0
        if m.bit_count() > 25 and not reaches(graph, m, k):
            return 0
        high = 0
        isolated = 0
        for v in bits(m):
            d = (graph[v] & m).bit_count()
            if d == 0:
                isolated |= 1 << v
            if d > high:
                pivot, high = v, d
        if isolated:
            return count(m ^ isolated, k-isolated.bit_count())
        rest = m ^ (1 << pivot)
        return count(rest, k) + count(rest & ~graph[pivot], k-1)

    n = count(mask, goal)
    count.cache_clear()
    return n


def reversal_possible(words, graph, goal):
    # For a reversal-invariant set, selecting a word selects its reverse.
    # Exclude an incompatible pair and propagate every conflict to all
    # members of both pairs. This is a necessary condition on such a set.
    index = {word: i for i, word in enumerate(words)}
    pair = [(1 << i) | (1 << index[w[::-1]]) for i, w in enumerate(words)]
    adj = [0]*len(words)
    mask = 0
    for i, block in enumerate(pair):
        if graph[i] & block:
            continue
        mask |= 1 << i
        for u in bits(block):
            for v in bits(graph[u]):
                adj[i] |= pair[v]
    return reaches(adj, mask, goal)


def check_third(e):
    fixed = frozenset.intersection(*transformed(e, GROUP))
    release = ("1201021", "0100033", "0103130", "0111203", "1022331", "1100213",
               "1212023", "0012033", "0111331", "1010333", "1022113", "1033023")
    released = {image(w, op) for w in release for op in GROUP}
    require(len(fixed) == 345 and len(released) == 69 and released <= fixed, "third release")
    core = fixed.difference(released)
    copies = transformed(core, OPS)
    require(len(copies) == 8 and transformed(core, GROUP) == {core}, "third stabilizer")
    covered = {s for w in core for s in signatures(w)}
    candidates = sorted(w for w in map("".join, product("0123", repeat=7))
                        if covered.isdisjoint(signatures(w)))
    require(len(candidates) == 289 and e-core <= set(candidates), "third vertices")
    graph = [0]*len(candidates)
    for i, j in combinations(range(len(candidates)), 2):
        if distance(candidates[i], candidates[j]) < 3:
            graph[i] |= 1 << j
            graph[j] |= 1 << i
    require(sum(m.bit_count() for m in graph) == 2*1944, "third edges")
    k = 374-len(core)
    require(not reversal_possible(candidates, graph, k), "reversal")
    # The pure three-cycle fixes only the all-zero word. An invariant
    # code has size 0 or 1 modulo three. Here 374 = 2 modulo three.
    # Every other nonidentity element of H generates a subgroup
    # containing the pure three-cycle or reversal.
    require(374 % 3 == 2, "three-cycle")
    ways = top_coefficient(graph, range(len(graph)), k)
    require(ways == 257082 and ways % 6 == 0, "third family")
    print("core", len(core), "vertices", len(candidates), "maximum", k, "ways", ways)
    return copies, ways*len(copies), ways//6


def verify():
    a, b, c, d, e, f = (witness("Code374" + s + ".lean") for s in ("", "b", "c", "d", "e", "f"))
    images = [transformed(code, OPS) for code in (a, b, c, d, e, f)]
    require([len(s) for s in images] == [24, 24, 48, 48, 48, 24], "class sizes")
    require(all(x.isdisjoint(y) for x, y in combinations(images, 2)), "distinct witnesses")
    require([max(len(e & v) for v in group) for group in images[:4]] == [19, 19, 17, 18],
            "fifth witness overlaps")
    require([max(len(f & v) for v in group) for group in images[:5]] == [18, 18, 27, 27, 21],
            "sixth witness overlaps")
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
    t, z, u = check_third(e)
    fourth, labeled, classes = check_family((f,), 370, [(9, 12, 4, 3)], [3, 3, 0, 0, 0, 0])
    require((labeled, classes) == (24, 1) and labeled == len(images[5]), "fourth family")
    require(min(len(i | j) for i in fourth for j in p | q | t) == 634, "fourth unions")
    all_images = p | q | t | fourth
    require(len(all_images) == 32, "all core images")
    require(min(len(i | j) for i, j in combinations(all_images, 2)) == 537, "all unions")
    total, orbits = x+y+z+labeled, r+s+u+classes
    require((total, orbits) == (24777240, 516194), "combined totals")
    print(total, "labeled codes of size 374 in", orbits, "classes")


if __name__ == "__main__":
    verify()
