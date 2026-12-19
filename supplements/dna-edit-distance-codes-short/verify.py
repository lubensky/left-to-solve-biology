"""Recheck the witnesses and count all completions of the specified cores."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
GROUP = tuple((p, rev) for p in ("0123", "0231", "0312") for rev in (False, True))
# Intersect each witness with the listed orbits and remove that intersection.
# An empty list keeps the witness fixed.
# Subsequent entries are core size, number of completions and number of classes.
FAMILIES = {
    "A": ("0010313 0012220 0120210 0121321 1100322", 346, 8704, 1492),
    "B": ("0010023 0012132 0100313 1021302 1120211", 346, 3179, 571),
    "C": ("", 373, 1, 1),
    "D": ("0000000 0000121 0102021 0121221", 354, 7168, 1228),
    "E": ("0103120 0121202 1003102 1020011 1023201 1031211 1231321", 337, 48024, 8054),
    "F": ("", 373, 1, 1),
    "G": ("1213323", 367, 64, 14),
    "H": ("0111131 1113122 1223323 1321231", 352, 10506, 1771),
    "I": ("1021201", 370, 8, 4),
    "J": ("1311131", 370, 8, 4),
    "K": ("1010101 1200021 1301031", 364, 133, 49),
    "L": ("", 373, 1, 1),
    "M": ("", 373, 1, 1),
    "N": ("0013010 1321312", 364, 16, 4),
    "O": ("0132230", 370, 8, 2),
    "P": ("", 373, 1, 1),
    "Q": ("0113230 1131212", 361, 4096, 700),
    "R": ("1011022", 367, 64, 14),
    "S": ("", 373, 1, 1),
    "T": ("0013301 1022222 1121132 1132212 1233312 1333331", 340, 24389, 4097),
    "U": ("0131310 1032132 1112213 1311312", 355, 110592, 18448),
}


def require(test, label):
    if not test:
        raise ValueError(label)


def image(x, op):
    p, rev = op
    y = x.translate(str.maketrans("0123", p))
    return y[::-1] if rev else y


def distance(x, y):
    row = list(range(len(y)+1))
    for i, a in enumerate(x, 1):
        nextrow = [i]
        for j, b in enumerate(y, 1):
            nextrow.append(min(row[j]+1, nextrow[-1]+1, row[j-1]+int(a != b)))
        row = nextrow
    return row[-1]


def read_code(letter):
    suffix = "" if letter == "A" else letter.lower()
    text = (ROOT / ("Code373"+suffix+".lean")).read_text(encoding="utf-8")
    block = text.split("def words : List Word := [", 1)[1].split("\n]\n", 1)[0]
    matches = re.findall(r"\[([ACGT](?:,[ACGT]){6})\]", block)
    words = {w.replace(",", "").translate(str.maketrans("ACGT", "0123")) for w in matches}
    require(len(matches) == len(words) == 373, "word list")
    counts = Counter(distance(x, y) for x, y in combinations(words, 2))
    require(sum(counts.values()) == 69378 and min(counts) == 3, "minimum distance")
    print(letter, "pairs", sorted(counts.items()), flush=True)
    return words


def signatures(x):
    # Shared 6-letter deletion or equality outside at most two positions.
    for i in range(7):
        yield x[:i] + x[i+1:]
        for j in range(i+1, 7):
            yield x[:i] + "." + x[i+1:j] + "." + x[j+1:]


def bits(m):
    while m:
        least = m & -m
        yield least.bit_length()-1
        m ^= least


def best(graph, weights):
    @lru_cache(None)
    def visit(m):
        if not m:
            return 0, 1
        comp = queue = m & -m
        while queue:
            b = queue & -queue
            new = graph[b.bit_length()-1] & m & ~comp
            comp |= new
            queue = (queue ^ b) | new
        if m != comp:
            a, n = visit(comp)
            b, k = visit(m ^ comp)
            return a+b, n*k
        v = max(bits(m), key=lambda j: (graph[j] & m).bit_count())
        rest = m ^ (1 << v)
        a, n = visit(rest)
        b, k = visit(rest & ~graph[v])
        b += weights[v]
        return (a, n) if a > b else (b, k + (n if a == b else 0))
    result = visit((1 << len(graph))-1)
    visit.cache_clear()
    return result


def fixed_optimum(words, graph, op):
    indices = {w: i for i, w in enumerate(words)}
    mapping = [indices[image(x, op)] for x in words]
    remaining = set(range(len(words)))
    cycles, edges = [], []
    while remaining:
        start = remaining.pop()
        i, mask = mapping[start], 1 << start
        while i != start:
            remaining.remove(i)
            mask |= 1 << i
            i = mapping[i]
        neighbors = 0
        for j in bits(mask):
            neighbors |= graph[j]
        if not mask & neighbors:
            cycles.append(mask)
            edges.append(neighbors)
    reduced = [sum(1 << j for j, m in enumerate(cycles) if m & adj) for adj in edges]
    return best(reduced, [m.bit_count() for m in cycles])


def completions(core):
    keys = {s for w in core for s in signatures(w)}
    free = [x for x in map("".join, product("0123", repeat=7)) if keys.isdisjoint(signatures(x))]
    graph = [0]*len(free)
    for i, j in combinations(range(len(free)), 2):
        if distance(free[i], free[j]) < 3:
            graph[i] |= 1 << j
            graph[j] |= 1 << i
    optima = [fixed_optimum(free, graph, op) for op in GROUP]
    target = 373-len(core)
    require(optima[0][0] == target, "conditional optimum")
    fixed = [ways if size == target else 0 for size, ways in optima]
    require(sum(fixed) % 6 == 0, "Burnside")
    print("  core", len(core), "free", len(free), "fixed", fixed, flush=True)
    return fixed[0], sum(fixed)//6


def verify():
    earlier = []
    total = classes = 0
    for name, (release, n, expected, kinds) in FAMILIES.items():
        words = read_code(name)
        core = words - {image(w, g) for w in release.split() for g in GROUP}
        require(len(core) == n, "core size")
        images = set()
        for p in permutations("0123"):
            for rev in (False, True):
                g = ("".join(p), rev)
                copy = frozenset(image(x, g) for x in core)
                require(copy == core if g in GROUP else len(copy | core) > 373, "stabilizer")
                require(all(len(copy | other) > 373 for other in earlier), "overlap")
                images.add(copy)
        require(len(images) == 8, "orbit size")
        count, k = completions(core)
        require((count, k) == (expected, kinds), "count")
        total += len(images)*count
        classes += k
        earlier.append(core)
    print(total, "labeled codes of size 373 in", classes, "classes")
    return total, classes


if __name__ == "__main__":
    verify()
