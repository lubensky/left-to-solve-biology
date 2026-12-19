"""Read the two Lean data blocks, check distances and count completions."""
from itertools import combinations, permutations, product
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify import GROUP, best, distance, image, require, signatures


def witness(filename):
    text = (HERE / filename).read_text(encoding="utf-8")
    block = text.split("def words : List Word := [", 1)[1].split("\n]\n", 1)[0]
    matches = re.findall(r"\[([ACGT](?:,[ACGT]){6})\]", block)
    alphabet = str.maketrans("ACGT", "0123")
    result = frozenset(x.replace(",", "").translate(alphabet) for x in matches)
    require(len(matches) == len(result) == 374, "list length")
    distances = [distance(x, y) for x, y in combinations(result, 2)]
    require(len(distances) == 69751 and min(distances) == 3, "minimum distance")
    print(filename, len(distances), "pairs checked, minimum", min(distances))
    return result


def transformed(code, group):
    return {frozenset(image(word, g) for word in code) for g in group}


def check():
    a, b = [witness(name) for name in ("Code374.lean", "Code374b.lean")]
    all_ops = [("".join(p), rev) for p in permutations("0123") for rev in (False, True)]
    first, second = transformed(a, all_ops), transformed(b, all_ops)
    require(len(first) == len(second) == 24 and not first & second, "two distinct classes")
    choices = transformed(a, GROUP) | transformed(b, GROUP)
    core = frozenset.intersection(*choices)
    require(len(choices) == 6 and len(core) == 363, "core")

    keys = {s for w in core for s in signatures(w)}
    free = sorted(x for x in map("".join, product("0123", repeat=7))
                  if keys.isdisjoint(signatures(x)))
    graph = [0]*len(free)
    for i, j in combinations(range(len(free)), 2):
        if distance(free[i], free[j]) < 3:
            graph[i] |= 1 << j
            graph[j] |= 1 << i
    require(len(free) == 25 and sum(m.bit_count() for m in graph) == 84, "graph")
    optimum, count = best(graph, [1]*len(free))
    require((optimum, count) == (11, 6), "exact completions")
    require(all((code - core) <= set(free) for code in choices), "completion sets")
    print("Fixed core", len(core), "maximum size", len(core)+optimum, "completions", count)
    print(len(first | second), "labeled codes of size 374 in 2 classes")


if __name__ == "__main__":
    check()
