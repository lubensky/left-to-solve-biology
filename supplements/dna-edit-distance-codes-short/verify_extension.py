"""Verify the seventh witness and recount all four families of size 374."""
import argparse
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify import GROUP, bits, image, require, signatures
from verify374 import transformed, witness
from verify_families import OPS, check_family, reaches, reversal_possible

# Orbit representatives to exclude from every maximum completion.
EXCLUDE = """
0000000 1001001 0000001 1001003 0000013 1002003 0100001 1001013 0001002
1000013 1001022 0001003 1101013 0101003 0103013 0121003 0100020 1002033
1100013 1001103 1003033 1002103 0001022 0120003 0121001 1202021 1030022
1002333 0101311 0120013 1022312
""".split()

# A partition of the remaining vertices into cliques. The vertices are
# numbered from zero in lexicographic order after the exclusions.
PARTITION = """
0,14 1,17 2,11 95,101 184,188 277,281 3,38 5,55 7,24 20,30
39,49 56,59 4,77 6,152 8,230 90,106 164,194 235,286 10,32 13,42
16,60 109,111 198,199 246,247 22,33 41,43 52,61 84,236 91,162 165,244
23,31 37,48 54,58 86,121 166,215 237,257 25,81 36,146 53,222 107,108
191,192 288,289 26,29 44,47 62,64 74,92 154,158 227,239 27,172 46,266
65,131 135,136 179,180 274,275 73,98 124,125 153,187 207,208 229,280 258,259
75,233 89,155 137,138 168,228 181,182 270,271 76,171 118,119 132,231 151,267
210,211 261,262 80,88 120,123 148,169 212,214 224,234 255,256 82,83 102,110
160,161 193,200 242,243 245,290 85,87 126,276 134,209 163,167 183,260 232,238
93,94 127,140 157,159 173,178 240,241 269,273 100,170 104,105 133,283 190,268
196,197 284,285 117,139 128,130 175,176 177,202 250,272 264,265 9,21,28 12,40,45
15,57,63 70,71,79 145,147,150 220,223,226 18,19,96 34,35,185 50,51,278 68,69,97 143,144,186 218,219,279
113,114,263 129,204,205 174,252,253 66,72,78 67,112,116 141,201,203 142,149,156 216,221,225 217,249,251 99,103
115,122 189,195 206,213 248,254 282,287
""".split()


def candidates(core):
    used = {s for w in core for s in signatures(w)}
    words = [w for w in map("".join, product("0123", repeat=7))
             if used.isdisjoint(signatures(w))]
    keys = {}
    for i, w in enumerate(words):
        for s in signatures(w):
            keys[s] = keys.get(s, 0) | (1 << i)
    graph = []
    for i, w in enumerate(words):
        mask = 0
        for s in signatures(w):
            mask |= keys[s]
        graph.append(mask ^ (1 << i))
    return words, graph


def prune(words, graph, goal, solver):
    # For equal length words, distance below three means at most two
    # substitutions or a common one-deletion subsequence. The signatures
    # above detect precisely these events.
    index = {x: i for i, x in enumerate(words)}
    live = (1 << len(words))-1
    edges = [(i, j) for i, row in enumerate(graph) for j in bits(row) if i < j]
    statements = [f"{len(words)} {len(edges)} {goal} {len(EXCLUDE)}"]
    statements.extend(f"{i} {j}" for i, j in edges)
    expected = []
    for word in EXCLUDE:
        v = index[word]
        orbit = sorted({index[image(word, h)] for h in GROUP})
        require(all(live >> i & 1 for i in orbit), "complete orbit")
        if solver is None:
            # Including v removes its entire neighborhood. Since H still
            # preserves the live graph, failure applies to the whole orbit.
            rest = live & ~(graph[v] | (1 << v))
            require(not reaches(graph, rest, goal-1), "exclusion of " + word)
        statements.append(" ".join(map(str, (v, len(orbit), *orbit))))
        live ^= sum(1 << i for i in orbit)
        expected.append(f"{v} {live.bit_count()}")
        if solver is None:
            print("excluded", word, "remaining", live.bit_count(), flush=True)
    if solver is not None:
        result = subprocess.run([str(solver.resolve(strict=True))], check=True,
                                input="\n".join(statements)+"\n", text=True,
                                stdout=subprocess.PIPE)
        require(result.stdout.splitlines() == expected, "compiled exclusion checks")
    positions = {v: i for i, v in enumerate(bits(live))}
    reduced = [sum(1 << positions[j] for j in bits(graph[v] & live)) for v in positions]
    return [words[v] for v in positions], reduced


def count_completions(graph, k):
    blocks = [tuple(map(int, row.split(","))) for row in PARTITION]
    require(sorted(v for row in blocks for v in row) == list(range(len(graph))), "partition")
    require(all(graph[i] >> j & 1 for row in blocks for i, j in combinations(row, 2)), "cliques")
    cliques = [sum(1 << i for i in row) for row in blocks]
    owner = {v: c for c in cliques for v in bits(c)}
    out = [g & ~owner[i] for i, g in enumerate(graph)]

    @lru_cache(maxsize=500000)
    def count(mask, goal):
        if not goal:
            return 1
        pieces = [c & mask for c in cliques if c & mask]
        if len(pieces) < goal:
            return 0
        if len(pieces) == goal:
            # A singleton in a required clique must be selected.
            force = sum(c for c in pieces if c.bit_count() == 1)
            if force:
                ban = 0
                for i in bits(force):
                    ban |= out[i]
                if ban & force:
                    return 0
                return count(mask & ~(force | ban), goal-force.bit_count())
        choices = []
        for c in pieces:
            d = sum((out[i] & mask).bit_count() for i in bits(c))
            if d:
                choices.append((-c.bit_count(), d, c))
        if not choices:
            # Isolated cliques have generating function product(1 + size*x).
            coefficients = [1] + [0]*goal
            for c in pieces:
                for j in range(goal, 0, -1):
                    coefficients[j] += c.bit_count()*coefficients[j-1]
            return coefficients[goal]
        block = max(choices)[2]
        rest = mask ^ block
        total = count(rest, goal) if len(pieces) > goal else 0
        return total + sum(count(rest & ~out[i], goal-1) for i in bits(block))

    all_words = (1 << len(graph))-1
    require(not count(all_words, k+1), "larger completion")
    ways = count(all_words, k)
    count.cache_clear()
    return ways


def third(e, seventh, solver):
    common = frozenset.intersection(*transformed(e, GROUP))
    early = ("1201021", "0100033", "0103130", "0111203", "1022331", "1100213",
             "1212023", "0012033", "0111331", "1010333", "1022113", "1033023")
    old = common - {image(w, h) for w in early for h in GROUP}
    extra = ("1121013", "0001302", "1020212", "1101133", "0123113", "0132101")
    core = old - {image(w, h) for w in extra for h in GROUP}
    require((len(common), len(old), len(core)) == (345, 276, 240), "third core")
    require(len(old-seventh) == 6 and core <= seventh, "seventh witness")
    images = transformed(core, OPS)
    require(len(images) == 8 and transformed(core, GROUP) == {core}, "third stabilizer")
    words, graph = candidates(core)
    require(len(words) == 466 and sum(x.bit_count() for x in graph) == 2*4557, "candidate graph")
    goal = 374-len(core)
    words, graph = prune(words, graph, goal, solver)
    require(len(words) == 291 and sum(x.bit_count() for x in graph) == 2*822, "reduced graph")
    require((e-core) | (seventh-core) <= set(words), "surviving examples")
    require(not reversal_possible(words, graph, goal), "reversal")
    # The pure three-cycle fixes only 0000000, so a size of 2 modulo
    # three is impossible with that symmetry. Every nontrivial subgroup
    # of H contains reversal or the pure three-cycle.
    require(374 % 3 == 2, "three-cycle")
    ways = count_completions(graph, goal)
    require(ways == 919218 and ways % 6 == 0, "extended third count")
    print("core", len(core), "remaining", len(words), "additions", goal, "ways", ways)
    return images, ways*8, ways//6


def verify(solver):
    a, b, c, d, e, f, g = (witness("Code374" + s + ".lean") for s in ("", "b", "c", "d", "e", "f", "g"))
    images = [transformed(code, OPS) for code in (a, b, c, d, e, f, g)]
    require([len(s) for s in images] == [24, 24, 48, 48, 48, 24, 48], "class sizes")
    require(all(x.isdisjoint(y) for x, y in combinations(images, 2)), "distinct witnesses")
    require([max(len(g & v) for v in orbit) for orbit in images[:6]] == [19, 19, 18, 19, 348, 19],
            "seventh witness overlaps")
    d = frozenset(image(w, ("0321", False)) for w in d)
    p, x, r = check_family((a, b), 363, [(25, 42, 11, 6)], [6, 6, 0, 0, 0, 0])
    q, y, s = check_family((c, d), 324, [(31, 66, 14, 129), (75, 126, 36, 22016)],
                           [2840064, 0, 0, 0, 0, 0], ("0011310", "1130113", "0101201"))
    t, z, u = third(e, g, solver)
    fourth, labeled, classes = check_family((f,), 370, [(9, 12, 4, 3)], [3, 3, 0, 0, 0, 0])
    all_images = p | q | t | fourth
    require(len(all_images) == 32, "all core images")
    require(min(len(i | j) for i, j in combinations(all_images, 2)) == 465, "all unions")
    total, orbits = x+y+z+labeled, r+s+u+classes
    require((total, orbits) == (30074328, 626550), "combined totals")
    print(total, "labeled codes of size 374 in", orbits, "classes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", type=Path, help="optional executable built from reduce.cpp")
    verify(parser.parse_args().solver)
