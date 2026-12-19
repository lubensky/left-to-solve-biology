"""Count explicit families of quaternary length-six codes of distance three.

The six cores below are sufficient to reproduce the count. No saved
graph, search logs or third-party packages are required.
"""
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import argparse

CORES = {
    "a120": """
000001 000212 001233 001311 002023 002130 003122 003300 010310 011013
011102 011220 012121 012232 013333 020103 020332 021000 021323 022112
022201 023011 030033 030120 031021 031330 032210 032303 033131 033202
100013 100102 100331 101201 102222 103030 103323 110200 110322 111110
111303 112033 112211 113021 113132 120130 120221 121031 121122 122020
122313 123212 123301 130111 130232 131012 131223 132100 133003 133310
200121 200303 201020 201132 202200 202312 203002 203213 210233 211123
211331 212001 212320 213010 213222 220022 220311 221210 221302 222131
222223 223033 223100 230000 231101 231313 232032 233112 233230 233321
300032 300220 301322 302101 302333 303110 303231 310023 310131 311030
311212 312113 312302 313203 313311 320010 320202 321111 322003 322230
322321 323123 330213 330301 331133 331200 332011 332122 333020 333332
""",
    "b96": """
000011 000123 001313 002101 002232 003112 010003 010132 012113 012220
013021 013333 020231 020320 021121 021332 022012 022130 023103 023222
031223 032033 032211 033120 100130 100321 101023 101201 102000 102312
103220 103303 110020 110313 111133 111302 112330 113232 120033 120122
122301 123002 130001 130332 131112 131320 132103 132222 201111 201230
202013 202221 203001 203332 210331 211032 213211 213300 220101 221003
222031 222200 223020 223313 230030 230113 231021 231333 232132 232310
233012 233203 300213 301122 301300 302110 310111 310230 311203 311321
312001 312212 313013 313102 320000 320312 321113 321220 323201 323330
330221 331101 331232 332020 333210 333322
""",
    "c120": """
000200 000321 001030 001111 002102 002223 003001 003310 010023 010312
011122 011213 011300 012232 013131 013220 020113 020231 021323 022010
022121 023302 030120 031021 031103 031332 032033 032301 033212 100033
100211 100302 101132 101203 102020 102331 103323 110000 110121 111230
111311 112110 112201 113013 113332 120012 120130 120223 121031 122303
123122 123210 130232 131002 131320 132213 133030 133101 200131 201120
201333 202003 202322 203213 210210 210303 211032 211101 212011 212123
212330 213202 213321 220001 220332 221222 221310 222100 222233 223020
223111 230022 230311 231013 231231 232112 232220 233133 233300 300010
300123 301212 301301 302230 302313 303032 303100 303221 310031 310222
311020 312302 313112 313233 320102 320320 321133 321200 322022 322211
323003 323331 330201 330333 331110 331223 332000 332131 333011 333322
""",
    "d116": """
000131 001000 001333 002103 002312 003022 003201 010021 010330 011110
011223 012013 012202 013132 013311 020033 020220 021011 021302 022122
022331 023100 023213 030123 031101 031212 032221 033010 033303 100001
100332 101130 101221 102023 102200 103102 103313 110111 110222 111020
112133 112310 113012 113203 120010 120303 121032 122101 122212 123330
130100 130213 131122 131331 132011 132302 133033 133220 200113 200300
201031 201322 202002 202211 203120 203233 210003 211121 211232 212301
213030 213323 220130 220321 221023 221200 222313 223111 223222 230020
230231 231133 231310 232112 232203 233001 233332 300030 300323 301112
302121 302232 303210 310120 310233 311002 311211 312031 312322 313113
313300 320022 320201 321131 321320 322110 322223 323003 323312 330132
330311 331021 331230 332000 332333 333202
""",
    "e120": """
000131 000303 001032 001110 001223 002311 003021 003200 010022 011003
011121 012210 013102 013313 020113 020202 021301 022000 022132 022221
023320 030001 030220 031212 031330 032103 032322 033111 033233 100023
100201 100310 101000 101133 102102 102220 110111 110302 111031 111222
112130 112203 112321 113010 113123 121211 121332 122022 122313 123003
123112 123230 130122 130213 130331 131303 132011 132232 133100 133221
200112 200233 201101 201322 202030 203002 203120 203211 210103 210221
210330 211020 211311 212001 212122 220210 220323 221012 221130 221203
222111 222302 223031 223222 231113 231231 232200 232333 233023 233132
233310 300100 300222 301011 301230 302003 302121 303113 303332 310013
311112 311201 311333 312032 313131 313220 320020 320231 321123 322212
322330 323311 330133 330312 331022 332110 332223 332301 333030 333202
""",
    "f120": """
000222 000333 001032 001110 001301 002003 002211 003230 010002 010210
011013 011320 012232 013133 013311 020312 021131 021202 022223 022330
023021 023100 030031 030113 030300 031221 032101 032322 033012 033203
100123 100310 101011 101102 101220 102332 103033 103212 110301 111000
111333 112012 112103 112221 113110 113322 120022 120200 121113 121321
122031 122120 123303 130132 130211 131023 132202 132313 133001 133330
200001 200112 201203 201322 202130 203020 203313 210100 210323 211021
211230 212122 212213 212331 213003 220033 220221 221012 222000 222111
223123 223210 223332 230010 231133 231311 232032 232220 233102 233231
300213 300302 301121 302022 302200 303103 303331 310020 310131 311112
311223 312033 312310 313201 320110 321030 321211 322132 322301 323002
323233 323320 330003 330230 330321 331100 331332 332123 333111 333222
""",
}
ALPHABET = '0123'
WORDS = tuple(map(''.join, product(ALPHABET, repeat=6)))
GROUP = tuple((str.maketrans(ALPHABET, ''.join(p)), step)
              for p in permutations(ALPHABET) for step in (1, -1))


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def transform(code, action):
    table, step = action
    return frozenset(w.translate(table)[::step] for w in code)


def distance(x, y):
    row = list(range(len(y) + 1))
    for i, a in enumerate(x, 1):
        previous, row = row, [i]
        for j, b in enumerate(y, 1):
            row.append(min(row[-1] + 1, previous[j] + 1, previous[j - 1] + (a != b)))
    return row[-1]


def verify_list(code, n):
    require(len(code) == len(set(code)) == n, "size or duplicate")
    require(all(len(w) == 6 and set(w) <= set(ALPHABET) for w in code), "word")
    require(all(distance(x, y) >= 3 for x, y in combinations(code, 2)), "distance")


def blocked(word):
    # At equal length a script of cost <= 2 uses either only substitutions,
    # or a deletion and insertion (including the opposite order).
    for i, j in combinations(range(6), 2):
        for a, b in product(ALPHABET, repeat=2):
            yield word[:i] + a + word[i+1:j] + b + word[j+1:]
    for i in range(6):
        short = word[:i] + word[i+1:]
        for j in range(6):
            for a in ALPHABET:
                yield short[:j] + a + short[j:]


def indices(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def solutions(words):
    adj = [sum(1 << j for j, v in enumerate(words) if v != w and distance(w, v) < 3)
           for w in words]

    @lru_cache(maxsize=None)
    def split(mask):
        pivot = max(indices(mask), key=lambda x: (mask & adj[x]).bit_count())
        excluded = mask ^ (1 << pivot)
        return pivot, excluded, excluded & ~adj[pivot]

    @lru_cache(maxsize=None)
    def alpha(mask):
        if not mask:
            return 0
        _, excluded, included = split(mask)
        return max(alpha(excluded), 1 + alpha(included))

    def enumerate_max(mask, chosen):
        if not mask:
            yield frozenset(chosen)
            return
        i, left, right = split(mask)
        if alpha(mask) == alpha(left):
            yield from enumerate_max(left, chosen)
        if alpha(mask) == 1 + alpha(right):
            yield from enumerate_max(right, chosen + [words[i]])

    full = (1 << len(words)) - 1
    return alpha(full), list(enumerate_max(full, []))


def family(label, direct=False):
    data = CORES[label].split()
    verify_list(data, int(label[1:]))
    core = frozenset(data)
    removed = {w for x in core for w in blocked(x)}
    free = sorted(set(WORDS) - removed)
    if direct:
        require(free == [w for w in WORDS if all(distance(w, x) >= 3 for x in data)],
                "two-edit neighborhood")
    opt, extras = solutions(free)
    require(len(core) + opt == 120, "unexpected size")
    require(len(extras) == len(set(extras)), "repeated completion")
    images = set(transform(core, g) for g in GROUP)
    stabilizer = [g for g in GROUP if transform(core, g) == core]
    require(len(images) * len(stabilizer) == 48, "orbit size")
    choices = set(extras)
    classes = set()
    fixed = [0] * len(stabilizer)
    for extra in extras:
        require(len(extra) == opt, "wrong completion size")
        orbit = [transform(extra, h) for h in stabilizer]
        require(choices.issuperset(orbit), "action on optima")
        for i, other in enumerate(orbit):
            fixed[i] += (extra == other)
        classes.add(min(tuple(sorted(v)) for v in orbit))
    require(sum(fixed) == len(stabilizer) * len(classes), "fixed point count")
    verify_list(core | extras[0], 120)
    count = len(extras) * len(images)
    print(label, "free", len(free), "alpha", opt, "fixed", fixed, "images", len(images),
          "codes", count, "classes", len(classes), flush=True)
    return images, count, len(classes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--direct", action="store_true", help="cross-check free sets by edit distance")
    parser.add_argument("--cover", type=Path, help="optionally check additional 120-word lists")
    args = parser.parse_args()
    labeled = classes = 0
    cores = set()
    for label in CORES:
        images, count, orbits = family(label, args.direct)
        require(cores.isdisjoint(images), "equivalent cores")
        cores.update(images)
        labeled += count
        classes += orbits
    minimum = min(len(a | b) for a, b in combinations(cores, 2))
    require(minimum > 120, "overlap")
    print("minimum union", minimum, "labeled", labeled, "classes", classes, flush=True)
    require((minimum, labeled, classes) == (184, 56316, 1199), "reference result")
    if args.cover:
        checked = 0
        with args.cover.open() as f:
            for line in f:
                code = frozenset(line.split())
                require(len(code) == 120 and any(x <= code for x in cores), "uncovered list")
                checked += 1
        print("matched cores for", checked, "lists")


if __name__ == "__main__":
    main()
