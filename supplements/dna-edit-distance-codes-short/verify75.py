"""Independently check the two examples and rerun the six exhaustive catalogs."""

import argparse
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import re
import subprocess

LETTERS = "0123"
MAPS = tuple("".join(p) + rev for p in permutations(LETTERS) for rev in ("", "R"))
# Number of admissible orbits and number of starting classes.
GROUPS = {
    "0123R": (2248, 100),
    "0132": (1362, 366),
    "0132R": (3188, 822),
    "1032": (7840, 1016),
    "1032R": (4276, 555),
    "0231": (3008, 1532),
}
EXAMPLES = (
    tuple("""0001100 0020031 0110222 0233133 0303012
             1032323 1113003 1122111 1200020 1311132
             2011311 2121230 2202213 2223322 2332000
             3022202 3133310 3210101 3300333 3331221""".split()),
    tuple("""0001112 0013233 0133120 0222202 0330032
             1022031 1102322 1110003 1221123 1333313
             2000020 2112210 2223330 2231011 2311302
             3003301 3111131 3200213 3320100 3332221""".split()),
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def compose(a, b):
    letters = "".join(a[int(x)] for x in b[:4])
    return letters + ("R" if len(a) != len(b) else "")


def check_coverage():
    # If g fixes a set, every positive power of g fixes it too.
    # Check explicitly that one such power becomes a listed transformation
    # after relabeling, for every nonidentity element of the group.
    require(len(set(MAPS)) == 48, "group size")
    for g in MAPS[1:]:
        power = g
        while power != LETTERS:
            if any(compose(h, power) == compose(t, h) for h in MAPS for t in GROUPS):
                break
            power = compose(power, g)
        else:
            raise ValueError(f"uncovered transformation {g}")


def image(code, g):
    trans = str.maketrans(LETTERS, g[:4])
    return tuple(sorted((w[::-1] if len(g) == 5 else w).translate(trans) for w in code))


def distance(a, b):
    row = list(range(len(b) + 1))
    for i, x in enumerate(a, 1):
        prev, row = row, [i]
        for j, y in enumerate(b, 1):
            row.append(min(row[-1] + 1, prev[j] + 1, prev[j - 1] + (x != y)))
    return row[-1]


def examples():
    check_coverage()
    all_codes = set()
    for code in EXAMPLES:
        require(len(code) == len(set(code)) == 20, "repeated word or wrong size")
        require(all(len(w) == 7 and set(w) <= set(LETTERS) for w in code), "word")
        hist = Counter(distance(x, y) for x, y in combinations(code, 2))
        require(min(hist) == 5 and sum(hist.values()) == 190, "minimum distance")
        images = {image(code, g) for g in MAPS}
        fixed = [g for g in MAPS if image(code, g) == code]
        require(code == min(images) and len(fixed) == 4 and len(images) == 12, "orbit")
        require(all_codes.isdisjoint(images), "equivalent codes")
        all_codes.update(images)
        for letters in product(LETTERS, repeat=7):
            w = "".join(letters)
            if all(distance(w, old) >= 5 for old in code):
                raise ValueError(f"extension by {w}")
        print(code[0], "distances", sorted(hist.items()), "fixed by", *fixed, flush=True)
    require(len(all_codes) == 24, "number of labeled examples")
    print("All 47 nonidentity transformations covered. Both examples are maximal.", flush=True)


def check_catalog(group, lines):
    vertices, roots = GROUPS[group]
    require(lines[0] == f"{group} vertices={vertices} roots={roots}", "graph mismatch")
    expected = EXAMPLES if group == "1032" else ()
    seen = []
    last = 0
    for line in lines[1:-1]:
        if line.startswith("class "):
            seen.append(tuple(line.split()[1:]))
        else:
            hit = re.fullmatch(r"done=(\d+) nodes=(\d+)", line)
            require(hit and last < int(hit[1]) <= roots and not seen, "progress")
            last = int(hit[1])
    require(tuple(seen) == expected, f"unexpected classes for {group}")
    summary = rf"{group} catalog={len(expected)} done={roots} nodes=([1-9]\d*)"
    require(re.fullmatch(summary, lines[-1]), f"incomplete catalog for {group}")
    print(lines[-1], flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--examples", action="store_true", help="only check examples and group coverage")
    parser.add_argument("--threads", type=int, default=1)
    parser.add_argument("--binary", type=Path, default=Path("./symmetry75"))
    args = parser.parse_args()
    examples()
    if args.examples:
        print("Skipped the exhaustive searches. No upper bound checked.")
        return
    require(1 <= args.threads <= 64, "thread count")
    executable = args.binary.resolve(strict=True)
    for group in GROUPS:
        run = subprocess.run([executable, group, "catalog", str(args.threads)],
                             stdout=subprocess.PIPE, text=True, check=True)
        check_catalog(group, run.stdout.splitlines())
    print("Symmetric maximum 20, exactly two classes and 24 labeled codes.")


if __name__ == "__main__":
    main()
