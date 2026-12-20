"""Prepare the finite data from the Lean witnesses and check the C++ traversal."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify import GROUP, image, require
from verify376 import read
from verify_paths import part
from verify_swaps import as_words


def earlier(core):
    from verify_families import OPS
    from verify374 import witness
    from verify_fifth import RELEASE, common, remove
    from verify_swaps import start
    a,b,c,d,e,f,i = (witness("Code374" + s + ".lean") for s in ("", "b", "c", "d", "e", "f", "i"))
    d = frozenset(image(v,("0321",False)) for v in d)
    old = [common(a,b), remove(common(c,d), ("0011310", "1130113", "0101201")),
           start(e), common(f), remove(common(i), RELEASE)]
    require([len(v) for v in old] == [363, 324, 240, 370, 354], "previous fixed sets")
    unions = [min(len(core | {image(x,g) for x in a}) for g in OPS) for a in old]
    require(unions == [705, 664, 584, 709, 687], "previous families")
    print("Smallest unions with the earlier fixed sets", unions, flush=True)


def earlier_373(core):
    from verify import FAMILIES, read_code
    from verify_families import OPS
    unions = []
    for key, (release, size, _, _) in FAMILIES.items():
        fixed = read_code(key) - {image(w, g) for w in release.split() for g in GROUP}
        require(len(fixed) == size, "earlier fixed set")
        unions.append(min(len(core | {image(x, g) for x in fixed}) for g in OPS))
    require(len(unions) == 21 and min(unions) == 673, "other families at size 373")
    print("Smallest union with any earlier fixed set at size 373", min(unions), flush=True)


def check_subsets(output, floor):
    # For each parent size count all deletions to the specified floor.
    from math import comb
    expected = {
        375: (143808, 2996),
        374: (41785344, 870528),
        373: (7134622464, 148637968),
    }
    parents = {376: 384, 375: 40128, 374: 2785440}
    seen = set()
    labeled = classes = 0
    by_size = [0, 0, 0]
    for line in output.splitlines():
        if not line.startswith("type "):
            continue
        row = re.fullmatch(r"type (\d+) (\d+) (\d+) (\d+) (\d+) labeled (\d+) classes (\d+)", line)
        require(row is not None, "extension signature")
        n, t, a, b, c, count, orbits = map(int, row.groups())
        key = (n, t, a, b, c)
        require(key not in seen and n > 0 and t in (1, 2, 3, 6), "type or stabilizer")
        seen.add(key)
        require(count * t == 48 * orbits and 0 < orbits, "number of labeled subsets")
        require(0 < a+b+c and a <= n <= a+2*b+3*c, "extension graph")
        for j, k in enumerate((a, b, c)):
            by_size[j] += count * k
        labeled += count
        classes += orbits
    require((labeled, classes) == expected[floor], "extendible subsets")
    require(by_size == [parents.get(floor+j, 0)*comb(floor+j, j) for j in (1, 2, 3)],
            "incidence counts by maximal parent size")
    summary = f"extendible {floor} labeled {labeled} classes {classes} incidences {sum(by_size)}"
    require(summary in output.splitlines(), "extension summary")
    print(summary, flush=True)


def run(program, start, core, floor, quotient, subsets):
    # All temporary files are created locally from the data in the Lean files.
    with tempfile.TemporaryDirectory() as folder:
        paths = []
        for name, words in (("seed", start), ("core", core)):
            path = Path(folder) / name
            path.write_text("".join(w + "\n" for w in sorted(words)), encoding="ascii")
            paths.append(path)
        result = subprocess.run([program, str(floor), *paths], check=True,
                                stdout=subprocess.PIPE, text=True)
    if subsets:
        check_subsets(result.stdout, floor)
    line = result.stdout.splitlines()[-1]
    print(line, flush=True)
    expected = {
        376: (8, 24, [(376, 8, 0, 8)]),
        375: (5064, 33192, [(376, 48, 0, 48), (375, 5016, 4, 5016)]),
        374: (352956, 3310224, [(376, 48, 0, 48), (375, 5016, 4, 5016),
                               (374, 347892, 9, 347892)]),
    }
    expected[373] = (19057076, 226187868, [
        (376, 48, 0, 48), (375, 5016, 4, 5016), (374, 348180, 9, 348180),
        (373, 18703832, 20, 18704082),
    ])
    if quotient:
        expected = {
            375: (844, 33192, [(376, 8, 0, 48), (375, 836, 4, 5016)]),
            374: (58826, 3310224, [
                (376, 8, 0, 48), (375, 836, 4, 5016), (374, 57982, 9, 347892)]),
            373: (3176221, 226187868, [
                (376, 8, 0, 48), (375, 836, 4, 5016), (374, 58030, 9, 348180),
                (373, 3117347, 20, 18703832)]),
        }
    states, moves, counts = expected[floor]
    require(line.startswith(f"complete {states} queued 0 moves {moves} seconds "),
            "incomplete enumeration or unexpected number of moves")
    name = "labeled" if quotient else "fixed"
    rows = re.findall(r"\[(\d+) count (\d+) core (\d+) seed \d+ " + name + r" (\d+)\]", line)
    require([tuple(map(int, row)) for row in rows] == counts, "sizes or stabilizers")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--last", action="store_true", help="start from the eighth representative")
    parser.add_argument("--deep", action="store_true", help="also allow size 373")
    parser.add_argument("--quotient", action="store_true", help="use a build with -DQUOTIENT")
    parser.add_argument("--subsets", action="store_true", help="also check a -DSUBSETS build")
    args = parser.parse_args()
    require(not args.subsets or args.quotient, "--subsets requires --quotient")
    representatives = [read(376, suffix=s) for s in ("", *"bcdefgh")]
    _, mask, actions = part(representatives)
    core = as_words(mask)
    require(set(actions) | {("0123", False)} == set(GROUP), "symmetries of this core")
    start = representatives[-1 if args.last else 0]
    require(core <= start and len(core) == 354, "seed and fixed words")
    if args.deep:
        earlier(core)
        if args.subsets:
            earlier_373(core)
    last = 373 if args.deep else 374
    for floor in range(375 if args.quotient else 376, last-1, -1):
        run(args.binary.resolve(strict=True), start, core, floor, args.quotient, args.subsets)
    print(f"Every such path to 377 visits size {last-1} or below.")


if __name__ == "__main__":
    main()
