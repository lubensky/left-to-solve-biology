"""Check the number of core words that must change to leave a family."""
import argparse
from collections import Counter
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify import GROUP, image, require
from verify374 import witness
from verify_fifth import RELEASE, common, remove, verify as fifth
from verify376 import verify as new_family
from verify_separation import outside

# For each radius the tuple records connected nodes, potential ties,
# positive components before loss of free words, and combination nodes.
EXPECTED = {
    "first": {11: (8563239, 5, 0, 0)},
    "second": {9: (11714053, 9670, 10271, 10689)},
    "fourth": {14: (78265943, 0, 0, 0)},
    "fifth": {9: (712327, 62, 130, 146), 12: (48949975, 359, 533, 595)},
    "new": {
        9: (7857881, 1739, 2336, 10225),
        10: (39348888, 5083, 5309, 23049),
        11: (197401227, 14105, 12967, 49017),
        12: (991362522, 36896, 28250, 106778),
    },
}


def fixed(case):
    if case == "new":
        core, _, _ = new_family()
        return core, 376
    if case == "fifth":
        fifth()
        return remove(common(witness("Code374i.lean")), RELEASE), 374
    if case == "first":
        return common(witness("Code374.lean"), witness("Code374b.lean")), 374
    if case == "second":
        c = witness("Code374c.lean")
        d = frozenset(image(v, ("0321", False)) for v in witness("Code374d.lean"))
        return remove(common(c, d), ("0011310", "1130113", "0101201")), 374
    require(case == "fourth", "case")
    return common(witness("Code374f.lean")), 374


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=EXPECTED)
    parser.add_argument("--radius", type=int, help="select a recorded radius")
    parser.add_argument("--native", type=Path, help="path to the optional compiled components program")
    parser.add_argument("--threads", type=int, default=1)
    parser.add_argument("--compare", action="store_true", help="compare native output with Python at radius six")
    args = parser.parse_args()
    require(1 <= args.threads <= 64, "thread count")
    entries = EXPECTED[args.case]
    radius = args.radius if args.radius is not None else max(entries)
    require(radius in entries, "unknown radius")
    require(not args.compare or (args.native and args.radius is None), "comparison arguments")
    core, n = fixed(args.case)
    require(all(frozenset(image(v, op) for v in core)==core for op in GROUP), "core symmetries")
    if args.compare:
        data, other = Counter(), Counter()
        a = outside(core, 6, n, trace=data)
        b = outside(core, 6, n, args.native, args.threads, other)
        require(a == b and data == other, "native and Python differ")
        print("At radius six both traversals agree on", sum(data.values()), "components.")
        return
    result = outside(core, radius, n, args.native, args.threads)
    require(result == entries[radius], "component counts")
    print("Every code with at least", n, "words outside this family omits at least",
          radius+1, "words of each image of the", len(core), "fixed words.")


if __name__ == "__main__":
    main()
