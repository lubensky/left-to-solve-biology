"""Check all extremal witnesses with eight equal first or last symbols."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import subprocess
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify75 import LETTERS, MAPS, distance, image, require


def degree(code, column):
    return max(Counter(w[column] for w in code).values())


def check(lines):
    expected = [
        "first 107 pairs 65361",
        "raw 26860 canonical 23429",
        "orientations 187432 total candidates 32824903",
        "maximum with eight common initial symbols 18",
    ]
    require(lines[:4] == expected, "catalogue")
    raw = lines[5:-1]
    require(raw and lines[4] == f"normalized witnesses {len(raw)}", "size")
    require(lines[-1].startswith("seconds "), "completion")
    seen = set()
    orbits = {}
    for line in raw:
        label, *items = line.split()
        code = tuple(items)
        require(label == "witness" and tuple(sorted(set(code))) == code, "format")
        require(len(code) == 18 and code not in seen, "duplicate or wrong size")
        require(all(len(w) == 7 and set(w) <= set(LETTERS) for w in code), "alphabet")
        require(degree(code, 0) == 8, "eight initial symbols")
        require(min(distance(x, y) for x, y in combinations(code, 2)) == 5, "distance")
        seen.add(code)
        orbit = frozenset(image(code, g) for g in MAPS)
        key = min(orbit)
        require(orbits.setdefault(key, orbit) == orbit, "inconsistent orbit")
    labeled = set().union(*orbits.values())
    require(len(labeled) == sum(map(len, orbits.values())), "orbit overlap")
    prefix = {code for code in labeled if degree(code, 0) == 8}
    suffix = {code for code in labeled if degree(code, -1) == 8}
    require(len(prefix) == len(suffix) and prefix | suffix == labeled, "reversal")
    require(all(max(degree(code, j) for j in (0,-1)) == 8 for code in labeled), "maximum")
    print("Normalized witnesses", len(raw), "verified pairs", 153*len(raw))
    print("First", len(prefix), "last", len(suffix), "both", len(prefix & suffix))
    print("Labeled", len(labeled), "classes", len(orbits))
    print("Orbit sizes", sorted(Counter(map(len,orbits.values())).items()))
    print("Example", *min(labeled))
    return (len(raw),len(prefix),len(prefix & suffix),len(labeled),len(orbits))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threads", type=int, default=1)
    parser.add_argument("--binary", type=Path, default=Path("prefix75"))
    parser.add_argument("--direct", action="store_true", help="use uncompressed six-letter masks")
    args = parser.parse_args()
    require(1 <= args.threads <= 128, "thread count")
    command = [args.binary.resolve(strict=True), str(args.threads)]
    if args.direct:
        command.append("direct")
    run = subprocess.run(command, text=True, stdout=subprocess.PIPE, check=True)
    totals = check(run.stdout.splitlines())
    require(totals == (20, 480, 0, 960, 20), "class counts")


if __name__ == "__main__":
    main()
