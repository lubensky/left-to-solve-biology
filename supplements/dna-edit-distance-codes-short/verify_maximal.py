"""Prepare the finite data from the Lean witnesses and check the C++ traversal."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify import GROUP, require
from verify376 import read
from verify_paths import part
from verify_swaps import as_words


def run(program, start, core, floor):
    # All temporary files are created locally from the data in the Lean files.
    with tempfile.TemporaryDirectory() as folder:
        paths = []
        for name, words in (("seed", start), ("core", core)):
            path = Path(folder) / name
            path.write_text("".join(w + "\n" for w in sorted(words)), encoding="ascii")
            paths.append(path)
        result = subprocess.run([program, str(floor), *paths], check=True,
                                stdout=subprocess.PIPE, text=True)
    line = result.stdout.splitlines()[-1]
    print(line, flush=True)
    expected = {
        376: (8, 24, [(376, 8, 0, 8)]),
        375: (5064, 33192, [(376, 48, 0, 48), (375, 5016, 4, 5016)]),
        374: (352956, 3310224, [(376, 48, 0, 48), (375, 5016, 4, 5016),
                               (374, 347892, 9, 347892)]),
    }
    states, moves, counts = expected[floor]
    require(line.startswith(f"complete {states} queued 0 moves {moves} seconds "),
            "incomplete enumeration or unexpected number of moves")
    rows = re.findall(r"\[(\d+) count (\d+) core (\d+) seed \d+ fixed (\d+)\]", line)
    require([tuple(map(int, row)) for row in rows] == counts, "sizes or stabilizers")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--last", action="store_true", help="start from the eighth representative")
    args = parser.parse_args()
    representatives = [read(376, suffix=s) for s in ("", *"bcdefgh")]
    _, mask, actions = part(representatives)
    core = as_words(mask)
    require(set(actions) | {("0123", False)} == set(GROUP), "symmetries of this core")
    start = representatives[-1 if args.last else 0]
    require(core <= start and len(core) == 354, "seed and fixed words")
    for floor in (376, 375, 374):
        run(args.binary.resolve(strict=True), start, core, floor)
    print("Every such path to 377 visits size 373 or below.")


if __name__ == "__main__":
    main()
