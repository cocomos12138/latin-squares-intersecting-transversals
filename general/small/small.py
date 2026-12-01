"""Expand and check the 35 finite certificates for even orders 32 through 100."""

import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from check_instance import check

DIGITS = ("0300130030", "1222312313", "2013001201", "3131223122")
TAIL = ("02", "13", "20", "31")
DATA = Path(__file__).with_name("certificates.json")


def displacement(kind, i, k):
    if kind == "X":
        row = DIGITS[i]
        digit = row[k] if k < len(row) else TAIL[i][k % 2]
        return int(digit) - i
    if kind == "Y":
        if i == 0:
            return (2, 0)[k] if k < 2 else 1
        if i == 1:
            return (0, 2)[k % 2] - 1
        return (1 if k < 2 else (2, 0)[k % 2]) - 2
    if kind == "P":
        return (2, 0, -2)[i] if k % 2 == 0 else 0
    raise ValueError(f"unknown band {kind!r}")


def instance(record):
    n = record["n"]
    square = [[(r+c) % n for c in range(n)] for r in range(n)]
    occupied = set()
    for kind, start, shift in record["bands"]:
        for i in range(4 if kind == "X" else 3):
            r = start+i
            if r not in range(n) or r in occupied:
                raise ValueError("overlapping or invalid band")
            occupied.add(r)
            for c in range(n):
                d = displacement(kind, i, (c-shift) % n)
                square[r][c] = (r+c+d) % n
    return {"square": square, "transversals": record["transversals"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=int, metavar="N",
                        help="emit a verified square and its witnesses as JSON")
    options = parser.parse_args()
    records = json.loads(DATA.read_text())
    if [item["n"] for item in records] != list(range(32, 101, 2)):
        raise ValueError("unexpected certificate range")
    if options.export is not None and options.export not in range(32, 101, 2):
        parser.error("N must be an even integer between 32 and 100")
    for record in records:
        n = record["n"]
        if options.export is not None and options.export != n:
            continue
        data = instance(record)
        result = check(data)
        if options.export:
            print(json.dumps(data))
        else:
            bound = result["bounds"]
            print(f'{n}: {result["witnesses"]} transversals with empty intersection; '
                  f'disjoint total would be >= {bound["two_transversal_lower"]}, '
                  f'but is <= {bound["disjoint_pair_upper"]}')


if __name__ == "__main__":
    main()
