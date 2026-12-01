"""Verify finite offsets for the alternative family of orders 2m, even m >= 100."""
import json
from pathlib import Path

from itertools import product

PREFIX = {"X": ("0300130030", "1222312313", "2013001201", "3131223122"),
          "Y": ("20", "02", "11")}
TAIL = {"X": ("02", "13", "20", "31"), "Y": ("11", "02", "20")}


def check(condition, description):
    if not condition:
        raise ValueError(description)


def band_digit(kind, i, pole, offset):
    # pole = 0 or 1 represents pole*m + offset modulo 2m. All m here are even.
    check(abs(offset) <= 40, "offset outside symbolic window")
    prefix = PREFIX[kind][i]
    if pole == 0 and 0 <= offset < len(prefix):
        return int(prefix[offset])
    return int(TAIL[kind][i][offset % 2])


def band_bounds(kind):
    count = len(PREFIX[kind])
    for col in range(32):
        check(sorted(band_digit(kind, i, 0, col) for i in range(count)) == list(range(count)),
              "non-Latin column")
        for i in range(count):
            for gap in range(1, count):
                check(band_digit(kind, i, 0, col) != gap+band_digit(kind, i, 0, (col+gap) % 32),
                      "non-Latin row")
    lower = upper = singletons = 0
    for i in range(count):
        tail = [int(d)-i for d in TAIL[kind][i]]
        prefix = [int(d)-i for d in PREFIX[kind][i]]
        peak = max(tail+prefix)
        lower += min(tail+prefix)
        upper += peak
        singletons += peak > max(tail) and prefix.count(peak) == 1
    return lower, upper, singletons


def verify():
    rec = json.loads(Path(__file__).with_name("even.json").read_text())
    w, a, base = rec["window"], rec["long_row"], rec["base"]
    check((w, a, base) == (10, 5, 14), "unexpected record")
    rows = list(product((0, 1), range(-w, w+1)))
    modified = {}
    extrema = []
    for kind, origin, shift in rec["bands"]:
        extrema.append(band_bounds(kind))
        for i in range(len(PREFIX[kind])):
            row = (0, origin+i)
            check(row in rows and row not in modified, "overlapping bands")
            modified[row] = (kind, shift, i)
    long_rows = ((0, a), (1, a-base))
    check(all(row in rows and row not in modified for row in long_rows), "bad long row")
    check(tuple(map(sum, zip(*extrema))) == (-11, 15, 3), "incorrect displacement bounds")
    common = set()
    shifts = set()
    for k, witness in enumerate(rec["witnesses"]):
        h = witness["shift"]
        shifts.add(h)
        check(abs(h) <= 3, "shift beyond symbolic window")
        missing_columns, missing_symbols = {(1, h)}, {(0, h-1)}
        for b, r in rows:
            if (b, r) == (0, -1):  # the unmatched row of the cyclic near-transversal
                continue
            upper_half = (r < 0) if b == 0 else (r >= 0)
            missing_columns.add((b, r+h+upper_half))
            missing_symbols.add((0, 2*r+h+upper_half))
        cols = witness["columns"]
        check(len(cols) == len(rows), "wrong certificate length")
        cells, selected_cols, selected_syms = set(), set(), set()
        for (b, r), c in zip(rows, cols):
            q = 1 if (b, r) == long_rows[0] else b
            sign, d = 0, 0
            if (b, r) in modified:
                kind, shift, i = modified[b, r]
                d = band_digit(kind, i, q, c-shift)-i
            elif c % 2 == 0 and (b, r) in long_rows:
                sign = 1 if (b, r) == long_rows[0] else -1
                d = -sign*base
            selected_cols.add((q, c))
            selected_syms.add(((b+q+sign) % 2, r+c+d))
            cells.add(((b, r), (q, c)))
        check(selected_cols == missing_columns and len(selected_cols) == len(rows), "column defect")
        check(selected_syms == missing_symbols and len(selected_syms) == len(rows), "symbol defect")
        common = cells if k == 0 else common & cells
    check(len(shifts) >= 2 and not common, "common entry remains")
    print(f"{len(rec['witnesses'])} witnesses certified for every even m >= 100 (n = 2m).")


if __name__ == "__main__":
    verify()
