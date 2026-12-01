"""Uniform witnesses for n = 2m, odd m >= 100. Only Python's standard library."""
from itertools import product

# Each word gives B_i(0),...,B_i(11); the last two digits repeat from 12 on.
PREFIX = ("030013003002", "122231231313", "201300120120", "313122312231")
TAIL = ("02", "13", "20", "31")
BANDS = ((7, 5), (0, -3), (-8, -8))
W = 11
CORE = [(b, x) for b in (0, 1) for x in range(-W, W + 1)]

# Rows appear in CORE order. A column uses its row's anchor except at row (0,6),
# whose column uses anchor 1. The data are the column offsets at these anchors.
COLUMNS = {
    1: (
        -9,-8,-5,-7,-4,4,-6,-3,-2,-1,1,2,10,0,3,5,7,-5,6,9,8,11,12,
        -10,-9,-8,-7,-6,-4,-3,-2,-1,3,0,2,7,5,1,6,10,8,4,9,11,12,13,
    ),
    -1: (
        -11,-8,-10,-7,-9,-5,-6,2,-3,-1,-4,-2,8,0,3,1,4,-9,6,9,5,7,10,
        -12,-11,-8,-7,-6,-10,-4,-3,-5,-2,1,-1,3,0,4,8,5,2,6,7,9,10,11,
    ),
    0: (
        -10,-6,-9,-7,-4,-5,-8,-3,3,0,-2,5,1,9,-1,6,2,-11,10,4,8,7,11,
        -8,-10,-6,-9,-7,-5,0,-4,-3,-2,2,-1,4,1,3,5,8,6,9,7,10,11,12,
    ),
    3: (
        -7,-5,-4,-3,1,-1,-6,4,-2,6,2,5,12,0,3,10,7,-5,13,9,8,11,14,
        -8,-7,-3,-6,-2,-4,-1,2,0,1,3,7,4,8,10,5,6,11,9,12,13,14,15,
    ),
}


def digit(i, b, x):
    # The column represented by (b,x) is b*m+x mod 2m. Odd m gives parity b+x.
    if b == 0 and 0 <= x < 12:
        return int(PREFIX[i][x])
    return int(TAIL[i][(b + x) % 2])


def symbol(row, col):
    """Evaluate in C2 x Z, which maps additively to Z/(2m) by (b,x) -> bm+x."""
    p, x = row
    q, y = col
    anchor, offset = (p + q) % 2, x + y
    if p == 0:
        for start, shift in BANDS:
            i = x - start
            if 0 <= i < 4:
                return anchor, offset + digit(i, q, y - shift) - i
    if (q + y) % 2 == 0:
        if row == (0, 6):
            return 1 - anchor, offset - 17
        if row == (1, -11):
            return 1 - anchor, offset + 17
    return anchor, offset


def core_column(row, y):
    return (1 if row == (0, 6) else row[0]), y


def upper_half(row):
    b, x = row
    return int((b == 0 and x < 0) or (b == 1 and x >= 0))


def check_symbolic():
    # For a row of B, the map c -> c+B_i(c) can collide only at cyclic
    # separations h=1,2,3. Every even period >=20 has the same prefix and tail.
    even_period = 80
    profiles = [[digit(i, 0, c) for c in range(even_period)] for i in range(4)]
    assert all(sorted(col) == list(range(4)) for col in zip(*profiles))
    for row in profiles:
        for c, h in product(range(even_period), (1, 2, 3)):
            assert row[c] - row[(c + h) % even_period] != h
    deltas = [[v - i for v in row] for i, row in enumerate(profiles)]
    assert [min(r) for r in deltas] == [0, 0, -2, -2]
    assert [max(r) for r in deltas] == [3, 2, 1, 0]
    assert [c for c, d in enumerate(deltas[2]) if d == 1] == [3]

    common = None
    for h, offsets in COLUMNS.items():
        assert len(CORE) == len(offsets)
        cols = [core_column(row, y) for row, y in zip(CORE, offsets)]
        syms = [symbol(r, c) for r, c in zip(CORE, cols)]
        required_columns = {(b, x + h + upper_half((b, x))) for b, x in CORE}
        required_columns.add((1, h))
        required_symbols = {(0, 2*x + h + upper_half((b, x))) for b, x in CORE}
        assert len(set(cols)) == len(CORE) and set(cols) == required_columns
        assert len(set(syms)) == len(CORE) and set(syms) == required_symbols
        # Thus reduction mod 2m cannot identify different pairs when m>=100.
        labels = set(cols) | set(syms) | set(CORE)
        assert all(abs(x) < 49 for b, x in labels)
        cells = set(zip(CORE, cols))
        common = cells if common is None else common & cells
    assert not common


def check_numerical(m):
    """Optional independent replay in ordinary integers with actual 2m labels."""
    assert m >= 100 and m % 2 == 1
    n = 2*m
    def entry(r, c):
        for start, shift in BANDS:
            i = (r - start) % n
            if i < 4:
                u = (c - shift) % n
                d = (int(PREFIX[i][u]) if u < 12 else int(TAIL[i][u % 2])) - i
                return (r + c + d) % n
        if c % 2 == 0 and r in (6, m-11):
            return ((m-11 if r == 6 else 6) + c) % n
        return (r+c) % n
    columns = []
    for h, data in COLUMNS.items():
        cols = [(r+h+(r>=m))%n for r in range(n)]
        for row, offset in zip(CORE, data):
            b, x = row
            q, y = core_column(row, offset)
            cols[(b*m + x)%n] = (q*m + y)%n
        assert len(set(cols)) == n
        assert len({entry(r,c) for r,c in enumerate(cols)}) == n
        columns.append(cols)
    assert all(len(set(t)) > 1 for t in zip(*columns))


if __name__ == "__main__":
    check_symbolic()
    for half in (101, 103, 151, 5001, 5003, 10007):
        check_numerical(half)
    print("Four symbolic witnesses verified for all odd m >= 100.")
