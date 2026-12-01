"""Verify the finite data and affine identities for t >= 4 in the four-zone construction."""
import json
from dataclasses import dataclass
from pathlib import Path

X_PREFIX = ("0300130030", "1222312313", "2013001201", "3131223122")
X_TAIL = ("02", "13", "20", "31")
Z_PERIOD = ("0000", "1223", "2312", "3131")
CORES = Path(__file__).with_name("cores.json")


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


@dataclass(frozen=True)
class Linear:
    """The integer constant + slope*u, for an arbitrary integer u = t-4 >= 0."""
    constant: int
    slope: int = 0

    def __add__(self, other):
        if isinstance(other, int):
            other = Linear(other)
        return Linear(self.constant + other.constant, self.slope + other.slope)

    __radd__ = __add__

    def __sub__(self, other):
        return self + other * -1

    def __mul__(self, factor):
        return Linear(self.constant * factor, self.slope * factor)

    def nonnegative(self):
        return self.constant >= 0 and self.slope >= 0

    def less(self, other):
        return (other - self - 1).nonnegative()

    def residue(self, period):
        require(self.slope % period == 0, "residue may depend on the parameter")
        return self.constant % period

    def reduce(self, order):
        remainder = self - order * (self.constant // order.constant)
        require(remainder.nonnegative() and remainder.less(order), "variable wrap count")
        return remainder


def digits(kind, row, column):
    if kind == "X":
        if column.constant < 10:
            require(column.slope == 0 and column.constant >= 0, "X-prefix may change")
            return int(X_PREFIX[row][column.constant])
        require((column - 10).nonnegative(), "X-tail may change")
        return int(X_TAIL[row][column.residue(2)])
    require(kind == "Z", "unknown digit band")
    return int(Z_PERIOD[row][column.residue(4)])


def check_digit_bands():
    """The circular windows of four columns used below stabilize once n >= 16."""
    for kind in ("X", "Z"):
        cols = [tuple(digits(kind, i, Linear(j)) for i in range(4)) for j in range(32)]
        require(all(sorted(col) == list(range(4)) for col in cols), "nonpermutation column")
        for j, col in enumerate(cols):
            for distance in (1, 2, 3):
                later = cols[(j + distance) % 32]
                require(all(v != distance + w for v, w in zip(col, later)), "row collision")


def check_core(core):
    s0, s1 = core["sizes"]
    sizes = (s0, s1, s0, s1)
    b = s0 + s1
    t = Linear(4, 1)
    a = t * 4 + s0
    m = t * 8 + b
    n = m * 2
    anchors = (Linear(0), a, m, m + a)
    rows = [o + i for o, size in zip(anchors, sizes) for i in range(size)]
    occupied = {}
    core_min = core_max = singleton_max = 0
    for kind, zone, first, shift_zone, offset in core["bands"]:
        require(0 <= zone < 4 and 0 <= shift_zone < 4, "unknown zone")
        require(kind in ("X", "Z", "P"), "unknown band type")
        shift = anchors[shift_zone] + offset
        if kind == "P":
            indices = [0, 2]
            core_min -= 2
            core_max += 2
        else:
            indices = range(4)
            if kind == "Z":
                require(b % 2 == 0, "Z requires order a multiple of four")
            for i in indices:
                period = X_TAIL[i] if kind == "X" else Z_PERIOD[i]
                prefix = X_PREFIX[i] if kind == "X" else ""
                values = [int(v) - i for v in prefix + period]
                peak = max(values)
                core_max += peak
                core_min += min(values)
                if all(int(v) - i < peak for v in period):
                    singleton_max += sum(int(v) - i == peak for v in prefix) == 1
        for i in indices:
            require(0 <= first+i < sizes[zone], "core band escapes the zone")
            r = anchors[zone] + first+i
            require(r not in occupied, "core row participates in two trades")
            occupied[r] = kind, i, shift
    # The four zones contribute t ordinary trades each with row minima -2 and maxima +2.
    require(core_min > -b and core_max == b+1 and singleton_max >= 3, "extremal bounds")

    def delta(row, column):
        trade = occupied.get(row)
        if trade is None:
            return 0
        kind, i, shift = trade
        j = (column - shift).reduce(n)
        if kind == "P":
            return (2 if i == 0 else -2) if j.residue(2) == 0 else 0
        return digits(kind, i, j) - i

    wanted_symbols = {o * 2 + i for o, size in zip(anchors[:2], sizes[:2])
                      for i in range(2 * size)}
    witness_columns = []
    sign_patterns = []
    for witness in core["witnesses"]:
        signs = witness["signs"]
        require(len(signs) == 2 and set(signs) <= {-1, 1}, "invalid bulk signs")
        q = signs + [-v for v in signs]
        columns = [(o + i).reduce(n) for z, (o, size) in enumerate(zip(anchors, sizes))
                   for i in range(q[z - 1], size + q[z])]
        order = witness["columns"]
        require(sorted(order) == list(range(len(rows))) and len(columns) == len(rows),
                "columns do not permute all core gaps")
        selected = [columns[k] for k in order]
        symbols = {(r + c + delta(r, c)).reduce(n) for r, c in zip(rows, selected)}
        require(symbols == wanted_symbols, "core symbols do not cover the two gaps identically")
        witness_columns.append(selected)
        sign_patterns.append(signs)
    for i in range(2):
        require({signs[i] for signs in sign_patterns} == {-1, 1}, "common bulk cell")
    for choices in zip(*witness_columns):
        require(any(x.less(y) for x in choices for y in choices), "possible common core cell")
    return b, len(witness_columns), core_min, core_max, singleton_max


if __name__ == "__main__":
    check_digit_bands()
    certificates = json.loads(CORES.read_text())
    results = [check_core(c) for c in certificates]
    require(len(results) == 8 and {b % 8 for b, *_ in results} == set(range(8)),
            "a residue class is missing")
    for b, witnesses, lower, upper, unique in results:
        print(f"n = {2*b} + 16t, all t >= 4: {witnesses} witness templates, "
              f"core min {lower}, max {upper}, {unique} singleton maxima")
