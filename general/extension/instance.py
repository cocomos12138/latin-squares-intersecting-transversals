"""Evaluate the four-zone square and its transversals at a concrete even order."""
import argparse
import json
from bisect import bisect_right
from pathlib import Path


class Family:
    def __init__(self, order):
        cores = json.loads(Path(__file__).with_name("cores.json").read_text())
        for record in cores:
            s0, s1 = record["sizes"]
            t, rem = divmod(order - 2*(s0+s1), 16)
            if rem == 0 and t >= 4:
                break
        else:
            raise ValueError("order lies outside the four-zone constructions")

        self.n = order
        a = s0 + 4*t
        self.sizes = (s0, s1, s0, s1)
        self.origins = (0, a, order//2, order//2+a)
        self.trades = {}
        for kind, zone, first, shift_zone, offset in record["bands"]:
            origin = self.origins[zone] + first
            shift = self.origins[shift_zone] + offset
            indices = [0, 2] if kind == "P" else range(4)
            for i in indices:
                self.trades[origin+i] = (kind, i, shift)
        core_rows = [o+i for o, size in zip(self.origins, self.sizes) for i in range(size)]
        self.witnesses = []
        for witness in record["witnesses"]:
            signs = witness["signs"] + [-s for s in witness["signs"]]
            gap = [(o+i) % order for j, (o, size) in enumerate(zip(self.origins, self.sizes))
                   for i in range(signs[j-1], size+signs[j])]
            self.witnesses.append((signs, dict(zip(core_rows, (gap[k] for k in witness["columns"])))))

    def _position(self, r):
        if not 0 <= r < self.n:
            raise ValueError("row is outside the square")
        z = bisect_right(self.origins, r)-1
        pos = r - self.origins[z] - self.sizes[z]
        return z, pos

    def displacement(self, r, c):
        """Return the signed, unwrapped adjustment to r+c."""
        if not 0 <= c < self.n:
            raise ValueError("column is outside the square")
        _, pos = self._position(r)
        if pos >= 0:
            i = pos % 4
            if (c-r+i) % 2:
                return 0
            return (0, 2, 0, -2)[i]
        band = self.trades.get(r)
        if band is None:
            return 0
        kind, i, shift = band
        k = (c-shift) % self.n
        if kind == "P":
            return (2 if i == 0 else -2) if k % 2 == 0 else 0
        if kind == "Z":
            pattern = ("0000", "1223", "2312", "3131")
            return int(pattern[i][k % 4])-i
        if k < 10:
            prefix = ("0300130030", "1222312313", "2013001201", "3131223122")
            return int(prefix[i][k])-i
        suffix = ("02", "13", "20", "31")
        return int(suffix[i][k % 2])-i

    def cell(self, r, c):
        return (r+c+self.displacement(r, c)) % self.n

    def choice(self, witness, r):
        """Return the selected column in row r of the witness with this zero-based index."""
        z, pos = self._position(r)
        if not 0 <= witness < len(self.witnesses):
            raise ValueError("witness index is out of range")
        signs, core = self.witnesses[witness]
        if pos < 0:
            return core[r]
        i = pos % 4
        return (r-i+(1, 3, 0, 2)[i]+signs[z]) % self.n

    def check(self, full=False):
        """Recompute all witness permutations and their intersection. Optional whole-square checks."""
        n = self.n
        w = len(self.witnesses)
        for k in range(w):
            cols = bytearray(n)
            symbols = bytearray(n)
            for r in range(n):
                c = self.choice(k, r)
                symbol = self.cell(r, c)
                if cols[c] or symbols[symbol]:
                    raise ValueError("repeated witness column or symbol")
                cols[c] = symbols[symbol] = 1
        for r in range(n):
            first = self.choice(0, r)
            if all(self.choice(k, r) == first for k in range(1, w)):
                raise ValueError("a cell belongs to every witness")
        if full:
            alphabet = set(range(n))
            low = high = pair = 0
            for r in range(n):
                if {self.cell(r, c) for c in range(n)} != alphabet:
                    raise ValueError("not a Latin row")
                if {self.cell(c, r) for c in range(n)} != alphabet:
                    raise ValueError("not a Latin column")
                values = sorted(self.displacement(r, c) for c in range(n))
                low += values[0]
                high += values[-1]
                pair += values[-1] + values[-2]
            if not (low > -n//2 and high == n//2+1 and pair < n):
                raise ValueError("uncertified displacement bounds")
            print(f"All {n} rows and columns passed. Displacement bounds: {low}, {high}, {pair}.")
        print(f"Order {n}: {w} valid transversals, no common cell.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cli = parser.add_subparsers(dest="command", required=True)
    cell = cli.add_parser("cell", help="print the symbol in a specified cell")
    choice = cli.add_parser("choice", help="print the selected column and symbol")
    check = cli.add_parser("check", help="check every witness directly at the chosen order")
    for sub in (cell, choice, check):
        sub.add_argument("order", type=int)
    cell.add_argument("row", type=int)
    cell.add_argument("column", type=int)
    choice.add_argument("witness", type=int)
    choice.add_argument("row", type=int)
    check.add_argument("--full", action="store_true", help="also inspect every cell of the square")
    args = parser.parse_args()
    family = Family(args.order)
    if args.command == "cell":
        print(family.cell(args.row, args.column))
    elif args.command == "choice":
        c = family.choice(args.witness, args.row)
        print(c, family.cell(args.row, c))
    else:
        family.check(args.full)


if __name__ == "__main__":
    main()
