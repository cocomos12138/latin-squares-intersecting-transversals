"""Place one generated band and two translated X-type bands in the cyclic table."""
import argparse
import json
import random
from pathlib import Path

from bands import stats


def x_band(n):
    """Rows 0–3 of Equation (11) in Ghafari–Wanless, used as a local trade."""
    band = [[] for _ in range(4)]
    for a in range(4):
        for b in range(n):
            difference = b - a
            if a == 0 and difference in (1, 5, 8):
                delta = 3
            elif a in (0, 1) and b > 10 and b % 2 == 1:
                delta = 2
            elif a == 1 and difference in (3, 6, 8):
                delta = 2
            elif a == 1 and difference in (0, 1, 2, 5):
                delta = 1
            elif (a, b) in ((0, 4), (2, 3)):
                delta = 1
            elif a == 2 and difference in (0, 4, 7):
                delta = -1
            elif a == 3 and difference in (1, 2, 5, 6):
                delta = -1
            elif (a in (2, 3) and b != 9 and b % 2 == 1
                  and (a, b) not in ((2, 3), (2, 7), (3, 5))):
                delta = -2
            elif a == 2 and difference in (2, 6):
                delta = -2
            else:
                delta = 0
            band[a].append(a + delta)
    return band


def make_square(components, n):
    square = [[(r + c) % n for c in range(n)] for r in range(n)]
    for offset, shift, band in components:
        for r, row in enumerate(band):
            square[offset + r] = [
                (offset + c + row[(c - shift) % n]) % n for c in range(n)
            ]
    return square


def has_latin_support(square, special):
    """Necessary test: after omitting each critical cell, every free row,
    column and symbol must retain at least one eligible entry."""
    n = len(square)
    deltas = [[(val - r - c + n // 2) % n - n // 2 for c, val in enumerate(row)]
              for r, row in enumerate(square)]
    for omit, _ in special:
        retained = [(r, c, square[r][c]) for r, c in special if r != omit]
        rows_taken = {r for r, c, s in retained}
        cols_taken = {c for r, c, s in retained}
        syms_taken = {s for r, c, s in retained}
        if len(cols_taken) != len(retained) or len(syms_taken) != len(retained):
            return False
        available = [set(), set(), set()]
        for r, ds in enumerate(deltas):
            if r in rows_taken:
                continue
            required = max(ds) - (r == omit)
            for c, d in enumerate(ds):
                s = square[r][c]
                if d == required and c not in cols_taken and s not in syms_taken:
                    for values, entry in zip(available, (r, c, s)):
                        values.add(entry)
        if any(len(values) != n - len(retained) for values in available):
            return False
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bank', type=Path, required=True)
    parser.add_argument('--count', type=int, default=15)
    parser.add_argument('--tries', type=int, default=10000)
    parser.add_argument('--seed', type=int, default=376131)
    parser.add_argument('--dest', type=Path, required=True)
    args = parser.parse_args()
    if args.tries < 1 or args.count < 1:
        parser.error('count and tries must be positive')
    rng = random.Random(args.seed)
    data = json.loads(args.bank.read_text())
    x = x_band(30)
    banks = [data['4,4'], [x], [x]]
    found = 0
    args.dest.mkdir(parents=True, exist_ok=True)
    for attempt in range(args.tries):
        # Distinct compressed starts ensure four-row bands are disjoint.
        offset = sorted(rng.sample(range(21), 3))
        offsets = [v + 3 * i for i, v in enumerate(offset)]
        components = [(pos, rng.randrange(30), rng.choice(bank))
                      for pos, bank in zip(offsets, banks)]
        square = make_square(components, 30)
        low, high, special = stats(square)
        if high != 16 or low <= -15 or len(special) < 3:
            continue
        if not has_latin_support(square, special):
            continue
        target = args.dest / f'candidate-{found:03d}.txt'
        target.write_text(''.join(' '.join(map(str, row)) + '\n' for row in square))
        print(attempt, target, low, high, special, flush=True)
        found += 1
        if found >= args.count:
            break
    print('tested', attempt + 1, 'retained', found)


if __name__ == '__main__':
    main()
