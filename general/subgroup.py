"""Construct and check the subgroup lift of N30 at orders 30q, q=0,1 mod 4."""

import argparse
import json
from pathlib import Path


def frame_starter(q):
    """Wang, A note on frame starters, section 2, lemmas 1, 2 and 3."""
    if q <= 0 or q % 4 not in (0, 1):
        raise ValueError("q must be positive and congruent to 0 or 1 modulo 4")
    if q == 1:
        return []
    if q % 4 == 0:
        k = q // 4
        pairs = [(2*k-1-2*i, 2*k+1+2*i) for i in range(k)]
        pairs += [(4*k-2-2*i, 4*k+2+2*i) for i in range(k-1)]
        pairs += [(2*k, 8*k-1)]
        pairs += [(6*k-1+i, 8*k-2-i) for i in range(k)]
        pairs += [(2*k-2-2*i, 4*k+1+2*i) for i in range(k-1)]
    elif q % 8 == 1:
        k = q // 8
        pairs = [(4*k-i, 4*k+1+i) for i in range(2*k)]
        pairs += [(11*k+1-i, 15*k+2+i) for i in range(k)]
        pairs += [(k-i, 7*k+1+i) for i in range(k)]
        pairs += [(12*k+2, 14*k+2)]
        pairs += [(14*k+1-i, 14*k+3+i) for i in range(k-1)]
        pairs += [(10*k+1-i, 12*k+3+i) for i in range(k)]
        pairs += [(7*k-i, 11*k+2+i) for i in range(k)]
        pairs += [(2*k-i, 8*k+2+i) for i in range(k)]
    else:
        k = q // 8
        if k == 0:
            return [(8, 9), (1, 3), (4, 7), (2, 6)]
        pairs = [(4*k+1-2*i, 4*k+3+2*i) for i in range(2*k+1)]
        pairs += [(4*k+2-2*i, 4*k+6+2*i) for i in range(2*k+1)]
        pairs += [(14*k+8, 14*k+9)]
        pairs += [(10*k+7-i, 14*k+10+i) for i in range(2*k)]
        pairs += [(4*k+4, 12*k+7), (8*k+7, 12*k+8)]
        pairs += [(12*k+6-i, 12*k+9+i) for i in range(2*k-1)]
    return pairs


def outside_columns(q):
    small_modulus = 2*q
    pairs = frame_starter(q)
    residues = set(range(small_modulus)) - {0, q}
    assert sorted(x for pair in pairs for x in pair) == sorted(residues)
    differences = [(x-y) % small_modulus for a,b in pairs for x,y in ((a,b),(b,a))]
    assert sorted(differences) == sorted(residues)
    columns = {}
    for a, b in pairs:
        for x, partner in ((a,b), (b,a)):
            y = -partner % small_modulus
            for i in range(15):
                columns[x + small_modulus*i] = y + small_modulus*i
    return columns


def verify(q, core):
    n = 30*q
    square, witnesses = core["square"], core["transversals"]
    padded = [sorted([0, 0] + [(s-r-c+15) % 30 - 15 for c,s in enumerate(row)])
              for r,row in enumerate(square)]
    assert sum(row[0] for row in padded) == -14
    assert sum(row[-1] for row in padded) == 16
    assert sum(row[-2]+row[-1] for row in padded) == 29
    outside = outside_columns(q)
    common = None
    labels = set(range(n))
    for j, witness in enumerate(witnesses):
        cols = [(outside[r] + j*q) % n if r % q else q*witness[r//q]
                for r in range(n)]
        syms = [(r+c) % n if r % q or c % q else q*square[r//q][c//q]
                for r,c in enumerate(cols)]
        assert set(cols) == set(syms) == labels
        cells = set(enumerate(cols))
        common = cells if common is None else common & cells
    assert common == set()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", nargs="+", type=int)
    args = parser.parse_args()
    core_file = Path(__file__).resolve().parents[1] / "data" / "N30.json"
    core = json.loads(core_file.read_text())
    for q in args.q:
        verify(q, core)
        print(f"n={30*q}: three valid witnesses, empty common intersection, padded bounds checked")
