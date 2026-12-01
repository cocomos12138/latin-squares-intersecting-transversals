"""Independent integer checker for pairwise intersection and no pinned cell."""

import argparse
import json
from pathlib import Path


def read_rows(path):
    return [list(map(int, line.split())) for line in Path(path).read_text().splitlines()
            if line.strip()]


def latin_order(square):
    n = len(square)
    if n < 2 or n % 2:
        raise ValueError("this certificate requires positive even order at least 2")
    alphabet = list(range(n))
    if any(sorted(row) != alphabet for row in square):
        raise ValueError("invalid row or symbol range")
    if any(sorted(col) != alphabet for col in zip(*square)):
        raise ValueError("invalid column")
    return n


def displacements(square, sign=1):
    n = len(square)
    return [[(sign * (s - r - c) + n // 2) % n - n // 2
             for c, s in enumerate(row)] for r, row in enumerate(square)]


def structural_bound(square, sign=1):
    n = len(square)
    ordered = [sorted(row) for row in displacements(square, sign)]
    lower = sum(row[0] for row in ordered)
    upper = sum(row[-1] for row in ordered)
    pair_upper = sum(row[-1] + row[-2] for row in ordered)
    # In a transversal the row, column and symbol labels are all permutations.
    # The displacement sum is therefore -sign*n*(n-1)/2 modulo n.
    target = lower + (-sign * (n * (n - 1) // 2) - lower) % n
    return {"sign": sign, "row_min_sum": lower, "row_max_sum": upper,
            "least_admissible_sum": target, "disjoint_pair_upper": pair_upper,
            "two_transversal_lower": 2 * target,
            "pairwise_certified": pair_upper < 2 * target}


def check_transversals(square, witnesses):
    n = len(square)
    alphabet = list(range(n))
    if not witnesses:
        raise ValueError("no transversal supplied")
    for i, cols in enumerate(witnesses):
        if sorted(cols) != alphabet:
            raise ValueError(f"witness {i} does not give a permutation of columns")
        if sorted(square[r][c] for r, c in enumerate(cols)) != alphabet:
            raise ValueError(f"witness {i} does not give a permutation of symbols")
    return [(r, c) for r, c in enumerate(witnesses[0])
            if all(cols[r] == c for cols in witnesses[1:])]


def check(instance):
    square = instance["square"]
    n = latin_order(square)
    witnesses = instance["transversals"]
    common = check_transversals(square, witnesses)
    bounds = [structural_bound(square, s) for s in (1, -1)]
    if common:
        raise ValueError(f"witnesses still share {common}")
    if not any(b["pairwise_certified"] for b in bounds):
        raise ValueError("the signed displacement tests did not certify pairwise intersection")
    return {"order": n, "latin": True, "witnesses": len(witnesses),
            "common_cells": common, "bounds": next(b for b in bounds if b["pairwise_certified"])}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    options = parser.parse_args()
    print(json.dumps(check(json.loads(options.instance.read_text())), indent=2))
