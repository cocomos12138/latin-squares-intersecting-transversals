"""Generate cyclic Latin bands with a distinguished row maximum.

A band has w rows. In column c the row r receives symbol c + pi_c(r)
modulo n, with pi_c a permutation of 0,...,w-1. The transfer state
records, for each symbol c+j, the rows in which it has already appeared.
A closed n-step walk therefore describes a Latin rectangle.
"""
import argparse
import collections
import itertools
import json
import random
from pathlib import Path


def transfer(width):
    rows = range(width)
    choices = [
        [sum(1 << r for r in selected)
         for selected in itertools.combinations(rows, width - 1 - offset)]
        for offset in range(width - 1)
    ]
    states = list(itertools.product(*choices))
    index = {state: i for i, state in enumerate(states)}
    graph = [[] for _ in states]
    permutations = list(itertools.permutations(rows))
    for i, state in enumerate(states):
        for perm in permutations:
            used = list(state) + [0]
            if any(used[j] & (1 << r) for r, j in enumerate(perm)):
                continue
            for r, j in enumerate(perm):
                used[j] |= 1 << r
            # Column c has now expired. Exactly one row was missing c.
            graph[i].append((index[tuple(used[1:])], perm))
    return graph


def closes_at(ordinary, start, n):
    """ways[k][s] counts k-step walks from s to start using ordinary edges."""
    ways = [[0] * len(ordinary)]
    ways[0][start] = 1
    for _ in range(1, n):
        previous = ways[-1]
        ways.append([sum(previous[target] for target, _ in arcs)
                     for arcs in ordinary])
    return ways


def sample_walk(ordinary, ways, state, first, rng):
    path = [first]
    for remaining in range(len(ways) - 1, 0, -1):
        offset = rng.randrange(ways[remaining][state])
        for target, perm in ordinary[state]:
            size = ways[remaining - 1][target]
            if offset < size:
                path.append(perm)
                state = target
                break
            offset -= size
    return tuple(zip(*path))


def single_peak_too_high(row):
    peak = max(row)
    if row.count(peak) != 1:
        return False
    return peak - max(x for x in row if x < peak) > 1


def generate(graph, width, n, advance, rng, trials):
    """Sample bands having a singleton peak and prescribed row-maximum sum."""
    baseline = width * (width - 1) // 2
    walks = []
    seen = set()
    for caps in itertools.combinations_with_replacement(range(width), width):
        if sum(caps) != baseline + advance or caps[-1] != width - 1:
            continue
        for marked in range(width):
            if caps[marked] == 0 or (marked and caps[marked] == caps[marked - 1]):
                continue
            ordinary = [[] for _ in graph]
            special = []
            for source, arcs in enumerate(graph):
                for target, perm in arcs:
                    if any(a > b for a, b in zip(perm, caps)):
                        continue
                    if perm[marked] == caps[marked]:
                        special.append((source, target, perm))
                    else:
                        ordinary[source].append((target, perm))
            rng.shuffle(special)
            for start, second, first in special:
                ways = closes_at(ordinary, start, n)
                if not ways[n - 1][second]:
                    continue
                for _ in range(trials):
                    band = sample_walk(ordinary, ways, second, first, rng)
                    if any(max(row) != cap for row, cap in zip(band, caps)):
                        continue
                    if band in seen or any(single_peak_too_high(row) for row in band):
                        continue
                    seen.add(band)
                    low = sum(min(row) for row in band) - baseline
                    walks.append((low, band))
    return walks


def stats(square):
    n = len(square)
    symbols = set(range(n))
    if any(len(row) != n or set(row) != symbols for row in square):
        raise ValueError("invalid Latin row")
    if any(set(col) != symbols for col in zip(*square)):
        raise ValueError("invalid Latin column")
    deltas = [[(a - r - c + n // 2) % n - n // 2 for c, a in enumerate(row)]
              for r, row in enumerate(square)]
    unique = [(r, row.index(max(row))) for r, row in enumerate(deltas)
              if row.count(max(row)) == 1]
    return sum(map(min, deltas)), sum(map(max, deltas)), unique


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--seed', type=int, default=376131)
    parser.add_argument('--trials', type=int, default=2)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    banks = {}
    for width, advances in ((3, [1, 2, 3]), (4, [3, 4, 5, 6])):
        graph = transfer(width)
        for advance in advances:
            walks = generate(graph, width, 30, advance, rng, args.trials)
            banks[f'{width},{advance}'] = [band for _, band in walks]
            distribution = collections.Counter(low for low, _ in walks)
            print(width, advance, len(walks), sorted(distribution.items()))
    args.output.write_text(json.dumps(banks, separators=(',', ':')) + '\n')


if __name__ == '__main__':
    main()
