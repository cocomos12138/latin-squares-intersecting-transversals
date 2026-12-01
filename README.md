# Latin squares with pairwise-intersecting transversals and no pinned entry

This repository presents a computer-assisted proof of Ghafari–Wanless Conjecture 3 for every even order $n\ge 28$. For each such $n$, it constructs a Latin square in which any two transversals share a cell, yet every cell is missed by at least one transversal. A transversal uses every row, column, and symbol exactly once. The proof and certificates are available for independent review. [Proof for all even orders from 102](general/extension/PROOF.md) · [中文全文说明](general/README.md)

## Proof and certificates

| Even orders | Construction and evidence |
| --- | --- |
| 28 and 30 | Explicit squares and witnesses. Both existence theorems have complete Lean proofs. [Order 28](X28.lean) · [Order 30](N30.lean) |
| 32 through 100 | Individual certificates for all 35 orders. The verifier expands each square and checks the Latin property, a displacement bound for arbitrary pairs of transversals, and witnesses with empty common intersection. [Certificates and verification method](general/small/README.md) |
| 102 and above | Eight formulas cover all even residues modulo 16. Repeated blocks supply most entries of four or five transversals. A finite certificate for each formula supplies the remaining entries for every integer parameter in its range. [Construction and proof](general/extension/PROOF.md) · [Eight certificates](general/extension/cores.json) · [Symbolic verifier](general/extension/check_family.py) |

For the infinite families, write $n=2m$. Every transversal has total signed displacement $m$. Two disjoint transversals could attain at most $2m-1$ in total, because each of three rows has a unique cell of maximum displacement. This proves pairwise intersection. The explicit transversals settle the other property by choosing different columns somewhere among their choices in each row.

Lean checks the two base orders, the row and column properties of the four-row bands, the repeated blocks, and the eight sets of affine core calculations. The Lean theorem `GhafariWanless.conjecture3` combines the 37 small orders with eight infinite families. For arbitrary even order at least 28 it produces a Latin square, proves intersection for every pair of transversals, and proves that each cell is missed by a transversal. Its transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. [Main theorem](GhafariWanless.lean) · [No-pinned-entry proof](general/extension/WitnessAssembly.lean) · [Intersection proof](general/extension/IntersectionFamily.lean) [Band lemmas](general/extension/BandLatin.lean) · [Block lemmas](general/extension/Bulk.lean) · [Core arithmetic](general/extension/CoreArithmetic.lean)

## Reproduce the checks

To build just the full theorem with Lean 4.19.0 and Python 3.9+, run `lake build` from the repository root. The build generates certificates from the included data, checks the statement and its axioms, and installs the checked modules in Lake’s local build directory. Other Lean files can then use `import GhafariWanless`.

To also run the independent numerical checks, run from the repository root with Python 3.9 or later. The Python checks use the standard library. To replay the Lean checks as well, place the Lean 4.19.0 executable on your PATH and run the first command below. The run ends with `All requested checks passed.` [Recorded output](general/verification.txt) · [Lean 4.19.0 releases](https://github.com/leanprover/lean4/releases/tag/v4.19.0)

```sh
python3 general/verify_all.py
```

For a Lean installation elsewhere, give the executable's path explicitly. To run just the Python checks, use the second command.

```sh
python3 general/verify_all.py --lean /absolute/path/to/lean
python3 general/verify_all.py --python-only
```

To inspect one instance of the infinite construction, the following command reconstructs the witness transversals at order 10,002 and checks that they have empty common intersection.

```sh
python3 general/extension/instance.py check 10002
```

## Source and provenance

Afsane Ghafari and Ian M. Wanless posed the statement as Conjecture 3 and verified it at order 28 and at each even order from 32 through 10,000. The construction here uses their signed displacement argument and a four-row pattern from their equation (11). The order-28 certificate uses their square. [Original paper](https://arxiv.org/html/2607.17547v1)

OpenAI Codex assisted with the construction search, proof development, programming, and drafting. The order-30 result was previously posted on MathDB as partial progress. [Order-30 MathDB contribution](https://mathdb.com/p/376131#s1) · [Original order-30 project notes in Chinese](ORDER30.zh.md)
