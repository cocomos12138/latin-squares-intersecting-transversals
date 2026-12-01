# Finite certificates for orders 32 through 100

[certificates.json](certificates.json) contains one square description and three to five transversal witnesses for every even order from 32 to 100 inclusive. Each witness lists the chosen column in increasing row order, starting at row 0. The inputs were obtained by a finite search over disjoint row bands and exact cover of rows, columns and symbols. Checking the certificates requires no search.

A square starts as the cyclic addition table of order $n$. A band triple gives its type, first row $o$, and column shift $t$. Put $k=(c-t)\bmod n$. For row $r=o+i$, add the following displacement to $r+c$ and reduce modulo $n$.

| Band | Displacement |
|---|---|
| X | $B_i(k)-i$ using the four-row X pattern in [the infinite construction](../extension/PROOF.md). |
| Y | Use $B_i(k)-i$ with the three digit rows given below. |
| P | For even $k$, use the three displacements $(2,0,-2)$ in order. For odd $k$, use zero. |

The three Y digit rows are $2,0,1,1,…$; $0,2,0,2,…$; and $1,1,2,0,2,0,…$.

Run `python3 general/small/small.py` from the project root. The program expands each square and calls [check_instance.py](../../check_instance.py), which checks permutation rows and columns, every witness and their empty common intersection, and the rowwise signed displacement bounds. In every instance a transversal's displacement sum is at least $n/2$, while the rowwise upper bound for a pair of disjoint transversals is $n-1$. Use `python3 general/small/small.py --export 32` to write the expanded order-32 instance to standard output.

The full Lean build checks every one of these 35 orders. The generator supplies the expanded table, right inverses for each row, column and transversal, and row displacement bounds. Lean verifies these identities and both intersection properties by ordinary kernel reduction. The resulting existence theorems are combined with the order-28 and order-30 proofs. [Lean checker and soundness proofs](SmallReflection.lean) · [Certificate generator](lean_certificates.py)
