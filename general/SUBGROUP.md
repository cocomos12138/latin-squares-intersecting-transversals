# A second construction at orders $30q$

For $q>0$ congruent to 0 or 1 modulo 4 there is also a direct way to lift the order-30 example. This is an independent infinite subfamily. It does not enter the four-zone proof.

Let $N=30q$, let $H=q\mathbb Z_N$ and identify $H$ with $\mathbb Z_{30}$ by multiplication by $q$. In the cyclic addition table of order $N$, replace the subtable on $H\times H$ by the scaled order-30 Latin square. This preserves row and column permutations, since exactly the symbols in $H$ are replaced in each affected line.

On $H\times H$, give the cell with base coordinates $i,j$ weight $q d(i,j)$, where $d$ is the signed displacement in the order-30 proof. Give every other cell weight zero. A cell's weight is congruent to its symbol minus row minus column modulo $N$. For an arbitrary transversal, the total weight divided by $q$ is therefore 15 modulo 30. Within each of the 30 subgroup rows the scaled-down contribution is either a base displacement or zero. Adding two zero slots to the multiset of base displacements in each row gives row-minimum sum $-14$, row-maximum sum $16$, and sum of the two largest values per row $29$. These three finite calculations are recomputed in [subgroup.py](subgroup.py). Every transversal thus has scaled-down total 15. Two disjoint transversals give at most 29, although they would require 30. The zero slots account for distinct cells in columns outside the subgroup.

To produce witnesses, take a frame starter in $\mathbb Z_{2q}\setminus\{0,q\}$. Its unordered pairs $x,y$ partition this complement, and all directed differences $x-y,y-x$ partition it as well. Such a starter exists for the stated congruence classes. At $q=1$ the complement is empty. [C.-D. Wang, *A note on frame starters*, Theorem 1](https://doi.org/10.1017/S0004972700017019)

For each ordered pair $x,y$ arising from a starter pair, set $v=(-y)\bmod 2q$. For $0\le i<15$ select column $v+2qi$ in row $x+2qi$. These rows and columns each cover $\mathbb Z_N\setminus H$. At a fixed symbol residue $x-y\pmod{2q}$, the upper coordinate of the selected symbol is $2i+\lfloor (x+v)/(2q)\rfloor\pmod{15}$. This takes all 15 values since 2 is invertible modulo 15. Hence the symbols also cover the complement.

For base witness $j=0,1,2$, translate all of its outside columns by $jq$ modulo $N$. The outside columns and symbols still independently cover the complement. On $H$, use the corresponding scaled base witness. The resulting three transversals have empty common intersection. In a subgroup row this follows from the base certificate, and on each outside row the three selected columns are distinct. This establishes both properties at order $30q$.

To reconstruct and check individual orders, run `python3 general/subgroup.py 336 337 341` from the project root. The code stores linear-length lists and constructs orders 10,080, 10,110 and 10,230 directly.
