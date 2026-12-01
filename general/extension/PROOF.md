# An infinite family of Latin squares with pairwise-intersecting transversals and no pinned entry

This is a computer-assisted combinatorial argument. Its eight certificates are lists of permutations in [cores.json](cores.json). The standard-library verifier [check_family.py](check_family.py) checks inequalities and identities of affine functions over *all* parameter values. The construction uses the four-row pattern from Ghafari and Wanless's equation (11) and their signed displacement lemma. [Original paper](https://arxiv.org/html/2607.17547v1)

## Indexing

Fix one of the eight records. Write its two sizes as $s_0,s_1$, and put $b=s_0+s_1$. For an arbitrary integer $t\ge4$ let
$$
 a=s_0+4t,\quad m=b+8t,\quad n=2m,\qquad
 (O_0,O_1,O_2,O_3)=(0,a,m,m+a).
$$
Extend the notation by $O_4=n$, and repeat the sizes with $s_2=s_0,s_3=s_1$. Positions in the square are taken modulo $n$. In zone $j$, the interval $[O_j,O_j+s_j)$ consists of core rows. The next $4t$ rows split into $t$ consecutive blocks of four, ending at $O_{j+1}$.

## The Latin square

Start with $L(r,c)=r+c\pmod n$. In a four-row ordinary block starting at $x$, interchange rows $x+1,x+3$ in every column congruent to $x$ modulo 2. The other changes are listed in the record's band tuples $(K,j,e,h,f)$, with origin $r_0=O_j+e$ and shift $l=O_h+f$. The cores and ordinary blocks have disjoint sets of affected rows. Use the following rules.

* For $K=P$, interchange rows $r_0,r_0+2$ in the columns congruent to $l$ modulo 2.
* For $K=X,Z$, put $L(r_0+i,c)=r_0+c+B_i((c-l)\bmod n)\pmod n$ for $0\le i<4$. The row strings for $X$ have a ten-position prefix followed by a repeated pair, in increasing column order. For $Z$, use the periodic four-position string throughout.

| $i$ | $X$ prefix | $X$ pair | $Z$ period |
|---:|---|---|---|
| 0 | 0300130030 | 02 | 0000 |
| 1 | 1222312313 | 13 | 1223 |
| 2 | 2013001201 | 20 | 2312 |
| 3 | 3131223122 | 31 | 3131 |

Each simple interchange preserves every column. In either affected row, the changed symbols are exactly one parity class and are translated by $\pm2$, so the row remains a permutation. Each column of an $X$ or $Z$ band permutes $0,1,2,3$. To check rows, a collision of $k+B_i(k)$ and $k'+B_i(k')$ modulo $n$ requires the cyclic distance between $k,k'$ to be at most 3. After optionally interchanging them, their forward separation $d$ satisfies $1\le d\le3$, and the collision requires $B_i(k)=d+B_i(k+d)$. Test the four-position cyclic windows of the displayed strings. For an even length at least 16, every $X$ window lies in its prefix, crosses one of the two prefix boundaries, or lies in its period-two tail. These same windows all occur at length 32. For $Z$, used only when $4\mid n$, all windows already occur in a single period. The verifier checks these finite windows. Thus every row and every column of the constructed square is a permutation.

## Every pair of transversals intersects

Give each entry its integer displacement $d$ from the addition table. The band rules give $d=B_i-i$ for digit bands, and $d=0,\pm2$ for simple interchanges. In particular, $L(r,c)\equiv r+c+d(r,c)\pmod n$. Every transversal uses all row, column and symbol indices, so its displacement total is congruent to $-n(n-1)/2\equiv m\pmod n$.

A simple interchange contributes $+2$ to the sum of row maxima and $-2$ to the sum of row minima. The ordinary blocks contribute $+8t,-8t$. The core row extrema are as follows. Each core contains three distinct $X$ bands. In row $i=2$ of each such band, displacement $+1$ is attained at exactly one column, the fourth digit of the prefix. All other entries in this row have displacement at most zero.

| $b$ | Core minimum sum | Core maximum sum | Number of witnesses |
|---:|---:|---:|---:|
| 17 | −12 | 18 | 5 |
| 19 | −14 | 20 | 4 |
| 20 | −15 | 21 | 4 |
| 21 | −16 | 22 | 4 |
| 22 | −17 | 23 | 4 |
| 23 | −18 | 24 | 5 |
| 24 | −19 | 25 | 5 |
| 26 | −21 | 27 | 5 |

The full sum of row minima is strictly greater than $-m$, and the sum of maxima is $m+1$. Hence every transversal has displacement total exactly $m$. Two disjoint transversals would collect at most twice each row maximum, with a loss of at least one from each of the three singleton-maximum rows. Their resulting total would be at most $2(m+1)-3=2m-1$, contradicting the required total $2m$.

## Transversal templates

Each witness record contains two signs. Extend them by $q_2=-q_0$, $q_3=-q_1$. Put $p=(1,3,0,2)$. In every ordinary block starting at $x$ in zone $j$, select the column
$$
 c=x+p_i+q_j\pmod n
$$
in row $x+i$. These four columns form $[x+q_j,x+4+q_j)$ modulo $n$. In row $i=1$ the selected column has parity $x$, and its displacement is 2. In row $i=3$ the parity is opposite to $x$, so its displacement is 0. The four selected symbols are $2x+(1,6,2,5)_i+q_j\pmod n$. The block starting at $x+m$ in the opposite zone has the opposite sign. Together the blocks cover $[2x,2x+8)$ exactly once, as is seen by adding both signs to the four displayed offsets.

Consequently, the remaining symbols are precisely the two intervals $[2O_j,2O_j+2s_j)$, $j=0,1$. The remaining columns form four intervals
$$
 [O_j+q_{j-1}, O_j+s_j+q_j)\pmod n,\qquad j=0,1,2,3
$$
with $q_{-1}=q_3$. To specify one core witness, enumerate core rows in zone order, then by increasing within-zone position. Enumerate the four remaining column intervals in zone order, then by increasing signed offset within each interval, reducing only the resulting positions modulo $n$. For each core row, the certificate gives the zero-based number of its chosen column in this list. This describes every selected cell without a search.

## Verifying the finite part for infinitely many orders

Represent an affine integer $A+B(t-4)$ by the pair $(A,B)$. It is nonnegative for every $t\ge4$ exactly when both integers are nonnegative. For a position $v$, try the quotient $k=\lfloor v(4)/n(4)\rfloor$, then check $0\le v-kn<n$ identically with this rule. Thus every reduction modulo $n$ used by the verifier has a certified quotient over the entire parameter range. For an $X$ prefix index below ten, the verifier requires slope zero. For a tail index it checks the lower bound ten identically and computes its parity from a slope that is divisible by two. Period-four lookups require a slope divisible by four.

For each supplied core permutation, the verifier evaluates $r+c+d(r,c)\pmod n$ symbolically with these rules. It compares the resulting coefficient pairs to the pairs for every position of the two required symbol intervals. The latter are genuinely distinct for all $t\ge4$, since the intervals are disjoint with the ordinary blocks between them. This proves each completed witness uses every row, column and symbol once. In every core row it finds two witness columns with a strict inequality valid for every $t\ge4$. In each ordinary zone it checks that both signs occur among the witnesses, so in each of its rows one witness selects a column displaced by two from another. Hence no cell belongs to every witness, and no cell is pinned.

The eight values $2b$ represent the eight even residues modulo 16. In each of their progressions, the last order below the certified range is $2b+48$. The largest of these excluded orders is $100$. Thus the construction covers **every even order at least 102**. Explicit certificates for every remaining even order are supplied in [X28.lean](../../X28.lean), [N30.lean](../../N30.lean) and the [small-order certificate set](../small/README.md). Ghafari and Wanless's Theorem 6 also supplies all these smaller cases except 30.

To reproduce the universal finite checks, run `python3 check_family.py` in this directory. No additional packages are required. [Bulk.lean](Bulk.lean) also proves the four-column permutation, the eight-symbol permutation modulo arbitrary even order, and separation of opposite signs in Lean 4.19.0. The global assembly of the blocks and the finite small-order coverage are described separately in the mathematical argument.

## Evaluating an individual order

[instance.py](instance.py) evaluates a single cell or one row of a witness using a bounded number of integer coordinates independent of the order. With zero-based indices, the following commands print a symbol, print the column and symbol selected by witness 1, and independently reconstruct each witness at order 10,002. A whole-square scan is available for smaller orders.

```sh
python3 instance.py cell 10002 11 29
python3 instance.py choice 10002 1 10001
python3 instance.py check 10002
python3 instance.py check 102 --full
```

## Checking the core arithmetic in Lean

Run `python3 -B verify_core_lean.py` in this directory. The script checks that the Lean record literals in [CoreData.lean](CoreData.lean) exactly match [cores.json](cores.json), compiles them and [CoreArithmetic.lean](CoreArithmetic.lean) from source into a temporary directory, and audits the axioms. The command accepts `--lean /path/to/lean` for another Lean 4.19.0 installation.

Lean's kernel checks the eight records with ordinary `decide`. The checks cover all core column and symbol permutations as pairs of affine coefficients, strict separation in each core row, the availability of both signs in the two bulk sectors, disjoint affected rows, the extremal displacement budgets, and the four-column windows of the digit bands. Generic Lean lemmas establish that the accepted modular quotients, constant residues, strict order comparisons and digit lookups evaluate as specified at every nonnegative value of the affine parameter. The universal Lean proof constructs the square, proves its Latin and intersection properties, and verifies the witness templates against actual cells for every nonnegative parameter. A final residue-class argument and the small-order certificates give `GhafariWanless.conjecture3`. [Latin property](FamilySquareLatin.lean) · [Pairwise intersection](IntersectionFamily.lean) · [Witness assembly](WitnessAssembly.lean) · [Main theorem](../../GhafariWanless.lean)
