# A uniform construction in orders 2 modulo 4

Let $m$ be odd and at least 100, and $n=2m$. We construct a Latin square of order $n$ whose transversals pairwise intersect and have empty common intersection. All row, column and symbol labels are taken modulo $2m$. The certificate and its arithmetic checks are in [odd_family.py](odd_family.py).

## Square and universal intersection bound

Start from the cyclic addition table. Use a four-row array $B_i(u)$ for $0 ≤ i < 4$. Its first twelve columns and its two alternating tail columns, in row order, are

```text
030013003002  02
122231231313  13
201300120120  20
313122312231  31
```

For $u=12,13,14,…,n-1$, continue the tail in the given order. This is the local four-row pattern of [Ghafari and Wanless, equation (11)](https://arxiv.org/html/2607.17547v1). For the three pairs $(o,t)=(7,5),(0,-3),(-8,-8)$, put $L(o+i,c)=o+c+B_i((c-t)\bmod n)$. Finally interchange rows 6 and $m-11$ in every even column. Their difference is $m-17$, an even integer. All other entries are unchanged.

In a four-row band each column permutes the four original symbols. Each band row is Latin because $u ↦ u+B_i(u)$ is injective modulo $n$. Since $0 ≤ B_i ≤ 3$, any collision would give $B_i(u)-B_i(u+j)=j$ for some $1 ≤ j ≤ 3$, with cyclic column indices. For fixed $j$ this only requires inspecting $u=0,…,11$, the two tail parities at $u=12,13$, and $u=n-3,n-2,n-1$. These cases have the same digits for every even $n ≥ 20$. The verifier uses period 80. The two-row swap also preserves the Latin property, since the affected rows have the same parity and previously each contained its entire parity class on the even columns.

Write $σ$ for the total small displacement in the three four-row bands along a transversal. Each band's row minima of $B_i-i$ are $(0,0,-2,-2)$, its maxima are $(3,2,1,0)$, and in its third row the maximum 1 is attained only at column $t+3$. Thus $-12 ≤ σ ≤ 18$. Let $q$ be the indicator that row 6 selects an even column, minus the corresponding indicator for row $m-11$. The transversal displacement sum is $σ+q(m-17)$ modulo $2m$. Since row, column and symbol sequences each run through all labels, this sum equals $m$ modulo $2m$. For $q=0$ this is impossible by the bounds. For $q=-1$ it would force $σ ≡ -17$ modulo $2m$, also impossible. Thus $q=1$ and $σ=17$. Only one unit is lost from the sum 18 of the row maxima. Every transversal must therefore contain at least two of the three singleton maxima, and every two transversals intersect.

## Four transversals with no shared entry

Use pairs $(b,x) ∈ C_2 × ℤ$ as labels for $bm+x$ modulo $2m$. Addition of pairs respects reduction to the square. All bounded labels below have $|x| < 49$, so they remain distinct at $m ≥ 100$. Take the 46 core rows with $b=0,1$ and $-11 ≤ x ≤ 11$. For $h=1,-1,0,3$, assign columns outside the core by $f_h(r)=r+h+[r≥m]$ modulo $2m$, using representatives $0 ≤ r < 2m$.

All modified rows are in the core. The map $f_h$ on all rows misses column $m+h$ and uses column $h$ twice, at $r=0,2m-1$. Both are core rows. Consequently the column holes after restricting to the exterior rows are precisely $f_h(\mathrm{core}) ∪ \{m+h\}$. The exterior symbol formula is $r+f_h(r)=2r+h+[r≥m]$. On the two full half-intervals this formula bijects onto the two parity classes, so the symbol holes are precisely its image on the core.

The four lists in `COLUMNS` give the core column offsets, first for rows $(0,-11),…,(0,11)$, then for $(1,-11),…,(1,11)$. Every column uses its row's anchor $b$ except at row $(0,6)$, whose column uses anchor 1. On a core row $r=(b,x)$, set $j=1$ if $b=0,x<0$ or $b=1,x≥0$, and $j=0$ otherwise. For each $h$, the 46 columns form the set of pairs $(b,x+h+j)$ together with $(1,h)$. The 46 corresponding symbols form the set of pairs $(0,2x+h+j)$. Both sets have size 46. For a core column $(b,y)$, the parity of its representative is $b+y$ modulo 2 since $m$ is odd. A translated column $(b,y-t)$ uses the given prefix exactly when $b=0$ and $0 ≤ y-t < 12$. All other bounded translated columns use the appropriate alternating tail digit. The verifier evaluates the actual rule of the square by this pair arithmetic and checks equality of both hole sets. These are finite equalities of pairs of integers independent of $m$. Thus the four completions are full transversals for every odd $m ≥ 100$.

Outside the core the four column shifts are distinct. In the core, intersecting the four lists of (row,column) pairs gives the empty set, also checked in the verifier. Hence every square entry is avoided by at least one of the four transversals.

Run `python3 general/templates/odd_family.py` from the project root. Besides the symbolic finite checks it independently evaluates the square numerically at several orders, including orders above 10,000.
