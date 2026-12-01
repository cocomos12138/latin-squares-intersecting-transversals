# A second construction when the order is divisible by four

For every even integer $m\ge100$, put $n=2m$. This certificate is the even-$m$ counterpart of the [odd-$m$ family](../templates/ODD.md). The argument uses a separate square with only thirteen modified rows. The [integer verifier](check_even.py) checks the four [witness templates](even.json) in pole and offset coordinates for all these orders.

## The square

Begin with cyclic addition. Insert four-row X bands at (row origin, column shift) equal to (6,−1) and (0,−2), and a three-row Y band at (−4,−2). All coordinates are interpreted modulo $2m$. If a band starts at $o$ and has shift $t$, use $L(o+i,c)=o+c+B_i(c-t)$ modulo $n$. Each row of $B$ starts with the prefix given in the verifier. The two digits of its tail then alternate. The X band is the pattern of equation (11) of Ghafari and Wanless. For Y the prefixes are 20, 02, 11 and the respective tails are 11, 02, 20. Every column of a band permutes its row offsets. A collision within a row of $c+B_i(c)$ requires forward separation at most three in one of the two orientations. The checker rules out these collisions around a cycle of length 32. Every relevant consecutive window on a longer even cycle occurs already at length 32, including both prefix boundaries. Thus these changes preserve the Latin property. [Ghafari and Wanless, Section 4](https://arxiv.org/html/2607.17547v1#S4)

In addition, swap the symbols in rows 5 and $m-9$ at all even columns. The two rows differ by the even distance $d=m-14$. Thus on the altered columns each row's symbols still run through exactly its original parity class. The two rows are outside the three bands, so this yields a Latin square.

## Universal intersection

Across the three small bands the row minima of the displacements sum to −11, the maxima to 15 and three rows have a unique maximum. The extra two rows contribute minima −$d$ and maxima $d$. Every transversal has displacement total congruent to $m$ modulo $2m$, as rows, columns and symbols all run through every residue. The combined bounds are $-m+3$ and $m+1$, so every transversal has total $m$. Two disjoint transversals would collect at most twice the maximum in each row together and lose a further unit on each of the three singleton-maximum rows. Their total would be at most $2m-1$, impossible.

## No common entry

Write a label as $(b,x)=bm+x\pmod{2m}$ for poles $b=0,1$. The core consists of the 42 rows with $-10\le x\le10$. At every row outside this core a witness with shift $h$ selects $c=r+h+[r\ge m]\pmod{2m}$, where the comparison uses the representative in $[0,2m)$. The ordinary cyclic near-transversal with this formula on rows 0 through $2m-2$ misses exactly column $m+h$ and symbol $h-1$. Indeed its two pieces supply columns from $h$ through $m+h-1$, then from $m+h+1$ through $2m+h-1$. The two symbol sequences are $h+2r$ for the lower half and $h+1+2(r-m)$ for the upper half minus its last row. They use the two opposite parity classes with only $h-1$ omitted.

The core column and symbol defects are exactly those missing labels together with the near-transversal columns and symbols in the core, skipping original row $2m-1$. For each certificate read the rows first at pole zero, then at pole one, in increasing offset order. The selected column uses the same pole as its row except at row 5, where its pole is one. Its offset is given by the certificate. The verifier compares these columns and symbols exactly to the two defect sets. Pole arithmetic is valid independently of the size since all offsets involved in the defect sets have absolute value below 25, and every prefix lookup has absolute offset below 40. Distinct pole/offset pairs with offsets in these ranges are genuinely distinct modulo $2m$ when $m\ge100$. The four completed transversals have empty common intersection on the core. At each ordinary row two different shifts pick different columns. Hence no entry of the square is pinned.

Run `python3 check_even.py` from this directory. The displacement argument and the fixed complement of two diagonals explain why this check covers every even $m\ge100$.
