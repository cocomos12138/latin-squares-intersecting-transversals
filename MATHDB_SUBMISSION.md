### The case of order 30

There exists a Latin square of order 30 in which every two transversals intersect and no entry belongs to every transversal. This establishes the order-30 case of Ghafari and Wanless's Conjecture 3. Their Theorem 6 covers order 28 and the even orders from 32 through 10,000. The construction below adapts the four-row pattern of their equation (11) and uses the signed displacement argument of their Lemma 5. [Ghafari and Wanless, *Latin Squares whose transversals intersect in unusual ways*](https://arxiv.org/html/2607.17547v1)

**Construction.** Index rows, columns and symbols by $0,\ldots,29$. Start with the addition table modulo 30 and replace three bands of four rows as follows. This Python 3 code specifies the entire square and checks the Latin property.

```python
labels = list(range(30))
L = [[(r + c) % 30 for c in labels] for r in labels]
A = [
    "201111111111111111111111111111",
    "020202020202020202020202020202",
    "312330233023302330233023302330",
    "133023302330233023302330233023",
]
X = [
    "030013003002020202020202020202",
    "122231231313131313131313131313",
    "201300120120202020202020202020",
    "313122312231313131313131313131",
]
for first, shift, band in [(3, 22, A), (13, 5, X), (19, 7, X)]:
    for i, digits in enumerate(band):
        for c in labels:
            L[first + i][c] = (first + c + int(digits[(c - shift) % 30])) % 30
assert all(sorted(row) == labels for row in L)
assert all(sorted(column) == labels for column in zip(*L))
```

**Pairwise intersection.** Give cell $(r,c)$ the displacement $d(r,c)$ congruent to $L[r,c]-r-c$ modulo 30 in $[-15,14]$. Each transversal uses all 30 row, column and symbol indices, so its total displacement is congruent to $-435\equiv15\pmod{30}$. The sum of the row minima is $-14$ and the sum of the row maxima is $16$. Thus every transversal has total displacement exactly $15$. Two disjoint transversals would have combined displacement $30$. In each row they would select two distinct cells, and the sum of the two largest cell displacements per row, added over all rows, is only $29$. This proves that every two transversals intersect. The three numerical bounds can be checked directly on the square above.

```python
ordered = [sorted((s - r - c + 15) % 30 - 15 for c, s in enumerate(row))
           for r, row in enumerate(L)]
assert sum(row[0] for row in ordered) == -14
assert sum(row[-1] for row in ordered) == 16
assert sum(row[-2] + row[-1] for row in ordered) == 29
```

**No pinned entry.** The three lists below give the selected column in each row for three transversals. Each list and each corresponding symbol sequence is a permutation, and the three lists never agree simultaneously in any row. Consequently every entry is missed by at least one of these transversals.

```python
T = [
    [17,14,26,19,9,29,2,23,11,18,27,22,28,6,20,8,5,1,25,12,24,10,3,16,7,4,0,15,13,21],
    [26,17,20,22,19,29,2,23,4,0,5,6,7,13,12,1,25,3,16,15,11,10,9,21,27,18,14,28,8,24],
    [25,0,28,22,17,7,27,16,6,2,24,9,26,13,12,8,3,1,21,15,4,14,29,19,23,20,10,5,18,11],
]
for columns in T:
    assert sorted(columns) == labels
    assert sorted(L[r][c] for r, c in enumerate(columns)) == labels
assert all(len(set(columns_in_row)) > 1 for columns_in_row in zip(*T))
```

The existence statement for this square and these properties was also checked from source in Lean 4.19.0.
