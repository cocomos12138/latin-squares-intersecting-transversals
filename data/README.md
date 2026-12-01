# Ghafari–Wanless reference squares and transversals

All rows, columns and symbols use zero-based indexing. Each square file has one space-separated row per line. Each witness line gives a permutation of the columns. The integer at position `r` is the column chosen in row `r`, and the square supplies the symbol. Both squares use the modular arithmetic conventions in the paper. [Ghafari and Wanless, arXiv:2607.17547v1](https://arxiv.org/html/2607.17547v1)

| Files | Source and validation |
|---|---|
| `X28.txt`, `X28.witnesses.txt` | Equation (11) in §4, with (n=28, k=7). The three permutations follow Lemma 9, in the published order. Every printed triple matches its square entry. The three transversals meet in pairs in 6, 2 and 2 cells respectively, in the order (1,2), (1,3), (2,3). Their three-way intersection is empty. |
| `G30.txt`, `G30.disjoint.txt` | Equation (3) in §3, with (n=30, k=7). The two permutations use the printed row and column indices of the displayed order-30 pair following Lemma 7. Every row and every column of the square is a permutation. Each of the two transversals uses all 30 symbols and their intersection is empty. |

Every row and column of `X28.txt` is also a permutation. For the signed offsets of Lemma 5, the sums of row minima and maxima in this file are −11 and 15. In rows 2, 6 and 9 the unique maxima occur in columns 3, 7 and 13. These are the numerical inputs to the universal pairwise-intersection argument of Lemma 9. The three recorded transversals certify the separate assertion that no cell is pinned.

## Discrepancies in the printed order-30 triples

Eleven symbol coordinates in the printed display disagree with Equation (3). All printed row and column coordinates can be used directly. The files recover symbols from the square. Each table entry gives `(row, column, printed symbol, symbol from Eq. 3)`.

| Witness | Discrepancies |
|---|---|
| First | (15,25,11,10), (16,19,4,5), (20,27,14,17), (22,20,10,12), (23,6,5,29), (24,24,19,18) |
| Second | (8,23,0,1), (15,27,13,12), (17,4,22,19), (23,25,20,18), (24,19,16,13) |

## Literature check

On 1 December 2026, searches using the article title, arXiv ID, “pinned entry”, “Ghafari Wanless”, “Wormald”, “order 30” and “pairwise intersecting transversals” found no subsequent published construction with both required properties at order 30. Conjecture 3 and Theorem 6 explicitly leave this order out of the verified range. An earlier construction forces shared entries, and so addresses a different condition. [Conjecture 3 and Theorem 6](https://arxiv.org/html/2607.17547v1) · [Earlier construction](https://arxiv.org/abs/2412.12466)
