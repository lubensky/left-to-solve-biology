# Symmetric quaternary edit codes of length seven and distance five

Consider words of length seven over `0123`, with unit cost for each insertion, deletion and substitution. A symmetry acts on the entire code by a single alphabet permutation, optionally combined with reversing every word. We require that the resulting **set** be unchanged. The identity alone does not count.

**The maximum size with such a nonidentity symmetry is 20.** Exactly two equivalence classes attain it, giving 24 distinct labeled codes. Neither class admits even one additional word at distance at least five from all its members. Consequently a code of size 21 would have trivial stabilizer and could contain no symmetric 20-word subset. Existence of an unrestricted size-21 code remains open in this computation.

## Reproduce the result

The [C++ program](symmetry75.cpp) constructs every distance it needs from scratch. The [Python driver](verify75.py) checks the finite group reduction, the examples and their unrestricted maximality, and runs all six catalogs. It checks the graph and root counts and compares the reported canonical representatives with the examples. No saved search files or network connection are needed. With a C++20 compiler supporting OpenMP and Python 3.11 or newer, run

```sh
g++ -std=c++20 -O3 -march=native -fopenmp symmetry75.cpp -o symmetry75
python3 -I -S -B verify75.py --threads 4
```

All six searches must finish. The most expensive one uses the transformation `1032`. For a quick check of just the examples and the group reduction, run `python3 -I -S -B verify75.py --examples`. This quick check cannot certify the upper bound. Individual runs are also possible with `./symmetry75 1032 catalog 4` or `./symmetry75 1032 21 4`. The latter tests only whether a code of size at least 21 with that symmetry exists.

## The two classes

Each code below is the lexicographically least sorted list among its 48 images. To use the usual alphabet, substitute A, C, G and T for 0, 1, 2 and 3 respectively.

### First class

```
0001100 0020031 0110222 0233133 0303012
1032323 1113003 1122111 1200020 1311132
2011311 2121230 2202213 2223322 2332000
3022202 3133310 3210101 3300333 3331221
```

Its 190 unordered pairs have distances five, six and seven with counts 144, 40 and 6. The stabilizer is {0123, 1230R, 2301, 3012R}.

### Second class

```
0001112 0013233 0133120 0222202 0330032
1022031 1102322 1110003 1221123 1333313
2000020 2112210 2223330 2231011 2311302
3003301 3111131 3200213 3320100 3332221
```

The corresponding counts are 144, 26 and 20. The stabilizer is {0123, 1032, 2301, 3210}.

A string such as `1230R` sends the four symbols to 1, 2, 3 and 0 in that order and reverses the word. Different distance counts separate the two classes. Each stabilizer has order four, so each orbit has 48 / 4 = 12 elements.

## Exhaustiveness

1. **Six transformations suffice.** The 48 maps form the direct product of the symmetric group on four letters and a group of order two. A nontrivial stabilizer contains an element of prime order. Order two gives reversal, a single transposition or a double transposition, with either transposition type possibly accompanied by reversal. Order three gives a 3-cycle. Relabeling puts the element in one of the six forms below. The driver also verifies this reduction directly for every nonidentity map by checking powers and conjugations.
2. **Admissible orbits.** For a chosen transformation, a fixed code is a union of whole word orbits. Discard each orbit containing a pair at distance below five. Make every remaining orbit a vertex weighted by its cardinality. Join two vertices exactly when all cross pairs have distance at least five. A clique is precisely a compatible selection of orbits and its weight is the size of the code. All distances use the usual prefix recurrence for Levenshtein distance.
3. **Starting cases.** Alphabet permutations commuting with the chosen permutation, together with optional reversal, act on the graph. Partition vertices into classes under this action and label each class by its smallest vertex index. A clique has a class minimizing the pair (vertex degree, class label). Move a vertex of that class to its least-index representative, preserving every class and degree. That representative is a root. Its candidate set keeps all neighbors of equal or greater key, including neighbors from its own class.
4. **Branching.** Order the candidates by nonincreasing weight and preserve the order under restriction. The weight of any clique in a prefix is at most the sum of the maximum weights of the colors in any proper coloring of that prefix. Build independent color classes greedily until adding one more vertex would bring this bound up to the remaining target. Every successful extension then has a last vertex outside the certified prefix. Try each such vertex, intersecting its earlier candidates with its neighbors. The other size test uses the number of available vertices times their largest weight.
5. **Threshold.** In catalog mode, stop each branch as soon as the weight reaches or exceeds 20. The program fails if the weight exceeds 20. At weight 20, it checks all 16,384 words for any compatible extension, ignoring symmetry, and fails if one exists. Thus stopping at the first threshold crossing also excludes larger codes, including extensions by additional whole orbits. Canonicalization under the full 48 maps removes duplicates.

| Transformation | Admissible orbits | Roots | Classes at 20 |
| --- | ---: | ---: | ---: |
| 0123R | 2,248 | 100 | 0 |
| 0132 | 1,362 | 366 | 0 |
| 0132R | 3,188 | 822 | 0 |
| 1032 | 7,840 | 1,016 | 2 |
| 1032R | 4,276 | 555 | 0 |
| 0231 | 3,008 | 1,532 | 0 |

For example, if a size-21 code existed, its intersection with its image under any nonidentity involution would have size at most 19. The intersection is itself invariant under that involution, and a 20-word intersection could be extended by the remaining word of the original code. For a double transposition with or without reversal the intersection would have even size, hence at most 18, since no middle symbol can be fixed.

These are computer-assisted finite searches. The Lean files in this supplement concern distance three. The distance-five computation is separate.
