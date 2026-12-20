# Separation of six families of 120-word codes

At length six and minimum Levenshtein distance three over four symbols, [the family enumeration](verify120.py) gives 56,316 labeled codes of size 120 in 1,199 equivalence classes.

**A code of size 121 would have to omit at least nine words of every one of these codes.** In five families the lower limit is thirteen. Every valid exchange of at most eight words of any counted code stays in the corresponding family. This leaves the global question of 121 open.

## Verification

Run the following commands in this directory using the Python standard library.

```sh
python3 -I -S -B verify120.py --direct
python3 -I -S -B verify_radius120.py
```

The [second verifier](verify_radius120.py) also accepts individual labels as arguments. The search counts refer to the displayed orientation of each core. A common permutation of the four symbols or simultaneous reversal transports the argument to all images.

| Core | Radius | Connected search nodes | Zero gain | Positive gain | Combination nodes |
| --- | ---: | ---: | ---: | ---: | ---: |
| a120 | 12 | 1,490,496 | 0 | 0 | 0 |
| b96 | 8 | 11,449,332 | 163,667 | 277,644 | 278,984 |
| c120 | 12 | 2,006,698 | 0 | 0 | 0 |
| d116 | 12 | 5,490,628 | 0 | 0 | 0 |
| e120 | 12 | 6,058,719 | 0 | 0 | 0 |
| f120 | 12 | 1,726,357 | 0 | 0 | 0 |

## Proof

Fix a core K and let F be all words outside K compatible with every word of K. If α gives the maximum size of a compatible subset, the check establishes |K| + α(F) = 120. Every completion to size 120 that contains K belongs to the counted family.

Consider a code with at least 120 words that omits between one and r members of K. It must contain a nonempty compatible set X of words outside K that conflict with K. Otherwise even the best completion inside F falls short. Write B for their neighbors in K and L for their neighbors in F. The remaining members of K outside B are mutually compatible and compatible with F and X. The exact feasibility condition is

```
|B| ≤ r      and      |X| − |B| ≥ α(F) − α(F ∖ L).
```

Choose X of minimum nonzero size meeting this condition. If X has more than one word, every member of B must have at least two neighbors in X. Otherwise remove its one neighbor and restore that member of B. The inequality still holds for a smaller nonempty X.

Use the bipartite incidence graph of X and B. In a disconnected minimal example every component has strictly positive gain, defined as its number of new words minus its number of core neighbors. A component with nonpositive gain could be discarded. For a single component the search also checks zero gain and the singleton case.

The procedure for connected components follows the [length-seven argument](README.md#separation-for-the-first-second-and-fourth-families). It computes each core's actual stabilizer, uses it to select a least starting index and extends at a singly covered core word whenever one exists. If all reached core words have at least two neighbors, it tries new words touching any of them. Earlier branches are excluded only for the remainder of that recursive choice. These rules cover every relevant connected component.

For combinations, choose a component with the most core neighbors first. Every further component uses at most half the total budget. The program restores all its possible orientations and requires disjoint core neighbors. It also checks conflicts **between new words in different components**. For b96, omitting this test gives a spurious combination. The array `best` bounds all further gain by allowing arbitrary sums of component gains within the residual budget. The loss of available free words cannot decrease as more components are chosen.

No tested component or compatible combination satisfies the inequality. A code of size 121 cannot contain the whole core, so it must omit at least r + 1 core words, and hence at least that many words of every corresponding completion.
