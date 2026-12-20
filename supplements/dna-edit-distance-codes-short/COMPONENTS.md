# Separation of the 376-word family and four earlier families

The [eight classes of size 376](CODE376.md) have a useful local property. Fix the 354 words common to the 48 completions in one orientation. **A code of size at least 376 outside the exhibited family has to omit at least 13 of these 354 words.** The same statement holds after any uniform relabeling or reversal. In particular every code of size 377 must omit at least 13 words from each of the 384 displayed size-376 codes. The unrestricted maximum remains open.

The fixed set of size 354 in the [fifth family of size 374](README.md#a-fifth-family-and-two-further-witnesses) is different. For that family, an outside code of size at least 374 must omit at least **13** fixed words. The previous check gave ten.

## Reproduction

Run these commands from the supplement directory. The native traversal is optional. It uses standard C++20 with optional OpenMP and AVX2. A build without OpenMP runs in one thread. All other steps use Python's standard library. The main input comes from the word lists in the Lean files.

~~~sh
g++ -std=c++20 -O3 -march=native -fopenmp components.cpp -o components
python3 -I -S -B verify_components.py new --native ./components --threads 4
python3 -I -S -B verify_components.py fifth --native ./components --threads 4
~~~

For an implementation in Python alone, omit `--native ./components --threads 4`. For a shorter test, use `--radius 9` on either family. To compare the implementations at radius six, run the following command. It checks all four counters and the multiset of triples consisting of the affected core words, the unavailable free words and the number of chosen new words.

~~~sh
python3 -I -S -B verify_components.py new --native ./components --threads 2 --compare
~~~

The other case names are `first`, `second` and `fourth`. The [third family](CHANGES.md) uses a separate argument because its fixed part varies among the completions.

| Case | Code size | Fixed words | Radius | Connected nodes | Zero gain | Positive gain | Combination nodes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| first | 374 | 363 | 11 | 8,563,239 | 5 | 0 | 0 |
| second | 374 | 324 | 9 | 11,714,053 | 9,670 | 10,271 | 10,689 |
| fourth | 374 | 370 | 14 | 78,265,943 | 0 | 0 | 0 |
| fifth | 374 | 354 | 9 | 712,327 | 62 | 130 | 146 |
| fifth | 374 | 354 | 12 | 48,949,975 | 359 | 533 | 595 |
| new | 376 | 354 | 9 | 7,857,881 | 1,739 | 2,336 | 10,225 |
| new | 376 | 354 | 10 | 39,348,888 | 5,083 | 5,309 | 23,049 |
| new | 376 | 354 | 11 | 197,401,227 | 14,105 | 12,967 | 49,017 |
| new | 376 | 354 | 12 | 991,362,522 | 36,896 | 28,250 | 106,778 |

The two gain columns count components before subtracting the loss among free words. None survives that subtraction, even after considering combinations.

## Why these checks suffice

A word outside the core is free if it can be added to the entire core. Each other outside word has a nonempty set of blockers in the core. Call these outside words paid. Write a for the largest number of mutually compatible free words. In each row the target size is the core size plus a. All completions keeping the entire core are known.

If a different code of at least the target size omits at most the specified radius of core words, take one with a minimum positive number of paid words. There must be a paid word since the free part alone cannot compensate for a missing core word. Restore any unblocked core words. Group the paid words into connected components by linking two when they share a blocker. Different components have disjoint blockers. Each component with h words and b blockers contributes a raw gain h − b. The combined gain must offset the decrease in the maximum number of compatible free words.

With several components, every gain must be positive. Removing a component with nonpositive gain and restoring its blockers would leave a smaller nonempty counterexample. A lone component needs at least zero gain. If a blocker occurs just once and there is more than one paid word, remove its unique paid neighbor and restore that blocker. This gives another contradiction to minimality. The singleton case is checked separately.

The [enumerator](components.cpp) takes the first word of a connected set as a root, allowing only the least possible root under the six symmetries preserving the core. If any blocker has occurred just once, the next word must cover one such specified blocker. Otherwise it need only touch the connected component already chosen. Previously tried next words are forbidden for later siblings and restored on return. For any qualifying set, the first available next word belonging to it preserves a path to that set. A symmetry can change the relative orientations of components. The final combination step explicitly allows all six orientations for each component after the first.

The native version checks the incidences independently by constructing all distance-at-most-two neighbors. It uses [the byte rows from the exchange enumerator](circuits.cpp) to enforce the remaining blocker budget. The maximum supported radius is 15. Each active byte represents 128 plus the remaining budget minus the number of additional blockers. Its value lies between 113 and 143, so testing the high bit is exact. The scalar build uses the same inequality directly. Python checks the resulting components again against signatures, computes the loss of free words and combines components with the [existing disjoint-blocker argument](README.md#separation-for-the-first-second-and-fourth-families).

OpenAI Codex (GPT-6) developed and ran this check under the contributor's direction.
