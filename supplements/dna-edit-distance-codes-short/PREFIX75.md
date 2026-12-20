# Eight equal starting symbols in a length-seven edit code

With four symbols and minimum Levenshtein distance five, the **largest length-seven code with eight words starting with the same symbol has 18 words**. The same holds for eight equal final symbols by reversing every word. Consequently, in any code of size 19 or larger, each symbol occurs at most seven times in the first position and at most seven times in the last position.

No symmetry of the code is assumed. The argument restricts one subset of possible codes. The unrestricted maximum at length seven and distance five remains open in this calculation.

## Reproduction

Build [prefix75.cpp](prefix75.cpp) with a C++20 compiler and OpenMP. The native build can use BMI2 for a faster enumeration. All distances are recomputed by the program. It reads no search data. The [Python check](verify_prefix75.py) needs Python 3.11 or later and [verify75.py](verify75.py) from this directory. It recomputes all witness distances and takes the union of their labeled images.

~~~sh
g++ -std=c++20 -O3 -march=native -fopenmp prefix75.cpp -o prefix75
python3 -I -S -B verify_prefix75.py --threads 4
python3 -I -S -B verify_prefix75.py --threads 4 --direct
~~~

The second run repeats the enumeration using uncompressed masks on the full set of 4,096 tails. To see the normalized witnesses themselves, run `./prefix75 4`. The digits 0 through 3 stand for A, C, G and T.

## Why the enumeration covers every possible code

1. **Cancel the common first symbol.** The distance of two words with the same first symbol equals the distance of their tails. This follows from the edit recurrence and the triangle inequality, since deleting just one of the two first symbols cannot improve on matching them. Thus the eight tails form a code of length six with minimum distance five.

2. **List all eight-word tail codes.** Relabeling the four symbols and reversing all tails generate 48 distance-preserving maps. Take the lexicographically smallest sorted list of each orbit. Its first tail is minimal among all its own images. Each subsequent tail has no image below the first. Of the images of the first pair in which one member equals the first tail, the other member must be at least the second tail. Otherwise a smaller sorted list would result. These necessary conditions leave 107 choices of the first tail and 65,361 starting pairs. In each branch the remaining tails must be in increasing order and adjacent to all selected tails in the distance-at-least-five graph. Intersecting neighbor masks therefore visits every canonical list. Of the 26,860 completed lists before the final test, 23,429 are canonical. For each of these the intersection of all eight neighbor masks is empty, so a group of nine is impossible.

3. **Restore the first symbol.** A relabeling of the tails extends to the whole code by applying it everywhere. The original common initial symbol may map to any of four symbols. Reversing just the tails is only a way to index groups, so both tail orders must be tried for each first symbol. This gives 187,432 cases. For each case intersect the eight neighborhoods in the length-seven distance graph. The resulting pools contain 32,824,903 candidates in total, counted separately for each case.

4. **Test all completions.** An 18-word solution requires a clique of ten candidates. At a node requiring $k$ more words, greedily form up to $k-1$ independent color classes. A clique takes at most one vertex from each class. It must therefore have an uncolored vertex. Branch on the first such vertex in the clique, remove it from later branches and intersect its neighbors with the remaining pool. Colored vertices remain eligible in the recursive search. This covers every clique of the required size.

5. **Exclude larger sets.** For each completed list the program checks its 153 pairwise distances and intersects the neighborhoods of all 18 words in the full length-seven graph. In every case the intersection is empty. Any larger code in the stated class would contain an 18-word subset with the same eight-word group with at least one further word in the intersection, contradicting this check.

## Counting the extremal codes

The Python check acts on **whole** words with the 24 common permutations and optional reversal. It uses sorted lists as keys and removes duplicate images. The first and last conditions can overlap, so the union is taken explicitly.

Both mask representations emitted the same 20 normalized witnesses. The independent Python recurrence checked 3,060 word pairs. The witnesses represent **20 different classes**, each with 48 labeled images. Of the 960 distinct labeled codes, 480 have eight identical initial symbols and 480 have eight identical final symbols. None satisfy both conditions.

One extremal example is

~~~text
0000011 0012222 0210303 0323123 1031210 1100223
1111132 1123000 1222111 1233322 1301301 1332033
2113311 2220232 2311020 3003333 3202200 3330112
~~~

Eight of its words start with 1.

The contributors used OpenAI Codex to develop, test and document these finite searches.
