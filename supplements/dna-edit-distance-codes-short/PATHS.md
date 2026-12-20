# How far can one-word changes go?

Start with any of the [384 displayed codes of size 376](CODE376.md). At each step add a word, delete a word or replace a word. Keep minimum Levenshtein distance at least three. **To reach size 377 by such steps, one must visit size 373 or smaller.** This is a local obstruction. The existence of a code of size 377 remains open.

The first calculation uses exact enumeration in Python. A second calculation in C++ covers paths that may also visit size 374. A separate [Lean proof](Code375b.lean) certifies one of the maximal codes of size 375. A *maximal* code has no one-word extension. A *maximum* code has the largest possible size.

## Reproduce the checks

Run these commands from this directory. The Python scripts need only the standard library. The final traversal also uses a C++20 compiler. The Lean file uses Lean 4.37.0 with no mathlib dependency.

```sh
python3 -I -S -B verify376.py
python3 -I -S -B verify_subsets.py
python3 -I -S -B verify_paths.py
lean Code375b.lean
g++ -std=c++20 -O3 -march=native paths.cpp -o paths
python3 -I -S -B verify_maximal.py ./paths
```

[verify_subsets.py](verify_subsets.py) and [verify_paths.py](verify_paths.py) independently check the two-deletion counts below, using signatures and explicit edit balls respectively. The second program also verifies the [plain-text witness](words375b.txt) against the Lean data. Each program reads the eight size-376 representatives from their Lean files and checks every pair by dynamic programming.

## Two 375-word examples

[Code375.lean](Code375.lean) can be extended in precisely one way, by adding TAAAAGA. To obtain [Code375b.lean](Code375b.lean), start from [Code376.lean](Code376.lean), delete AAAACTA and AATAAGC, and add AATACTC. This time no word can be added. In fact, every length-seven word is within **two substitutions** of a word in the new code.

Lean verifies all 70,125 pairs and the covering property. It encodes the four letters in base four, with a leading 1 to distinguish lengths. The 16,384 words of length seven occupy indices 16,384 through 32,767. The proof enumerates two successive substitutions, allowing the original letter each time. It checks the resulting bit set and proves that a set bit supplies the required edit sequence. The independent Levenshtein distance histogram for the new code is as follows.

| Distance | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|
| Unordered pairs | 7,894 | 18,734 | 25,919 | 15,073 | 2,505 |

## All paths that stay at or above 375

Two codes are equivalent under a uniform permutation of the four letters and optional reversal of all words, a group of order 48. In one orientation the fixed 354-word set lies in 48 of the displayed codes. There are eight distinct images of that fixed set. The verifier obtains the full list of 384 codes by transforming the eight representatives.

At size 376, single replacements alone produce 48 components of eight codes each. Allowing a temporary drop to 375 joins these into eight components. Each has 48 codes of size 376 and 22,992 of size 375. Within each component the 375-word codes are counted by the fewest replacements needed from **any** one-word deletion of the displayed codes.

| Replacements | Labeled codes across all eight components | Classes | Can add one word |
|---:|---:|---:|:---|
| 0 | 143,808 | 2,996 | Yes |
| 1 | 19,968 | 416 | No |
| 2 | 10,656 | 222 | No |
| 3 | 6,624 | 138 | No |
| 4 | 2,304 | 48 | No |
| 5 | 576 | 12 | No |
| **Total** | **183,936** | **3,832** | |

For an equal-length pair, distance at most two means at most two substitutions or a deletion and an insertion. For every code C the verifier finds all words that lie in zero or exactly one of the closed radius-two balls around its members. Overlap between a member and any other ball would invalidate C. A word in zero balls can be added. A new word in exactly one ball can replace precisely that ball's center.

Every size-376 code checked has no possible addition. Its one-word deletions seed a breadth-first search of the size-375 layer. When a word can be added, the resulting size-376 code is checked for membership in the original set. Replacing a word by such a free addition leads to a deletion of that same parent, already in the initial layer. All other permitted replacements use the unique conflicting center. The search visits every such neighbor until the queue is empty. A union-find structure joins each parent to its deletions and each visited code to these neighbors. A size-376 replacement is also a deletion followed by an addition, so this covers every allowed step.

The largest number of missing fixed words among the visited codes of size 375 is four. Distinct images of the fixed set differ by at least 330 words on each side. A visited code, even after one more deletion, thus belongs to only one orientation. A symmetry fixing it must preserve that orientation. Each of the five nonidentity symmetries preserving the fixed set moves at least two words out of every visited size-375 code. None can fix the code or any of its size-374 subsets. Hence every orbit counted here has size 48.

## One step further down

Consider all sets B obtained by deleting a word from any of the 183,936 codes of size 375 above. Let a count additions to B that give an extendible size-375 code, and b count additions that give a maximal one.

| a | b | Labeled sets B | Classes |
|---:|---:|---:|---:|
| 0 | 1 | 14,832,576 | 309,012 |
| 0 | 2 | 93,984 | 1,958 |
| 0 | 3 | 2,496 | 52 |
| 2 | 0 | 26,621,952 | 554,624 |
| 2 | 1 | 18,432 | 384 |
| 2 | 2 | 768 | 16 |
| 3 | 0 | 214,848 | 4,476 |
| 4 | 0 | 288 | 6 |
| **Total** | | **41,785,344** | **870,528** |

For B obtained from C by deleting x, the possible additions are x, each word already free at C and each outside word whose only conflict with C is x. All resulting codes belong to the same search component because they differ from C by at most one replacement. Every B therefore appears exactly a + b times in the deletion tally. Dividing by that multiplicity in each row gives the table. The incidence check gives 375 × 183,936 = 68,976,000.

The last five rows are exactly the **26,856,288 sets in 559,506 classes** obtained by deleting two words from a displayed size-376 code. The independent signature calculation enumerates all 70,500 pairs of deletions per representative. A candidate can be added to B precisely when every conflicting word was deleted. Two candidates can be added together exactly when they are compatible. The program checks that every compatible pair gives a known parent. It counts 1, 1, 1, 2 and 4 parents per B in the last five rows respectively. A B with k parents is counted k times across all labeled parent-deletion pairs. The verifier checks the stabilizers directly. Multiplying the representative counts by 48 and dividing by k gives the same labeled totals.

An addition with no compatible partner gives a maximal size-375 code one replacement from a direct deletion. Taking all 48 images eliminates duplicates and yields the 416 classes at distance one in the first table. Of these, 308 cover all words by two substitutions, 94 leave one word uncovered by substitutions and 14 leave two. For the latter classes the full edit balls still cover the whole space.

Every size-374 code in the second table admits an addition. They are disjoint from the [five earlier families](README.md#a-fifth-family-and-two-further-witnesses), whose 31,087,512 codes all lack an addition. Together these constructions give **72,872,856 distinct labeled codes of size 374 in 1,518,189 classes**. We make no completeness claim for arbitrary codes of size 374 or 375.

## All paths that stay at or above 374

[paths.cpp](paths.cpp) uses an alternative search that retains only maximal codes. The [driver](verify_maximal.py) takes the seed and fixed set from the Lean data. The following table gives the exact numbers for the component of a single seed. Each row represents a separate search with a fixed minimum allowed size.

| Minimum allowed | Maximal 376 | Maximal 375 | Maximal 374 | Attempted moves |
|---:|---:|---:|---:|---:|
| 376 | 8 | | | 24 |
| 375 | 48 | 5,016 | | 33,192 |
| 374 | 48 | 5,016 | 347,892 | 3,310,224 |

In the last row the 48 maximal codes of size 376 and the 5,016 maximal codes of size 375 are precisely those in the previous row, by inclusion and equal counts. No code of size 377 is reached. This gives the stated obstruction even if one allows arbitrary intermediate visits to size 374.

### Why checking one completion per move suffices

Let f be the minimum allowed size. For each maximal code M reached and each outside word z let D be the words of M at distance at most two from z. Since M is maximal, D is nonempty. If deleting D and adding z leaves at least f words, construct one new maximal code by greedily adding compatible words to that set. To reach it, delete all but one word of D, replace the last by z, then make the additions. This path obeys the size constraint. Each further addition must have had all its conflicts with M in D. No member of D can return because z is present. Thus the same bounded conflict lists suffice for the greedy completion.

Conversely every reachable code lies inside a visited maximal code. Use induction along a permitted path. If C lies inside M and the next step stays in M, keep this witness M. Otherwise the step introduces one new word z outside M. All other words of the next code are in M and compatible with z. Hence deleting D and adding z leaves a superset of the next code and the move passes the size test. Any greedy maximal completion still contains that next code. This proves the induction. Every reachable maximal code must therefore be visited.

The program stores each code as its exact symmetric difference from the seed. Hashes only locate candidates for equality checks. It computes the closed radius-two balls explicitly. A counter gives the number of conflicting members for every outside word. When the count is one, the exclusive OR of the indices identifies the unique member. When it is larger, the program intersects the word's ball with M. The optional AVX2 code selects positions with a small enough count. To repeat the calculation with the scalar selection loop, reversed greedy order and the eighth representative on an x86 machine, run

```sh
g++ -std=c++20 -O3 -mno-avx2 -DBACKWARD paths.cpp -o paths_reverse
python3 -I -S -B verify_maximal.py ./paths_reverse --last
```

The maximal codes at size 374 omit at most nine of the 354 fixed words. Their images from distinct orientations are disjoint by the same separation argument as before. The program checks all six symmetries preserving the fixed set. The sum of stabilizer sizes equals the code count in every row, so each stabilizer is trivial.

There are **2,783,136 new maximal codes of size 374 in 57,982 classes**. They are disjoint from the 41,785,344 extendible codes in the previous table. They also cannot belong to any of the five earlier families. Those families are closed under single replacements, and none of their members admits an addition. A path staying at size 374 or higher could never lead from one of them to the seed. Each step on our paths is reversible.

Each extendible size-374 code reachable this way is a subset of a reachable size-375 code. The last two rows have identical maximal supersets of size at least 375, so the earlier subset count covers all of these. In total the eight components contain **44,568,480 size-374 codes**. Including the five earlier families gives **75,655,992 size-374 codes in 1,576,171 classes**.
