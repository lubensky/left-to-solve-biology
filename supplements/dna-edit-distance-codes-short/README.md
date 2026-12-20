# Explicit quaternary edit codes of sizes 373 through 376

**E₄(7,3) ≥ 376.** [Submission 1223](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1223) increases the lower bound from 374 to 376. The [376-word witness](Code376.lean) extends the [375-word witness](Code375.lean) by one word, TAAAAGA. All 70,500 unordered pairs in the larger code have distance at least three. [Eight Lean witnesses and the counting argument](CODE376.md) give **384 labeled codes of size 376 in eight equivalence classes**. Their 143,808 distinct 375-word subsets have either one or two one-word extensions. The [component calculation](COMPONENTS.md) shows that a size-377 code must omit at least 13 words from each fixed 354-word core of this family. Optimality for unrestricted codes remains open.

[One-word changes](PATHS.md) from these codes reach **183,936 codes of size 375 in 3,832 classes** while keeping at least 375 words throughout. To reach 377 this way one must first reach **372 or fewer words**. [Code375b.lean](Code375b.lean) certifies a maximal size-375 code. Allowing visits to size 373 gives **7,284,253,120 reachable codes of size 373 in 151,755,315 classes**. Of these, 149,630,656 are maximal. The union with the 21 earlier families has 7,285,988,840 codes of size 373 in 151,791,773 classes. At size 374 the components contain 41,785,344 codes admitting an addition and 2,785,440 maximal codes.

**E₄(7,3) ≥ 374.** Ten Lean proofs and an independent Python check accompany [submission 1193](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1193). The ten constructions have minimum distance three and belong to different equivalence classes. The [combined count](verify_fifth.py) establishes **31,087,512 maximal codes of size 374 in 647,661 equivalence classes**. Including the eight components above yields **75,658,296 labeled codes of size 374 in 1,576,219 classes**.

This supplement to [submission 1147](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1147) gives **21 machine-checked witnesses** for E₄(7,3) ≥ 373. An independent enumerator verifies **1,735,720 labeled codes in 36,458 equivalence classes** of size 373.

For distance three and length seven the question asks how many words over four symbols can be selected so that every two distinct words are at least three edits apart. Each single-character insertion, deletion and substitution costs one. See the [Left to Solve problem](https://lefttosolve.com/biology/p/dna-edit-distance-codes-short) and [Yeung's approach to prescribed symmetries](https://arxiv.org/abs/2609.39081).

## Additional finite results

**Length seven and minimum distance five.** A code with any nonidentity symmetry from common alphabet relabeling and reversal has at most 20 words. The [classification and proof](SYMMETRY75.md) give the two classes attaining 20, with 24 labeled codes in all. Neither accepts a further word, even if the added word breaks the symmetry. A size-21 code would therefore have to be asymmetric. The unrestricted size-21 question remains open here.

**Eight equal initial or final symbols.** The [prefix classification](PREFIX75.md) proves a maximum of 18 for length seven and distance five under this condition. It gives all 20 classes at size 18, with 960 labeled codes in all. In particular any code of size 19 or more has at most seven occurrences of each symbol at either end.

**Endpoint restrictions for larger codes.** If the code has at least 23 words, at most six share a given initial or final symbol. At size 24 each symbol must occur exactly six times at each end, and at most two words can have the same pair of endpoints. The [proof and reproduction instructions](ENDPOINTS.md) cover the seven-word groups and the case of three words in one cell. The existence of a size-24 code remains open.

**Length six and minimum distance three.** The [new separation proof](RADIUS120.md) implies that a 121-word code would omit at least nine words of every 120-word code counted here. The [self-contained family verifier](verify120.py) counts 56,316 labeled codes of size 120 in 1,199 classes. This gives structure at the known lower bound of 120, also attained by [Yeung's example](https://abrahamyeung.com/edit-codes/codes/edit4_n6_d3_size120.txt). A code containing any specified core or one of its images has at most 120 words. Other cores could yield larger codes.

Run `python3 -I -S -B verify120.py --direct` to enumerate the completions and independently check the available words by dynamic programming. With 96 fixed words the 52 remaining candidates have 4,672 maximum independent sets of size 24. With 116 fixed words the eight candidates have 16 maximum independent sets of size four. The other four starting lists are already maximal. Distinct images of the six cores have pairwise union of size at least 184. This separates their completions. Within each core the verifier enumerates equivalence classes and checks their number a second way using stabilizer fixed-point counts.

## Reproduce the distance-three checks for length seven

From this directory, run the following with standard Python 3.11 or newer and Lean 4.37.0. All checks are offline. Each Lean file is self-contained and imports only Init.

```sh
python3 -I -S -B verify374.py
python3 -I -S -B verify_fifth.py --all --radius
python3 -I -S -B verify_families.py
python3 -I -S -B verify_separation.py
python3 -I -S -B verify.py
for file in Code37*.lean
do
    lean "$file" || exit 1
done
```

For the larger third family and the seventh witness, run the following in the same directory. The optional [C++20 helper](reduce.cpp) speeds up the 31 vertex exclusion tests. It uses only the standard library. The Python script checks the graph, the count and the class calculation. Without a C++ compiler, use `python3 -I -S -B verify_extension.py`. The pure Python version performs the same exclusions with a separate decision procedure and can take considerably longer.

```sh
c++ -O3 -std=c++20 reduce.cpp -o reduce
python3 -I -S -B verify_extension.py --solver ./reduce
```

The expected last line is `30074328 labeled codes of size 374 in 626550 classes`.

## The first two constructions with 374 words

[Code374.lean](Code374.lean) contains the explicit code of [the four-for-five exchange](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1193). [Code374b.lean](Code374b.lean) is a second example. Both are closed under reversal. The Python check reads the same data blocks, computes all 69,751 distances for each, and compares all images under uniform alphabet permutations and word reversal. The images give two disjoint sets of 24 codes each.

Applying the six symmetries described below to both lists gives six distinct codes. Their intersection consists of 363 words. Exactly 25 more words are compatible with this core. Their conflict graph has 42 edges, independence number eleven and six maximum independent sets. Thus the six displayed completions exhaust the largest codes containing this particular core. The last line of `verify374.py` is `48 labeled codes of size 374 in 2 classes`.

## Two more 374-word witnesses and a larger family

[Code374c.lean](Code374c.lean) and [Code374d.lean](Code374d.lean) supply two further witnesses. They came from separate local GPU runs followed by CPU searches. The GPU produced two 370-word codes. Each contained 367 words in complete symmetry orbits. The CPU released eight of those orbits, allowing unrestricted replacements by individual words. The resulting 374-word codes are in two new classes. The [first family verifier](verify_families.py) checks the first six examples. The [extended verifier](verify_extension.py) includes the seventh and enlarges the third family.

For the discovery runs, the GPU trial identifiers were 1215544459 and 1357487525, respectively. Neither the original search nor its random seeds are needed to check the results.

Write 0, 1, 2, 3 for A, C, G, T. Let H be generated by rotating 1, 2, 3 cyclically and by reversal. Exchange 1 and 3 in the fourth witness. After this relabeling, the third and fourth witnesses have 362 words in common. Intersect all six H-images of each of these two codes. The common intersection has 342 words. With these words fixed the conflict graph of possible additions splits into four components. One has 7 vertices, 12 edges and 9 maximum independent sets of size 2. Each of the other three has 21 vertices, 34 edges and 24 maximum independent sets of size 10. Thus there are 9 × 24³ = 124,416 completions of size 374.

Now release all H-images of 0011310, 1130113 and 0101201 as well. This leaves 324 mandatory words. The resulting family contains the preceding one. Its conflict graph has two components.

| Vertices | Edges | Maximum independent set size | Number attaining it |
| ---: | ---: | ---: | ---: |
| 31 | 66 | 14 | 129 |
| 75 | 126 | 36 | 22,016 |

The maximum with this core is 324 + 14 + 36 = 374. The two components give 129 × 22,016 = 2,840,064 completions. The verifier computes the independence polynomial of each component by branching on one vertex. Excluding that vertex gives the polynomial of the graph without it. Including it adds the polynomial after deleting it and all its neighbors, multiplied by the variable. The leading exponent and coefficient give the last two columns. A separate weighted calculation checks the fixed completions under each element of H.

Uniform alphabet permutations and optional reversal give 48 operations. They send each of the 324-word and 363-word cores to eight distinct images, so the six operations in H are exactly the stabilizer of each core. The union of any two distinct images among these sixteen has at least 627 words. This guarantees disjointness of the completion families and forces any equivalence between completions of one core to preserve that core. No nonidentity element of H fixes a maximum completion of the 324-word core. Its family contributes 2,840,064 / 6 = 473,344 equivalence classes and 8 × 2,840,064 = 22,720,512 labeled codes. The first two families together contribute 22,720,560 labeled codes of size 374 in 473,346 classes.

## A fifth witness and a third family

[Code374e.lean](Code374e.lean) certifies the fifth construction. Among all 48 images of each of the four witnesses above, the largest overlaps with this example are 19, 19, 17 and 18 words, respectively. A GPU run excluded 26 orbits chosen to make repetition of previously found codes less likely. Trial 3128917306 gave a symmetric 373-word code. An unrestricted search after releasing nine orbits retained 354 words and replaced the other 19 by 20. The trial identifier records the search history. The proof uses the explicit words alone.

Intersecting all six H-images of this witness gives a 345-word set. The verifier removes the orbits of the twelve representatives in `check_third`, a total of 69 words. The remaining 276 words are fixed. Exactly 289 other words have distance at least three from each of them. Their conflict graph has 1,944 edges.

The verifier first rules out an independent set with 99 members. It then counts independent sets with 98 members, the number needed for 374 words. In the decision procedure, one may select a vertex of degree at most one without reducing the maximum. If a vertex has exactly two adjacent neighbors, a maximum set can include the vertex instead of a neighbor. If its neighbors are nonadjacent, a maximum can use the central vertex or both its neighbors. A maximum using just one neighbor can switch to the center. Contract these three vertices into one adjacent to the union of the two outer neighborhoods, dropping one from the requirement. Taking the contracted vertex stands for using both ends. Omitting it stands for using the center. A clique partition gives an upper bound. The remaining branches consider both inclusion and exclusion of a vertex.

These reductions decide feasibility. The counting procedure branches on the original graph and uses the decision procedure only to prune branches with no solutions. Every isolated vertex in a remaining graph must occur in any solution of the required size, since a larger solution would contradict the first check. The result is **257,082** maximum completions.

To test reversal, remove words incompatible with their reverse and propagate conflicts to both members of each reversal pair. The enlarged conflict graph has no independent set of size 98. A code invariant under the three-cycle has size 0 or 1 modulo three because the only fixed word is 0000000. A size of 374 has residue 2. These two tests eliminate every nonidentity stabilizer in H.

The eight images of this core therefore add **2,056,656 labeled codes in 42,847 classes**. Across all three families the 24 core images have pairwise unions of at least 537 words. This proves that the totals are disjoint and any equivalence fixing a family representative must preserve its core. These three families together give 24,777,216 labeled codes in 516,193 classes.

## A sixth witness and a fourth family

[Code374f.lean](Code374f.lean) certifies a reversal-invariant example. The integrated AMD GPU found a 373-word code in trial 2256250959. The search used 2,218 valid H-orbits and 504 three-word orbits from otherwise invalid H-orbits, with 24 orbits excluded. The CPU retained 370 words in complete H-orbits and replaced the other three by four. The largest overlaps with any image of the five earlier examples are 18, 18, 27, 27 and 21 words, respectively.

The intersection of the six H-images of this witness recovers the 370-word core. Its nine possible additions have twelve conflict edges. There are exactly three largest compatible subsets, each with four words.

```text
1100011 1200032 2300021 3300033
1100011 2200022 2300013 3100032
1200013 2200022 3100021 3300033
```

Each row is invariant under reversal. The three-cycle on 1, 2 and 3 permutes these rows transitively. The eight core images thus contribute **24 labeled codes in one class**. A union of an image of this core and an image of an earlier core contains at least 634 words. With the 276-word core for the third family the 32 core images have pairwise unions of at least 537 words. This proves disjointness and gives **24,777,240 labeled codes of size 374 in 516,194 classes**. These counts apply to the stated families. The unrestricted maximum remains open.

## A seventh witness and a larger third family

[Code374g.lean](Code374g.lean) certifies an example in a seventh class. It omits six words of the third family's original 276-word core. Its overlap with the fifth example is at most 348 words under all 48 operations. The two examples differ in at least 26 words on each side.

Starting from that 276-word core, remove the H-orbits of `1121013`, `0001302`, `1020212`, `1101133`, `0123113` and `0132101`. The resulting 240-word core belongs to the fifth and seventh witnesses. There are 466 available words, with 4,557 conflicts between them. To reach 374 we need 134 additional words.

The verifier forces one word at a time and removes it and all its neighbors from the graph for that test. If the remaining graph cannot supply 133 independent vertices, the forced word cannot occur in any completion of size 374 or larger. All earlier exclusions were whole H-orbits, so H still preserves the graph. The entire orbit of the tested word can therefore be discarded. Checking 31 representatives leaves 291 vertices and 822 edges.

The optional C++ checker uses the following reduction. Suppose v and u are adjacent and the neighbors of v other than u form a clique. A maximum independent set avoiding both endpoints contains at most one neighbor of v, so it can exchange that neighbor for v. Thus some maximum set contains exactly one endpoint. Delete both endpoints and their common neighbors, join every remaining neighbor of v to every remaining neighbor of u, and reduce the target by one. Every independent set of this new graph avoids one of the two remaining neighborhoods and can restore the corresponding endpoint. Conversely, removing the chosen endpoint from the original solution gives an independent set in the new graph. The other steps take isolated vertices or leaves, drop a vertex whose closed neighborhood contains that of a neighbor, use clique covers as upper bounds, and branch on inclusion or exclusion.

The remaining graph has a partition into 114 pairs and 21 triples, each a clique. The verifier checks the partition and every clique edge. It then counts independent sets by choosing at most one word from each part. A branch with fewer nonempty parts than required words is impossible. When every remaining part is needed, a part with just one available word forces that choice. With no cross edges, multiplying the factors `1 + size × x` gives the remaining counts. Otherwise the checker skips a part or selects one of its words and deletes all conflicts before recurring.

The [extended count](verify_extension.py) rules out 135 additions and counts exactly **919,218** choices of 134. Reversal and the three-cycle are excluded as for the original third family. With eight images, the enlarged family gives **7,353,744 labeled codes in 153,203 classes**. This includes the earlier 276-word case. The new count replaces that contribution. The 32 core images now have pairwise unions of at least 465 words. The four families together give **30,074,328 codes in 626,550 classes**. The [larger constructions](CODE376.md) come from other families.

## An eighth witness and single exchanges

[Code374h.lean](Code374h.lean) omits three words of the 240-word core. The [new calculation](verify_swaps.py) increases the third family by 943,200 labeled codes and 19,650 classes. Starting anywhere in the four families counted in [the exchange proof](EXCHANGES.md), no sequence of valid single replacements can lead to a code that accepts a 375th word. The [extended proof](CHANGES.md) covers up to nine simultaneous replacements. Every code of size at least 375 omits at least ten words of every one of the 31,017,528 codes in this collection.

## A fifth family and two further witnesses

The integrated Radeon GPU found a 373-word code in trial 2853958369. In the 32,768-step search, profile 19 excluded just one of 2,218 orbits. A CPU search replaced seven words with eight to obtain [the ninth witness](Code374i.lean). A separate CPU replay reproduced the original trial and the exchange. Its distance distribution over the 69,751 unordered pairs is 7,907 at distance three, 18,155 at four, 26,134 at five, 15,177 at six and 2,378 at seven.

The six images of this witness under H have 372 words in common. Releasing the three H-orbits represented by `0001121`, `0012320` and `1000213` leaves a core of 354 words. Among all 16,384 words there are exactly 43 possible additions. Their conflict graph has three four-vertex components and a 31-vertex component. The former each have three maximum independent sets of size two. The latter has 324 maximum independent sets of size 14. Consequently the largest code containing this core has 354 + 3 · 2 + 14 = 374 words and there are 3³ · 324 = 8,748 such codes.

[The tenth witness](Code374j.lean) is invariant under reversal. It omits six of the original 372 common words. Of the 8,748 completions, 18 are fixed by reversal. No completion is fixed by an element of order three or six. Burnside's lemma gives (8,748 + 18) / 6 = 1,461 classes. The [verifier](verify_fifth.py) also enumerates every completion explicitly and finds six orbits of size three and 1,455 of size six under H.

The eight images of the 354-word core have pairwise unions of size at least 684. A union with a core of the first four families contains at least 573 words. Even allowing three omissions from an earlier core, this rules out any overlap. The new family contributes **69,984 labeled codes in 1,461 classes**. Together with the [first four families](EXCHANGES.md) this gives **31,087,512 labeled codes in 647,661 classes**.

Run `python3 -I -S -B verify_fifth.py --all --radius` to repeat the combined count and the additional separation check. The latter uses the [component search](verify_separation.py) at radius nine. It visits 712,327 connected search nodes and 146 combination nodes. Every code of size at least 374 outside this family omits at least ten words of each 354-word core. [Extending the search to radius twelve](COMPONENTS.md) strengthens this minimum to thirteen. Within this family no code admits a 375th word. The [nine-exchange result for the earlier families](CHANGES.md) therefore extends to the combined collection.

## Separation for the first, second and fourth families

The [separation check](verify_separation.py) shows that **any code of size at least 374 outside the first two families omits at least ten words from each of their 22,720,560 completions**. For the 48 completions of the 363-word cores the minimum is at least twelve. In particular these restrictions apply to the constructions of sizes 375 and 376. For the fourth family, run `python3 -I -S -B verify_separation.py --fourth` separately. It checks 78,265,943 connected search nodes. Any code of size at least 374 outside that family must omit at least **15** of the 370 core words of each image. The third family is outside the scope of these separation checks.

Here is the argument. Fix one of the three cores K. Call a word outside K free if it is compatible with every word of K. Let F be the set of free words and let a be the largest size of a compatible subset of F. The family check gives |K| + a = 374. Consider any other code meeting or exceeding this size and omitting at most r core words. Use r = 11 for the 363-word core, r = 9 for the 324-word core and r = 14 for the 370-word core.

Such a code must use a nonempty set X of words outside K that conflict with K. Write B for their combined neighbors in K and L for their combined neighbors in F. Only candidates with at most r neighbors in K can occur. For a fixed compatible X, keep all words of K outside B and choose the best compatible subset of F outside L. Thus the exact condition for a tie or improvement is

```
|X| - |B| ≥ a - alpha(F minus L),    |B| ≤ r,
```

where alpha denotes the maximum number of pairwise compatible words. The checker recomputes alpha by branching on whether to take a word, splitting disconnected graphs, and choosing a vertex of degree at most one whenever available. Taking a leaf is safe because its sole neighbor can be swapped out.

Choose a nonempty X of minimum cardinality that meets the condition. If X contains more than one word, each affected core word must conflict with at least two words of X. Otherwise we could remove its unique neighbor and restore that core word. At least one word of X would remain. This is why the connected search can always extend at a singly covered core word. With no such word it tries all extensions adjacent to the reached core words. The search also checks the singleton case.

Use the bipartite graph between X and B to define connected components. If there are several components, each must have strictly more new words than affected core words. A component with zero or negative gain could be discarded. The checker visits connected sets up to the six symmetries preserving K. For a search path with several possible next words it tries each in turn, forbidding the previous choices in later branches. Every connected candidate with the coverage property can be reached by following the first available word it contains at each step.

Finally the checker takes a component with the largest number of affected core words first and tests combinations with disjoint sets of affected core words. Every later component has cost at most half the original budget. All six orientations of these components are included. The loss of free words is calculated on the union of their forbidden sets. It can only increase as more words are forbidden. A small integer table bounds further gain using only the number of core words still available to remove. The check even allows conflicts among new words from different components. This gives an upper estimate, which still falls short of a tie in every case.

Uniform relabeling and reversal preserve distances, so the conclusions extend to all eight images of each core. The 374-word lists are verified in Lean. The family counts and the separation argument are checked by Python.

## Constructions with 373 words

The expected last line of `verify.py` is `1735720 labeled codes of size 373 in 36458 classes`. The first witness is in [Code373.lean](Code373.lean). Each subsequent file has its letter as a lowercase suffix. Search for `def words` for the explicit lists and `theorem lower_bound` for the claim. Lean checks the length, cardinality, distinctness, absence of any edit path of length below three between distinct words, and a pair at distance three. The kernel checks disjoint radius-one neighborhoods. Python independently calculates all 69,378 distances per file using the unit-cost edit recurrence.

## Additional witnesses from 19 December 2026

A through G are the seven constructions in the [original submission](../../evidence/dna-edit-distance-codes-short/lubensky-3/README.md). The following additional examples account for 1,198,592 more labeled codes in 25,097 new classes. The search used a six-element group generated by reversal and cyclic relabeling of C, G and T with A fixed. A Vulkan search selected compatible orbits. Some trials also allowed a three-word orbit under cyclic relabeling when the six-word orbit conflicted internally. An example obtained that way need only be invariant under the symbol cycle. Each core used for the count is invariant under the full six-element group. CPU replay checked the path that led to each of the listed examples. The search is heuristic. The explicit lists suffice to verify the bound independently of that search.

| Example | Core size | Completions per core | Classes | Search mode | Shuffle seed | Trial seed | Steps | Moves per tabu update |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [H](Code373h.lean) | 352 | 10,506 | 1,771 | 268435680 | 2940000000 | 2942137329 | 4,096 | 1 |
| [I](Code373i.lean) | 370 | 8 | 4 | 268435680 | 3035000000 | 3036238163 | 4,096 | 1 |
| [J](Code373j.lean) | 370 | 8 | 4 | 270532832 | 637000000 | 1637139541 | 4,096 | 2 |
| [K](Code373k.lean) | 364 | 133 | 49 | 270532832 | 835000000 | 1835225232 | 32,768 | 2 |
| [L](Code373l.lean) | 373 | 1 | 1 | 270532832 | 850000000 | 1851701802 | 8,192 | 2 |
| [M](Code373m.lean) | 373 | 1 | 1 | 270532832 | 865000000 | 1865305516 | 65,536 | 2 |
| [N](Code373n.lean) | 364 | 16 | 4 | 270533088 | 880000000 | 1881022531 | 16,384 | 2 |
| [O](Code373o.lean) | 370 | 8 | 2 | 270533088 | 880000000 | 880266219 | 16,384 | 2 |
| [P](Code373p.lean) | 373 | 1 | 1 | 270533088 | 880000000 | 880277315 | 16,384 | 2 |
| [Q](Code373q.lean) | 361 | 4,096 | 700 | 270534112 | 101000000 | 101235621 | 32,768 | 2 |
| [R](Code373r.lean) | 367 | 64 | 14 | 270533088 | 118000000 | 1118159251 | 32,768 | 2 |
| [S](Code373s.lean) | 373 | 1 | 1 | 270533856 | 135000000 | 1136089222 | 32,768 | 2 |
| [T](Code373t.lean) | 340 | 24,389 | 4,097 | 270533088 | 169000000 | 169063844 | 16,384 | 2 |
| [U](Code373u.lean) | 355 | 110,592 | 18,448 | 270533600 | 938800000 | 938816409 | 32,768 | 2 |

The integrated AMD Radeon GPU found U. The CPU reproduced its 32,768 steps and all 69,378 distances. The 39 candidates available beyond its core split into twelve disjoint edges and three five-vertex components. Each edge has two maximum independent sets of size one. Each five-vertex component has three of size two. This yields 2¹² × 3³ = 110,592 completions. Their fixed counts under the six core symmetries are 110,592, 0, 48, 0, 48 and 0, giving 18,448 classes.

## What the counts mean

The dictionary `FAMILIES` in [verify.py](verify.py) names the orbits whose intersections with each witness are removed to specify its core, with A, C, G, T represented by 0, 1, 2, 3. A core is a set of words required to stay in the code. For each of the 16,384 possible words, two tests decide compatibility with this core. Equality outside at most two positions permits at most two substitutions. A shared six-letter deletion permits a deletion and an insertion. These exhaust the ways two equal-length words can be within distance two.

The checker builds the graph on compatible words, joining two when their distance is below three. A maximum independent set supplies a largest possible completion. For each component the recursion splits on one vertex, either omitting it or taking it and removing its neighbors. The larger value wins. Counts add at a tie and multiply across disconnected components. For each specified core, the largest code containing it has exactly 373 words.

Equivalence allows one common alphabet permutation, optionally followed by reversing every word. The 48 transformations give eight distinct images of each core. The checker verifies that two different core images, including those from different examples, would together require more than 373 words. Hence the counts for these images are disjoint. To count classes, the checker applies Burnside's lemma to the six symmetries preserving each core. A fixed completion consists of whole cycles of a symmetry. Contracting compatible cycles to vertices weighted by cycle size gives the required fixed-set counts. A maximum below the target contributes zero.

These conditional optima apply only to codes containing one of the designated cores. The totals count examples proved here. Other size-373 codes may exist, and a larger code would have to avoid all these cores.

## Attribution

Computed locally on the contributor's laptop. OpenAI Codex (GPT-6) and assisting OpenAI models developed and ran the searches, generated the formal witnesses and prepared this supplement with the contributor's authorization. No external compute service was used for the search.
