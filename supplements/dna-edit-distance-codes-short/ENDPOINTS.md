# Endpoint restrictions at minimum edit distance five

Consider length-seven words over four symbols, with unit cost for each insertion, deletion or substitution. Suppose different words have Levenshtein distance at least five.

* With seven or more words starting with the same symbol, a code has **at most 22 words**. The same holds for the last symbol.
* With 23 words the initial counts must be 6, 6, 6 and 5 in some order. The same holds at the other end.
* With 24 words **each symbol occurs exactly six times at each end**. Every ordered pair of initial and final symbols occurs at most twice.

In particular the only possible row or column types of the 4 × 4 endpoint table for a size-24 code are permutations of (2, 2, 1, 1) and (2, 2, 2, 0). Whether a code of size 24 exists remains open. None of the arguments assumes a symmetry of the code.

## Reproduction

The following commands use a new working directory because the programs can reuse completed blocks. Run them from the supplement directory on a Linux x86-64 machine with BMI2, a C++20 compiler and OpenMP. All data are generated locally. The first number passed to a program is the thread count. Allow several CPU hours and space for the six-letter codes and block reports. The source of [seven75.cpp](seven75.cpp) is shared by the two partner checkers. All three calculations use [endpoint75.hpp](endpoint75.hpp) and the shared project definitions in [base75.hpp](base75.hpp). No external graph is required.

~~~sh
set -e
work=$(mktemp -d)
for name in seven75 pairs75 colors75 cells75
do
  g++ -std=c++20 -O3 -march=native -fopenmp "$name.cpp" -o "$work/$name"
done
cd "$work"
mkdir daten funde75 laeufe
./seven75 4 8192 0 8191 fill
./seven75 4 8192 0 8191 audit
./pairs75 4 23 0 31 200 checkpairs compare
./colors75 4 23 0 31 200 checkcolors compare
./colors75 4 23 0 8191 1 full fill
./cells75 4 graph 0 0
./cells75 4 fill 0 8191
./cells75 4 audit 0 7
~~~

For an alternative full run use `./pairs75 4 23 0 8191 1 full fill` **in place of** the full `colors75` command, starting from a fresh directory. Both write to the same set of output files. The stride 200 commands are only comparisons. The full calculation requires stride 1. Check that the full partner search reports `found=0` and processes all 8,192 blocks. On a fresh run its six totals are 16,456,954, 4,610,375,735, 501,287,750, 30,011,064, 10,925,641 and 2,081,019. The cell calculation in fill mode reports `No balanced code of size 24 with three words in one endpoint cell`.

## Seven equal initial symbols

The [eight-symbol calculation](PREFIX75.md) gives an upper bound of 18 if at least eight words start with the same symbol. Assume that exactly seven do and that the code has at least 23 words. Keep those seven and 16 of the other words. One of the three other initial symbols occurs at least six times. Keep six words from that part for the second stage.

### First part

A common initial or final symbol can be canceled when computing edit distance. This follows from the edit-distance recurrence and the triangle inequality. Dropping the initial symbol gives a set U of seven six-letter words at mutual distance at least five.

The program orders words by their base-four values. It lists the lexicographically least sorted representative under the 24 uniform symbol permutations and optional reversal of all tails. The first word must be least in its own orbit. No image of another word can precede it. Whenever an image of the first pair has that same first word, its second word cannot precede the chosen second word. The initial filters enforce these necessary constraints.

From 107 possible first words there are 65,361 admissible first pairs. The search chooses further words in increasing order and intersects the available set with the distance-five neighbors of each choice. Every finished set is compared with all 48 images. There are 18,648,329 completions before the final test and **16,456,954 classes** after it. The audit repeats the enumeration using the original 4,096-bit masks, checking all stored representatives in order against the compressed enumeration.

### Second part and completion

Every six-letter tail in the second part V must have distance at least four from every tail in U. Changing the first symbol costs only one edit. The six words of V must have pairwise distance at least five. For each U the program intersects its seven distance-four neighbor sets, then enumerates six-cliques in the distance-five graph on that intersection.

Taking the least representative of U may have reversed the tails. A uniform symbol permutation extends to whole words by relabeling the initial symbols too. A reversal of the tails must be undone before adjoining initial symbols if the original orientation requires it. Consequently the search tries both common tail directions and all 12 ordered choices of distinct initial symbols. It checks all cross distances on the actual seven-letter words.

Of 501,287,750 tail pairs (U, V), there are 30,011,064 choices including direction and initial symbols that pass this check. For each such choice intersect the neighborhoods of all 13 words. In 2,081,019 cases this leaves at least ten candidates. A clique search examines the possibilities for ten additional words, with no restriction on their initial symbols. There is no completion.

[pairs75.cpp](pairs75.cpp) uses an ordered enumeration. [colors75.cpp](colors75.cpp) speeds up the second part by greedily extracting independent sets. If h more vertices are required, a clique must use a vertex outside any h − 1 independent sets. Branch on the first such vertex in the clique, retaining the already colored candidates and excluding earlier branch vertices. This covers all possibilities without overlap. Both versions use the same search after the second part. The original computation shared the 8,192 blocks between the two versions. On a sample of 1,164 first parts each version agreed with the direct search. Summing the completed blocks once each gives the totals above.

Reversing all seven-letter words proves the result for a common final symbol. Hence 24 is an upper bound, and size 24 forces equal counts at each end.

## Three words with the same endpoints

Arrange any hypothetical size-24 code in four rows by first symbol and four columns by last symbol. Each row or column has size six. In one row, cancel the common first symbol. No pair among the six remaining strings can agree in more than one position, since otherwise four substitutions suffice. This allows at most 15 agreements in total. Each of the six positions contributes at least two by distributing six words over four symbols. Four equal symbols in one position would contribute six there and at least ten elsewhere. Thus each cell contains at most three words.

Assume a cell has three words. By relabeling its endpoints are either (0, 0) or (0, 1). After canceling both endpoints the three middle words of length five must have pairwise distance five. There are 169,104 unordered triples. For each of the two endpoint choices, retain the least image under the operations fixing the ordered endpoint pair. These are uniform relabelings with optional reversal of the full words. There are 12 operations in the equal case and four in the distinct case. This gives **56,595** cases in total.

[cells75.cpp](cells75.cpp) completes the first row with three words outside the cell, then the selected column with three words outside the row. At each step it enforces all distances to already selected words. This gives 80,771,305 row choices and **2,112,450,451 row and column combinations**. Nine words have now been selected.

The remaining words must lie in the other three rows and columns. For each row the required number is six minus the number already selected in the completed column. The remaining column capacities are obtained analogously. The program chooses a row, enumerates all cliques of the required size in that row subject to the capacities, and updates all remaining candidate sets. The order used to choose rows changes only the running time. A preliminary clique test can reject the first remaining row when even ignoring column capacities there are too few mutually compatible candidates. The audit command bypasses this test and compares the first eight blocks covering 56 starting triples and 2,596,440 row and column combinations.

No complete code was found. The full graph was checked against direct dynamic programming for all 134,209,536 unordered pairs of distinct words. All calculations are finite searches. OpenAI Codex developed the programs and prepared this note.
