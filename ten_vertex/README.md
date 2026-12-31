# N<sub>6</sub> ≤ 33, by squares on 10-vertex graphs

`eq6_n33` proves that every graph on 33 vertices has a regular induced subgraph on exactly six vertices. There is no condition on the degrees.
This folder has its own checker and does not change the other certificates or their checks.

## Checking it

1. Download `eq6_n33_ten_vertex.zip` from the [Releases page](https://github.com/pwdyson/flag_algebra_certificates/releases) and unpack it here:
   `eq6_n33.cert`, `eq6_n33.links8` and `eq6_n33.pair6`.
2. With nauty's source directory after `make` (the library is needed, not only the programs) and about 5.5 GB of free memory:

       export NAUTY=/path/to/nauty
       bash check.sh eq6_n33 5

   The last line should be `CERTIFICATE VERIFIED: every graph on 33 vertices has a regular induced subgraph on exactly six vertices`.

## The argument

Suppose G is a graph on n = 33 vertices with no regular induced subgraph on exactly six vertices; call such graphs admissible. Every induced subgraph of G is
admissible, and so is the complement of G. Three quantities, each a sum over the 10-vertex subsets T of G, are ≥ 0 for every such G:

1. **The 9-vertex part** (`.cert`): squares and local inequalities on 9-vertex graphs, as in [`METHOD.md`](../METHOD.md). Each 9-vertex graph has an exact
   total, and T gets the sum of the totals of its ten 9-vertex subgraphs.
2. **Squares on 8 roots** (`.links8`): for each 8-vertex type there is an integer vector c for each way to join one more vertex to it. For an 8-set W of G and
   the vertices u outside W, |Σ<sub>u</sub> c<sub>u</sub>|² ≥ 0. A pair {u,v} together with W is a 10-set, so (n - 9)|Σ c<sub>u</sub>|² is the sum over these pairs of
   2(n - 9)⟨c<sub>u</sub>,c<sub>v</sub>⟩ + |c<sub>u</sub>|² + |c<sub>v</sub>|². T gets one such term for each of its 45 pairs.
3. **Squares on 6 roots** (`.pair6`): for each of the 74 non-regular 6-vertex types there is an integer vector c for each way to add two more vertices. For a 6-set
   W and the pairs A outside W, |Σ<sub>A</sub> c<sub>A</sub>|² ≥ 0. Multiplied by (n - 8)(n - 9) it is the sum, over the 10-sets T that contain W, of
   2(n - 8)(n - 9)⟨c<sub>A</sub>,c<sub>B</sub>⟩ for the disjoint pairs A, B in T, 2(n - 8)⟨c<sub>A</sub>,c<sub>B</sub>⟩ for those with one common vertex, and 2|c<sub>A</sub>|² for each A.

Each part also has a positive integer multiplier. In 2 and 3 the terms are averaged over all maps of the type to itself or to its complement, so they do not depend on how the roots are numbered.

So the sum of the totals over all 10-subsets of G is ≥ 0. But `score10.c` computes the total of every admissible 10-vertex graph, exactly, in integers, and all of them
are < 0. So G does not exist.

Completeness: every admissible 10-vertex graph is an admissible 9-vertex graph plus one vertex. The program tries all 512 ways to add a vertex to each of the 95,902
admissible 9-vertex graphs (one of each complementary pair). As a check, it counts the labelled admissible 10-vertex graphs: 16,069,878,494,046.

`tests/test.sh` compares the program with a brute-force calculation in Python.

## Credit

The squares on 8 roots over 10-vertex graphs, and the form of the 9-vertex part, are due to T. N. Engøy
([six-people](https://github.com/TheodorNEngoy/six-people)), who used them in his proposed N<sub>6</sub> ≤ 35. The 9-vertex part rests on the sampling identity of [FBQ].
The squares on 6 roots, the coefficients, the programs and the exact check are ours.
