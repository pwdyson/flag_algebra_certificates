# Method and file format

The proof behind the certificates, how the certificates differ from each other, and the file format in enough detail to
write an independent checker. Results, quick start and references ([E], [FBQ], ..) are in `README.md`. The N<sub>6</sub> ≤ 36
certificate, `cert_eq6_n36`, is the running example.

## The argument

The method is that of flag algebras (Razborov [R]): a score that has nonnegative mean on every graph, but is negative on
every small graph that a counterexample could contain. Flag algebras usually work in the limit of large n. Here n is
fixed and every count is exact, as in Freitas Ramos, Barros Hulak and de Queiroz [FBQ].

Assume that some graph on n vertices has no regular induced subgraph on six vertices. Its complement has none either,
because the complement of a regular graph is regular. Let G be one of these two graphs, chosen with probability 1/2
each, and let v_1, .., v_9 be distinct vertices of G in a random order, all orders equally likely. The certificate
turns such a sample into an integer, its score, by adding up terms of two kinds:

1. **Squares.** A square term has r roots with a prescribed labelled graph, a tail size k with r + 2k <= 9, and a
   function f. For given roots, f assigns an integer to each k-set of the remaining N = n - r vertices, according to
   the edges inside the k-set and from it to the roots. The term counts only when v_1, .., v_r induce the prescribed
   graph. It then multiplies f(A), for the tail A = {v_{r+1}, .., v_{r+k}}, by a weighted sum of values f(B_j), one
   for each j = 0, .., k: B_j is a tail that has j vertices in common with A and is completed by the vertices sampled
   after A, and its weight C(k,j) C(N-k,k-j) is the number of k-sets that meet A in j vertices. On average, then,
   f(A) is multiplied by the sum of f over all k-sets, and for given roots the mean of the term is
   (sum_A f(A))^2 / C(N,k), which is never negative. The identity is Lemma 3.1 of Freitas Ramos, Barros Hulak and de
   Queiroz [FBQ]; the version for ordered samples is Engøy's [E].
2. **Local terms.** These count only when v_1 and v_2 are not adjacent. Write J for the subgraph spanned by the
   vertices adjacent to both. Three things cannot occur in J: an induced C<sub>4</sub> (adding v_1 and v_2 gives a 4-regular
   graph on six vertices), a K<sub>5</sub> (adding v_1 gives a K<sub>6</sub>), and a regular induced six. The certificate has an integer
   weight w for each type of graph on at most six vertices. For each k = 0, .., 6 such that A_k = {v_3, .., v_{k+2}}
   lies in J, the term adds C(n-2,k) w[type of A_k]. Its mean for given v_1 and v_2 is the sum of w[type of A] over
   all sets A of at most six vertices of J, and the weights are such that this sum is nonnegative for every graph J
   with none of the three. Terms of this kind are also Engøy's [E]; they extend, in complement form, the signed
   edge-pool tests of [FBQ, Section 4].

Hence the mean score of a random sample from G is at least 0. That mean is also an average over the graphs W that nine
vertices of G can induce, and none of these has a regular induced six. But for **every** graph W on nine vertices
with no regular induced six, the scores of its 9! orderings and of those of its complement add up to a **negative**
number. This is a contradiction at n = 36, so there is no such graph on 36 vertices.

The check therefore consists of:

| step | program | what it establishes |
|---|---|---|
| the windows | `scripts/make_windows.sh` (`geng`, `noreg6`, `labelg`, `complg`) | all 191,776 graphs on 9 vertices with no regular induced six, 95,902 classes up to isomorphism and complementation |
| the local list | `scripts/make_J.sh` (`jenum`, `labelg`) | all 574,333 possible graphs J (orders 0..15; none of order 16) |
| no overflow | `scripts/bound.py` | every value score9 and local_check form fits in a signed 128-bit integer |
| windows negative | `score9` | the exact total of every window is < 0 |
| local sums | `local_check` | the local sum of every J is >= 0 |
| the identity | `overlap36` | formula 1 averages exactly to (sum f)^2 / C(N,k) at this n (random integer f; a mutant with one wrong coefficient must fail) |
| a control | `check.sh` | the same certificate scored with n = 27 fails, as it must: graphs on 27 vertices with no regular induced six exist [DM26] |

## Other certificates

The other sixteen certificates use the same argument with six changes, each recorded in the claim file and checked
by `check.sh`:

1. **The family.** For N<sub>≥6</sub> (`family ge6`) the windows are the graphs on 9 vertices with no regular induced
   subgraph on 6, 7, 8 or 9 vertices (`bin/regtypes filter 6 9`): 188,560 graphs, 94,293 classes. A graph with no
   regular induced subgraph on six or more vertices has none on exactly six, so the local list J and its inequalities
   are the same as for N<sub>6</sub>, and so is everything else.
2. **A degree line** `deg a b L` (L >= 0, a + b = n - 1). If every degree of G lies in [a, b], then
   sum_v (deg v - a)(b - deg v) >= 0, so this sum may be added to the expected score. Per ordered sample it is the term
   L [ (a + b - 1)(n - 1) A(v_1, v_2) - (n - 1)(n - 2) A(v_1, v_2) A(v_1, v_3) - a b ] (A = adjacency), whose sum over
   all ordered 9-tuples of G is L (n - 1)! / (n - 9)! sum_v (deg v - a)(b - deg v). The complement of G has degrees
   n - 1 - deg v, again in [a, b] because a + b = n - 1, so both orientations are covered. A certificate with a
   degree line therefore proves: **no graph on n vertices without a regular induced six (or six or more) has all its
   degrees in [a, b]**. The degree range itself is not checked here: it is the assumption of the claim (for
   `cert_ge6_n31_deg13_17` and `cert_ge6_n30_deg12_17` it is a theorem of [D26]).
3. **Restricted windows** (`windows noK3C4`, `noC7`, `no8`). Only the windows with no induced K<sub>3</sub>+C<sub>4</sub> or its complement
   (no induced C<sub>7</sub> or its complement, no regular induced 8-vertex subgraph) need a negative total. If G had no such
   induced subgraph, none of its 9-vertex induced subgraphs would have one, and the argument goes through; so every
   G on n vertices contains one. `bin/regtypes classify` counts the regular induced 7-, 8- and 9-vertex subgraphs of
   each window and sorts the 7-vertex ones by type (2-regular: C<sub>7</sub> or K<sub>3</sub>+C<sub>4</sub>; 4-regular: their complements).
4. **One orientation** (`family eq656`, for N<sub>6</sub>(5,6)). The graphs with no regular induced six and no K<sub>5</sub> are not closed
   under complements, so G is not replaced by its complement at random: the score is taken on G as it is, and the
   windows are listed up to isomorphism only (`bin/regtypes filter 6 6 5`: 168,680 graphs). Two things change:
   - Each of the 34 graphs on five vertices has its own block of pair squares (with the complement step, a root graph
     and its complement share one).
   - The local terms get a second set of weights, for the other side: for two **adjacent** roots, J' is the subgraph
     spanned by the vertices adjacent to neither, and the types are those of its **complement**. The complement of J' has no
     induced C<sub>4</sub>, no K<sub>5</sub> and no regular induced six, and, because G has no K<sub>5</sub>, no independent 5-set. For the first
     pool, J now also has no K<sub>4</sub> (with a root: K<sub>5</sub>). So both local lists are parts of the same list of 574,333 graphs:
     those with no K<sub>4</sub>, and those with no independent 5-set; `local_check` picks them out.
5. **Squares only** (`family ge5`, `eq5`, for N<sub>≥5</sub> and N<sub>5</sub>). The windows are the graphs on 9 vertices with no
   regular induced subgraph on 5..9 vertices (`bin/regtypes filter 5 9`: 66,308 graphs, 33,156 classes) or on
   exactly 5 (`bin/regtypes filter 5 5`: 94,893 graphs, 47,449 classes); the graph counts agree with the table of
   [DM26]. The common neighbourhood J of two non-adjacent vertices may now contain an induced C<sub>4</sub>, so the local list and
   its types are not those above. These certificates use no local terms: every pool weight is 0, which `check.sh`
   checks (and `score9` refuses a nonzero pool weight for these families), so there is no local list to build and
   no local inequality to check. The rest of the argument is unchanged.
6. **Caps** (`family ge7`, for N<sub>≥7</sub>; squares only as in 5, windows `bin/regtypes filter 7 9`: 268,920 graphs,
   134,476 classes). A cap line `cap k mask B ...` names a graph S on k vertices and a number B such that in every
   graph G with no regular induced subgraph on seven or more vertices, at most B vertices are adjacent to none of the
   vertices of an induced copy of S. For each copy of S and each choice of 8 - k further vertices R', with P the set
   of those common non-neighbours of S, the quantity w (n - 8)(B - |P|) is >= 0; the cap line's weight w >= 0 may
   depend on the graph induced by S and R' (its type). Written per ordered sample, this is the term
   w [B - |P n R| - (n - 8) [v_9 in P]] (R = v_1..v_8, S = v_1..v_k), whose sum over the n - 8 choices of v_9 is
   w (n - 8)(B - |P|) (encoding below), so it may be added to the score. These are the "marked terms" of [FBQ, Lemma
   3.2], here with nine-vertex windows. The values B are a lemma outside the score:
   the graph A spanned by those vertices makes S + A (disjoint union) a graph of the family, and `bin/poolext` lists
   every such A, one vertex at a time and up to isomorphism, until none is left (`scripts/check_caps.sh`, run by
   `check.sh`; `src/poolext.c` gives why one vertex at a time reaches every A). For `cert_ge7_n91`: S = K<sub>3</sub>, K<sub>4</sub>, C<sub>4</sub>, C<sub>5</sub>, C<sub>6</sub>, 2K<sub>3</sub>, 3K<sub>2</sub> with B = 15, 11, 8, 8, 5, 6, 3; each value is attained, and the first two are Theorem 1.3 of
   [FBQ]. The search for the triangle lists about 84 million graphs A (orders 1 to 15) and takes about 45 minutes.
   Two other families use caps:
   - `family eq7` (N<sub>7</sub>; windows `bin/regtypes filter 7 7`: 269,646 graphs, 134,841 classes). The values B follow from
     Ramsey numbers (`scripts/caps_ramsey.py`). An independent set of A and one of S together are independent, so
     A has no independent set on 7 - alpha(S) vertices (alpha = the largest independent set); A has no K<sub>7</sub>; and if S
     contains an induced C<sub>4</sub>, A has no triangle, because K<sub>3</sub>+C<sub>4</sub> is regular on 7 vertices. So
     B = R(w, 7 - alpha(S)) - 1, with w = 3 if S contains an induced C<sub>4</sub> and w = 7 otherwise.
   - `family ge656` (N<sub>≥6</sub>(5,6); one orientation as in 4, squares only, windows `bin/regtypes filter 6 9 5`: 165,591
     graphs up to isomorphism). The cap terms count in the one orientation only. The values B are checked as for ge7,
     with `bin/geext` in place of `bin/poolext`: it tries every neighbourhood of the new vertex. Some of the 31 values
     are one larger than the largest A found, which is allowed.

They also use two more kinds of squares, both read by `score9` (encoding below): `shape4` (no roots, 4-vertex tails,
11 types) and `tails` with one root and 4-vertex tails (90 types). `cert_eq656_n32` writes its rooted triples as
`tails` with two roots, once for non-adjacent roots (the same as `rooted3`) and once for adjacent roots.

The two certificates for seven vertices also use `links` squares: seven roots and a single tail vertex, whose value
depends only on which of the roots it is adjacent to. There is one block of these for each graph on seven vertices, up to
complement, that can occur on the roots: 519 of the 522. The other three are K<sub>7</sub>, C<sub>7</sub> and K<sub>3</sub>+C<sub>4</sub>, which are regular.

| certificate | windows (claimed / all) | square lines: pair, rooted3, shape4, tails | degree line |
|---|---|---|---|
| `cert_ge6_n32` | 94,293 / 94,293 | 4,480, 24, 5, 28 | -- |
| `cert_ge6_n31_deg13_17` | 94,293 / 94,293 | 3,210, 15, 5, 25 | `deg 13 17 4793621` |
| `cert_ge6_n30_deg12_17` | 94,293 / 94,293 | 3,153, 17, 5, 26 | `deg 12 17 13409869` |
| `cert_ge6_n29_deg12_16` | 94,293 / 94,293 | 2,519, 13, 5, 25 | `deg 12 16 12949310` |
| `cert_eq6_n36` | 95,902 / 95,902 | 1,671, 0, 0, 0 | -- |
| `cert_eq6_n35_noK3C4` | 95,123 / 95,902 | 4,608, 30, 5, 30 | -- |
| `cert_eq6_n35_noC7` | 95,202 / 95,902 | 3,780, 19, 5, 26 | -- |
| `cert_eq6_n35_no8` | 95,766 / 95,902 | 3,689, 15, 5, 23 | -- |
| `cert_eq6_n35_deg15_19` | 95,902 / 95,902 | 4,608, 23, 5, 23 | `deg 15 19 9627719` |
| `cert_eq6_n34_deg14_19` | 95,902 / 95,902 | 4,054, 19, 5, 24 | `deg 14 19 48398598` |
| `cert_eq6_n33_deg14_18` | 95,902 / 95,902 | 2,653, 14, 5, 27 | `deg 14 18 38336444` |
| `cert_eq656_n32` | 168,680 / 168,680 | 8,704, 64 (32 + 32), 9, 32 | -- |
| `cert_ge5_n17` | 33,156 / 33,156 | 2,048, 32, 8, 32 | -- |
| `cert_eq5_n23` | 47,449 / 47,449 | 2,048, 32, 8, 32 | -- |
| `cert_ge656_n29` | 165,591 / 165,591 | 8,704, 64 (32 + 32), 10, 32; and 31 cap lines | -- |
| `cert_ge7_n91` | 134,476 / 134,476 | 2,115 (2,114 on five roots, 1 on four), 32, 6, 0; 4,152 `links`; and 8 cap lines for 7 graphs S | -- |
| `cert_eq7_n163` | 134,841 / 134,841 | 4,795 (4,608 on five roots, 187 on four), 32, 8, 0; 4,152 `links`; and 14 cap lines for 13 graphs S | -- |

In each of these two certificates one graph S has two cap lines. The terms of both lines are added, so this is the same as
one line with the sums of the weights; two of those sums are above 2^62, the limit for a single entry (see "File" below).

The negative control of `check.sh` removes the degree line when there is one (some window must then be >= 0), and
otherwise the rooted3 squares. For `cert_eq656_n32` it scores the same certificate with n = 26 instead of 32: graphs
on 26 vertices with no K<sub>5</sub> and no regular induced six exist (N<sub>6</sub>(5,6) = 27), so some window must be >= 0. Likewise
`cert_ge5_n17` is scored with n = 16 and `cert_eq5_n23` with n = 20, orders at which such graphs exist [DM26],
and `cert_ge656_n29` with n = 19 (N<sub>≥6</sub>(5,6) = 20 [D26]).
`cert_ge7_n91` is scored with n = 29 and `cert_eq7_n163` with n = 70, where such graphs exist too [DM26]. `cert_eq6_n36` has only pair squares and is scored
with n = 27, an order at which graphs with no regular induced six exist [DM26].

## Encoding (enough to write an independent checker)

Vertices of a labelled graph on s vertices are 0..s-1; the graph is the integer **mask** with bit i(i-1)/2 + j set
when i > j are adjacent (the same bit order as graph6). The **least mask** of a graph is the smallest mask over all
relabellings.

**File.** Line 1: `n 9 count` (host order n, window size 9, number of square lines). Then `count` lines
`r k mask flag w dim q_0 .. q_{dim-1}`, then `pool 2 135 w_0 .. w_134` and `pool 3 45 w_0 .. w_44`. All entries are
decimal integers (|x| < 2^62).

**Window total.** For a 9-vertex graph W, the total is the sum, over both orientations (W and its complement) and all
9! orderings v_1..v_9 of its vertices, of the score of the ordered sample. The score is the sum of the terms below.

**Square line** `r k mask flag w dim q`. Applies to an ordering when the roots v_1..v_r, in this order (root i is
v_{i+1}), induce exactly the labelled graph `mask`; it then adds w * f(A) * sum_{j=0..k} C(k,j) C(N-k,k-j) f(B_j),
where N = n - r, A = {v_{r+1}, .., v_{r+k}}, B_j = the last j vertices of A followed by v_{r+k+1}, .., v_{r+2k-j}, and
f(X) = q[index(X)] with the index of the k-set X, given the roots, defined per family:

| flag | r, k | dim | index of the tail X given roots 0..r-1 |
|---|---|---|---|
| `pair` | 5, 2 (or 4, 2) | 1056 (272) | for X = {x, y}: with l(x) = sum of 2^i over the roots i adjacent to x (the link), R = 2^r (32, or 16 for r = 4), a = min(l(x), l(y)), b = max(l(x), l(y)), e = 1 if x ~ y else 0: index = sum_{a' < a} 2(R - a') + 2(b - a) + e, i.e. the triples (a, b, e) with a <= b in lexicographic order; dim = R(R + 1) |
| `rooted3` | 2, 3 | 120 | the roots must be non-adjacent (mask 0). Label the 5 vertices root 0 = 0, root 1 = 1, and X as 2, 3, 4 in the order that makes the mask smallest (over the 6 orders of X). The 120 distinct masks so obtained, over all graphs on 5 vertices with 0 and 1 non-adjacent, sorted increasingly; the index is the position in that list |
| `tails` | r, k (r + k <= 6, r + 2k <= 9) | the number of types | with the roots labelled 0..r-1 in order and X labelled r..r+k-1 in the order that makes the mask of the (r+k)-vertex graph smallest (over the k! orders of X), the index is the position of that least mask in the increasing list of all such least masks whose root part is `mask`. The other certificates use r = 1, k = 4 (mask 0, 90 types); `cert_eq656_n32` also r = 2, k = 3 with mask 0 and mask 1 (120 types each) |
| `shape4` | 0, 4 | 11 | the `tails` rule with r = 0, k = 4: the 11 graphs on 4 vertices by least mask, increasing |
| `links` | 7, 1 | 128 | for X = {x}: the sum of 2^i over the roots i adjacent to x |

(`rooted3` is the `tails` rule with r = 2, k = 3, mask 0. `links` squares and pair squares on 4 roots, both also in
Engøy's certificate, occur here only in the certificates for seven vertices.)

**Degree line** `deg a b L` (at most one; a + b = n - 1, L >= 0): for every ordering it adds, in each orientation,
L [ (a + b - 1)(n - 1) A(v_1, v_2) - (n - 1)(n - 2) A(v_1, v_2) A(v_1, v_3) - a b ], A = adjacency in that
orientation. `local_check` reads the certificate without this line.

**Families.** `score9` reads the environment variable `CG9_FAMILY`: `eq6` (default; forbidden regular order 6) or
`ge6` (forbidden orders 6..9). It changes only which windows are valid inputs (score9 refuses a window with a
forbidden regular set); the scoring is the same. `eq656` (forbidden regular order 6, and K<sub>5</sub>) does change the scoring:
the window total is the sum over the 9! orderings of W alone, without its complement, and the file has one more line.
`ge5`, `eq5`, `ge7` and `eq7` (forbidden orders 5..9, 5, 7..9, 7) score as `ge6` but refuse a nonzero pool weight.
`ge656` (forbidden orders 6..9, and K<sub>5</sub>) scores as `eq656`; its certificate has every pool weight 0 and no `poolc` line.

**Cap lines** `cap k mask B nt rmask_1 w_1 .. rmask_nt w_nt` (at most 32; w >= 0). S is the
graph on k vertices with adjacency `mask`. For an ordering v_1..v_9 whose first k vertices induce exactly `mask`, let
R = v_1..v_8 and P = the vertices adjacent to none of v_1..v_k; the score gains, in each orientation (for
`ge656`, in the one orientation scored), w [B - |P n R| - (n - 8) [v_9 in P]], where w is the weight of the type of R: the class of R's 28-bit mask under
relabelling v_1..v_k by an automorphism of S and permuting v_{k+1}..v_8. Each `rmask` (a 28-bit mask of a graph on
8 vertices whose first k vertices induce `mask`) names its class; a class not listed has weight 0, and a class may
be listed only once in a line. Two lines may have the same S; the terms of all cap lines are added.

**Second local pool** `poolc 2 135 w'_0 .. w'_134` (family `eq656` only). When v_1 and v_2 are adjacent, the score gains
sum_{k=0..6} C(n-2, k) [A_k is inside J'] w'[type'(A_k)], where A_k = {v_3, .., v_{k+2}}, J' = the common non-neighbours
of v_1 and v_2 among the window's vertices, and type'(A) = the type (table below) of the **complement** of the graph
induced by A. The local inequality is the one of pool 2 with w' in place of w_2, over the graphs J of the pair list with
no independent 5-set; for pool 2 itself only the J with no K<sub>4</sub> are needed in this family.

**Local terms.** For t = 2 (pool 2) and t = 3 (pool 3): when v_1..v_t are pairwise non-adjacent, the score gains
sum_{k=0..8-t} C(n-t, k) [A_k is inside J] w_t[type(A_k)], where A_k = {v_{t+1}, .., v_{t+k}} and J = the common
neighbours of v_1..v_t among the window's vertices. The type of a set of s <= 6 vertices:

| s | types | order |
|---|---|---|
| 0, 1 | 0, 1 | -- |
| 2 | 2, 3 | non-edge, edge |
| 3 | 4..7 | by number of edges 0..3 |
| 4 | 8..17 | sorted degree sequence 0000, 0011, 0112, 0222, 1113, 1111, 1122, 1223, 2233, 3333 (C<sub>4</sub> = 2222 cannot occur) |
| 5 | 18..44 | the 27 least masks of 5-vertex graphs with no induced C<sub>4</sub> and no K<sub>5</sub>, sorted increasingly |
| 6 | 45..134 | the 90 least masks of 6-vertex graphs with no induced C<sub>4</sub>, no K<sub>5</sub> and not regular, sorted increasingly |

Pool 3 uses the types 0..44 (sets of at most 5 vertices). By the three exclusions for J ("The argument",
item 2), every set that a local term can meet has one of these types.

**Local inequalities.** For every graph J of the pair list (scripts/make_J.sh), sum over all subsets A of V(J) with
|A| <= 6 (the empty set once) of w_2[type(A)] must be >= 0; for J of the triple list also the same sum with w_3 over
|A| <= 5. (Pool 3 is zero in all seventeen certificates.)

Example: the first square line begins `5 2 0 pair 1 1056 92360 -45361 ...`: five roots with no edges among them
(mask 0), two tail vertices, weight 1; q has one entry per triple (a, b, e).

