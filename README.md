# Sum-of-squares certificates for regular induced subgraphs on five, six and seven vertices

New results:

- **N<sub>6</sub> ≤ 33**: every graph on 33 vertices has a regular induced subgraph on exactly six vertices. The previous bounds were 36, by Engøy [E], and 35,
  proposed by Engøy on 31 December 2026 [E2]; version 0.7.0 of this repository had 34. The proof adds up squares on 10-vertex graphs. It uses Engøy's idea of squares on eight roots, and adds squares on six
  roots. It has its own folder, checker and download: [`ten_vertex/`](ten_vertex/README.md).
- **N<sub>≥7</sub> ≤ 89**: every graph on 89 vertices has a regular induced subgraph on at least seven vertices. The
  previous bound was 106 [FBQ].
- **N<sub>7</sub> ≤ 161** (since lowered to 157 by Engøy [E3], who started from this certificate; our `check.sh` accepts his file): every graph on 161 vertices has a regular induced subgraph on exactly seven vertices. The previous
  bound was the Ramsey bound R(7,7) ≤ 492 [Rad].

**What 89 settles:**

- **f(n) - t(n) ≥ 1 for n = 102, 103, 104 and 105.** These four orders were the gap in the known range, so now
  f(n) > t(n) for every n with 7 ≤ n ≤ 204.
- **f(n) - t(n) ≥ 2 for 89 ≤ n ≤ 101.** Previously only f(n) - t(n) ≥ 1 was known for these n.

Here f(n) is the largest k such that every graph on n vertices has a regular induced subgraph on at least k vertices, and
t(n) is the largest k with R(k,k) ≤ n, the size of clique or independent set that Ramsey's theorem guarantees. A clique
or an independent set is regular, so f(n) ≥ t(n); Erdős [Er1, Er2] asked whether f(n) - t(n) tends to infinity. [FBQ]
proved f(n) > t(n) for 7 ≤ n ≤ 101 and for 106 ≤ n ≤ 204. N<sub>≥7</sub> ≤ 89 gives f(n) ≥ 7 for every n ≥ 89, while
t(n) = 5 for 89 ≤ n ≤ 101 and t(n) ≤ 6 for n = 102 to 105. [`F_MINUS_T.md`](F_MINUS_T.md) has a table of what is proved about f(n),
t(n) and their difference for every n up to 300.

Five vertices: **N<sub>≥5</sub> ≤ 17**, which confirms, by a different method, the upper bound in Dyson and McKay's exact value
N<sub>≥5</sub> = 17 [DM26]; theirs was an exhaustive computer search.

**Proved in Lean.** The folder [`lean/`](lean/README.md) has complete proofs of the bounds below: Lean's kernel does all the arithmetic and also
checks that no graph is missing. Except for N<sub>≥5</sub> and N<sub>5</sub> they are weaker than the bounds of the certificates, which are too large for Lean:

| | N<sub>≥5</sub> | N<sub>5</sub> | N<sub>≥6</sub> | N<sub>6</sub> | N<sub>≥7</sub> | N<sub>7</sub> |
|---|---|---|---|---|---|---|
| proved in Lean | = 17 | ≤ 23 | ≤ 33 | ≤ 39 | ≤ 111 | ≤ 400 |
| certificate alone | ≤ 17 | ≤ 23 | ≤ 32 | ≤ 33 | ≤ 89 | ≤ 161 |

It also proves twelve exact values, known before from exhaustive computer searches [D26]. N<sub>≥6</sub>(r,s) is the smallest N such that every graph on N
vertices has a clique on r vertices, an independent set on s vertices or a regular induced subgraph on at least six vertices; N<sub>6</sub>(r,s) is the
same with exactly six:

| (r,s) | (3,3) | (3,4) | (3,5) | (3,6) | (4,4) | (4,5) |
|---|---|---|---|---|---|---|
| N<sub>≥6</sub>(r,s) | 6 | 9 | 11 | 14 | 13 | 16 |
| N<sub>6</sub>(r,s) | 6 | 9 | 12 | 14 | 18 | 19 |

The bounds in the row "proved in Lean" and the twelve exact values are proved entirely in Lean, with nothing left to other programs. The stronger bounds in the row
"certificate alone" are not: for them Lean proves that the method is correct, and `check.sh` does the numerical checks. The exception is N<sub>6</sub> ≤ 33, whose squares on
ten-vertex graphs are not in the Lean files: its argument is in [`ten_vertex/README.md`](ten_vertex/README.md).

## Quick start

You need a 64-bit C compiler with `__int128` (GCC or Clang), GNU make, bash, Python 3, `sha256sum` or `shasum`, and nauty
(https://pallini.di.uniroma1.it/; its programs `geng`, `labelg` and `complg`). For N<sub>6</sub> ≤ 33 see [`ten_vertex/README.md`](ten_vertex/README.md) instead.

1. **Get the certificates.** They are too large for the repository (371 MB in all), so a clone contains only their claim
   files. Download the `cert_*.txt` files, or the archive that contains them all, from this repository's
   [Releases page](https://github.com/pwdyson/flag_algebra_certificates/releases)
   and put them in `certificates/`.
2. **Check the fastest one** (about 5 minutes). It proves N<sub>≥5</sub> ≤ 17:

       export NAUTY=/path/to/nauty        # the directory with geng, labelg and complg; not needed if on the PATH
       bash check.sh certificates/cert_ge5_n17.txt 4

   The 4 is the number of parallel scoring processes. The last line should be

       CERTIFICATE VERIFIED: every graph on 17 vertices has a regular induced subgraph on at least five vertices

3. **Check them all** (several hours):

       bash check_all.sh 4

   This prints one PASS or FAIL line per certificate and compares each output with the one in `expected/`.

`check.sh` compiles the programs, refuses a certificate whose SHA-256 is not the one in its claim file, and writes a log
`check_<certificate>_<time>.log`.
Its working folder `work_<certificate>_<time>` (up to 200 MB) is deleted after a pass and kept after a failure; `KEEP_WORK=1`
keeps it always.

## Notation

All graphs are simple, and "a regular induced k" is short for a regular induced subgraph on k vertices.

- N<sub>≥k</sub>: the smallest order n at which no graph can avoid having a regular induced subgraph of order k or more.
- N<sub>k</sub>: the same for a regular induced subgraph of order exactly k.
- N<sub>≥6</sub>(5,6) and N<sub>6</sub>(5,6): the same for k = 6, but only for graphs in which K<sub>5</sub> is absent: the smallest order n at which
  every graph with no K<sub>5</sub> has a regular induced subgraph on at least six, or exactly six, vertices.

## History

- Dyson and McKay [DM26] give lower bounds, among them N<sub>≥6</sub> ≥ 21 and N<sub>6</sub> ≥ 28 (a graph on 27 vertices with no
  regular induced subgraph on six vertices).
- Freitas Ramos, Barros Hulak and de Queiroz [FBQ] proved N<sub>≥6</sub> ≤ 35 and N<sub>≥7</sub> ≤ 106 with integer
  sum-of-squares certificates.
- Dyson [D26] improved this to N<sub>≥6</sub> ≤ 29 and proved N<sub>6</sub> ≤ 52 (previously only the Ramsey bound N<sub>6</sub> ≤ 160).
- Octopus Math [O] proved N<sub>6</sub> ≤ 47, with a Lean formalisation.
- Engøy [E] proved N<sub>6</sub> ≤ 36 with a certificate on nine-vertex windows.
- Engøy [E2] proposed N<sub>6</sub> ≤ 35 with a certificate that adds squares on eight roots over ten-vertex graphs. We have not checked his files.
- He later gave a second certificate for N<sub>6</sub> ≤ 34 [E4], without squares on six roots. We have not checked it.

Besides the results at the top, this repository gives (all in "Results" below):

- N<sub>≥6</sub> ≤ 32 by a certificate alone, and N<sub>≥6</sub> ≤ 31 and 30 with the degree theorem of [D26];
- for N<sub>6</sub>, several results at 33 to 35 vertices under conditions on the degrees or on the subgraphs;
- N<sub>5</sub> ≤ 23 (the exact value is 21 [DM26]);
- N<sub>6</sub>(5,6) ≤ 32 and N<sub>≥6</sub>(5,6) ≤ 29, with the method adapted to families that are not closed under complements.

This repository contains seventeen integer certificates (tables below), the programs that check them in exact
arithmetic, and programs that regenerate from scratch every list the check runs over. No solver, floating point or
external data is involved in the check, with one exception: the cap values of `cert_eq7_n161` rest on four published
Ramsey numbers R(3,t).

## Results

Each certificate is checked by `check.sh` against its claim file (`certificates/<name>.claim`: the family, the windows
that must score negative, the degree range, the certificate's SHA-256, the statement). Some certificates
need a condition on the graph: every degree in a given range, or a given subgraph absent. Their results are stated both
ways: as a property that every graph without a regular induced six must have, and as the bound that follows once the
condition is proved.

**At least seven (N<sub>≥7</sub>).** Known: 30 ≤ N<sub>≥7</sub> [DM26]; N<sub>≥7</sub> ≤ 106 [FBQ].

| certificate | n | result |
|---|---|---|
| `cert_ge7_n89` | 89 | **N<sub>≥7</sub> ≤ 89**: every graph on 89 vertices has a regular induced subgraph on at least seven vertices. Improves 106 [FBQ]; it uses seven cap values, which `check.sh` recomputes from scratch |

**Exactly seven (N<sub>7</sub>).** Known: N<sub>7</sub> ≤ R(7,7) ≤ 492 [Rad]. Starting from the certificate below, Engøy proposed N<sub>7</sub> ≤ 157 on 31 December 2026 [E3]. We ran our `check.sh` on
his certificate on 1 January 2027 and it passed. It is in his repository, not here.

| certificate | n | result |
|---|---|---|
| `cert_eq7_n161` | 161 | **N<sub>7</sub> ≤ 161**: every graph on 161 vertices has a regular induced subgraph on exactly seven vertices. Rests on published Ramsey numbers as well as on the certificate: its thirteen cap values follow from R(3,3), R(3,4), R(3,5) and R(3,7) |

**At least six (N<sub>≥6</sub>).** Known: 21 ≤ N<sub>≥6</sub> ≤ 29 [DM26, D26]; previous certificate bound N<sub>≥6</sub> ≤ 35 [FBQ].

| certificate | n | result |
|---|---|---|
| `cert_ge6_n32` | 32 | **N<sub>≥6</sub> ≤ 32** (improves the certificate bound 35 of [FBQ]) |
| `cert_ge6_n31_deg13_17` | 31 | every graph on 31 vertices with no regular induced subgraph on six or more vertices requires a vertex of degree outside [13, 17]. [D26] proves that every degree of such a graph on n ≥ 21 vertices lies in [n - 18, 17], which is [13, 17] here, so **N<sub>≥6</sub> ≤ 31** |
| `cert_ge6_n30_deg12_17` | 30 | every such graph on 30 vertices requires a vertex of degree outside [12, 17]. By the same theorem of [D26] every degree lies in [n - 18, 17], which is [12, 17] here, so **N<sub>≥6</sub> ≤ 30** |
| `cert_ge6_n29_deg12_16` | 29 | every such graph on 29 vertices requires a vertex of degree outside [12, 16]; equivalently, none has all its degrees in [12, 16] |

The bounds 31 and 30 rest on the degree theorem of [D26] as well as on the certificate; 32 rests on the certificate
alone. None improves N<sub>≥6</sub> ≤ 29 [D26]; they show how far the certificate method reaches by itself.

**Exactly six (N<sub>6</sub>).** Known: 28 ≤ N<sub>6</sub> [DM26]; N<sub>6</sub> ≤ 36 [E]; N<sub>6</sub> ≤ 35 proposed [E2]. The best bound here is N<sub>6</sub> ≤ 33, in
[`ten_vertex/`](ten_vertex/README.md). The certificates in this table use nine-vertex graphs only and came before it. Since N<sub>6</sub> ≤ 33, there are no such graphs on 33, 34 or 35 vertices at
all, so the conditional results are now only of interest for the method.

| certificate | n | result |
|---|---|---|
| `cert_eq6_n36` | 36 | **N<sub>6</sub> ≤ 36**: the bound of Engøy [E], by a new, independent certificate with fewer and different square blocks (compared below the table) |
| `cert_eq6_n35_noK3C4` | 35 | every graph on 35 vertices with no regular induced six contains K<sub>3</sub>+C<sub>4</sub> (a triangle and a 4-cycle, disjoint) or its complement as an induced subgraph. Equivalently: a proof that such a graph cannot contain K<sub>3</sub>+C<sub>4</sub> or its complement would give N<sub>6</sub> ≤ 35 |
| `cert_eq6_n35_noC7` | 35 | every graph on 35 vertices with no regular induced six contains C<sub>7</sub> (the 7-cycle) or its complement as an induced subgraph. Equivalently: a proof that such a graph cannot contain C<sub>7</sub> or its complement would give N<sub>6</sub> ≤ 35 |
| `cert_eq6_n35_no8` | 35 | every graph on 35 vertices with no regular induced six contains a regular induced subgraph on 8 vertices. Equivalently: a proof that such a graph cannot contain a regular induced subgraph on 8 vertices would give N<sub>6</sub> ≤ 35 |
| `cert_eq6_n35_deg15_19` | 35 | every graph on 35 vertices with no regular induced six requires a vertex of degree outside [15, 19]. Equivalently: a proof that all degrees of such a graph lie in [15, 19] would give N<sub>6</sub> ≤ 35 |
| `cert_eq6_n34_deg14_19` | 34 | every graph on 34 vertices with no regular induced six requires a vertex of degree outside [14, 19]. A computation in progress should show that every degree of such a graph on n vertices, 28 ≤ n ≤ 35, lies in [n - 20, 19], which is [14, 19] at 34; this certificate would then give a second proof of N<sub>6</sub> ≤ 34 |
| `cert_eq6_n33_deg14_18` | 33 | every graph on 33 vertices with no regular induced six requires a vertex of degree outside [14, 18]. The computation above gives [13, 19] at 33; a second proof of N<sub>6</sub> ≤ 33 would also need degree 19 (equivalently 13, by complementing) excluded |

So every graph on 35 vertices with no regular induced six contains induced copies of K<sub>3</sub>+C<sub>4</sub>-type, C<sub>7</sub>-type and regular
8-vertex subgraphs, and requires a vertex of degree outside [15, 19]; excluding any one of these four would prove
N<sub>6</sub> ≤ 35.

The certificate for 36 uses the same nine-vertex windows and local terms as Engøy's [E], but one kind of square (pair
squares on five roots) instead of five, 18 square blocks instead of 360 and 1,671 square lines instead of 2,542.

**Five vertices (N<sub>≥5</sub>, N<sub>5</sub>): a calibration.** Known exactly: N<sub>≥5</sub> = 17 and N<sub>5</sub> = 21 [DM26], by exhaustive
computer search. These certificates test how close the method comes when the answer is known.

| certificate | n | result |
|---|---|---|
| `cert_ge5_n17` | 17 | **N<sub>≥5</sub> ≤ 17**: every graph on 17 vertices has a regular induced subgraph on at least five vertices. This is the exact value [DM26], reached by squares alone |
| `cert_eq5_n23` | 23 | **N<sub>5</sub> ≤ 23**: every graph on 23 vertices has a regular induced subgraph on exactly five vertices. Two above the exact value 21 [DM26] |

**At least six, in graphs with no K<sub>5</sub> (N<sub>≥6</sub>(5,6)).** Known: N<sub>≥6</sub>(5,6) = 20 [D26], by exhaustive computer search.

| certificate | n | result |
|---|---|---|
| `cert_ge656_n29` | 29 | **N<sub>≥6</sub>(5,6) ≤ 29**: every graph on 29 vertices with no K<sub>5</sub> has a regular induced subgraph on at least six vertices. This shows how far the certificate method reaches here: it proves 29, not the exact value 20. It has 31 cap lines, whose values `check.sh` recomputes from scratch |

**Exactly six, in graphs with no K<sub>5</sub> (N<sub>6</sub>(5,6)).** Known: N<sub>6</sub>(5,6) = 27 [D26], by exhaustive computer search.

| certificate | n | result |
|---|---|---|
| `cert_eq656_n32` | 32 | **N<sub>6</sub>(5,6) ≤ 32**: every graph on 32 vertices with no K<sub>5</sub> has a regular induced subgraph on exactly six vertices. This shows how far the certificate method reaches here: it proves 32, not the exact value 27 |

## How the proof works

Suppose a graph G on n vertices has no regular induced subgraph of the forbidden orders. Pick nine of its vertices at
random. A certificate gives every such sample an integer score, built so that

- the **average** score over all samples from G is at least 0, because the score is a sum of squares and of terms known to
  be nonnegative for such a graph; and
- the total score of **every** nine-vertex graph that G could contain is negative.

Both cannot hold, so G does not exist. The first point is an identity, proved in [`METHOD.md`](METHOD.md); the second is a finite list
of integer computations, 33,156 to 168,680 of them depending on the certificate. `check.sh` does those computations
exactly. The certificates themselves were found by numerical optimisation and then rounded to integers; how they were
found plays no part in the proof.

[`METHOD.md`](METHOD.md) has the full argument, how the certificates differ from each other, and the file format in enough detail to
write an independent checker.

## What has to be trusted

- **The programs here**, about 1,700 lines of C, Python and shell, and the compiler. All proof arithmetic is on integers, and
  `scripts/bound.py` checks that nothing can overflow. `score9.c` was written from the formulas in Engøy's note [E] and
  his description of the file format, without using his programs; it was first used to check his certificate
  independently.
- **nauty**, which generates the graphs on nine vertices and removes isomorphic copies. The lists are regenerated on every
  run, and their sizes and SHA-256 are compared with recorded values.
- **Published Ramsey numbers**, for `cert_eq7_n161` only: R(3,3) = 6, R(3,4) = 9, R(3,5) = 14, R(3,7) = 23 [Rad].
- **The degree theorem of [D26]**, for N<sub>≥6</sub> ≤ 31 and N<sub>≥6</sub> ≤ 30 only.

Each run also includes controls that must fail: a deliberately wrong identity, and
the same certificate at an order where a graph of the family exists or with a needed part removed.

## Running time

With 4 to 6 processes most certificates take 5 to 15 minutes. `cert_eq7_n161`, `cert_eq656_n32` and `cert_ge656_n29` take 15 to
30 minutes, and `cert_ge7_n89` about an hour, most of it for the cap values (one process).

## Files

- `check.sh`, `check_all.sh` -- check one certificate, or all of those in `certificates/`.
- [`ten_vertex/`](ten_vertex/README.md) -- N<sub>6</sub> ≤ 33: the argument, its own checker `ten_vertex/check.sh`, and the claim file.
- `certificates/` -- a claim file `cert_*.claim` for each of the seventeen certificates; the certificates go here too.
- [`METHOD.md`](METHOD.md) -- the argument and the file format.
- [`F_MINUS_T.md`](F_MINUS_T.md) -- table of f(n), t(n) and f(n) - t(n) for n ≤ 300.
- `src/` -- `score9.c`: exact window scores. `local_check.c`: the local sums. `overlap36.c`: the identity test.
  `noreg6.c`, `regtypes.c`: the window filters. `jenum.c`: the local graphs. `poolext.c`, `geext.c`: the cap values.
- `scripts/` -- the list generators, the overflow bound and the cap checks.
- `expected/` -- the expected output of each check (without times), and the SHA-256 of the sorted lists.
- `tests/` -- regression tests of the programs: `for t in tests/test_*.sh; do bash "$t"; done`.
- [`lean/`](lean/README.md) -- the Lean proofs: what each one proves and how to build it. Not needed for `check.sh`.
- `SHA256SUMS` -- the SHA-256 of every file outside `lean/`, the certificates included.

## Who did what

This is an outline with examples, not a complete list. Much of the work was done in many small steps, back and forth,
and is not itemised here.

**Earlier work by others.** The method is flag algebras (Razborov [R]), as applied to this problem by Freitas Ramos,
Barros Hulak and de Queiroz [FBQ], and extended to nine-vertex windows by Engøy [E].

**Paul Dyson** directed the project: he chose the problems and target bounds, decided which approaches to pursue or
drop, ran the large GPU searches, and decided what to publish. He also chose what to prove completely in Lean, including
N<sub>≥5</sub> = 17, a bound for N<sub>7</sub> and the exact values for small (r,s). Examples of his mathematical contributions:

- the observation that his earlier classification [D26] forces every degree of an n-vertex graph with no regular
  induced subgraph on six or more vertices to lie between n − 18 and 17 (for n ≥ 22). This made N<sub>≥6</sub> ≤ 31 and
  N<sub>≥6</sub> ≤ 30 possible;
- the proposal to limit degrees in the same way for exactly six vertices, which led to the certificates with a degree
  condition;
- the question whether all the largest known graphs with no regular induced subgraph on exactly six vertices contain one
  on eight. They do, and this led to the certificate that every 35-vertex graph has a regular induced subgraph on
  exactly six or exactly eight vertices;
- the proposal to treat the case with no K<sub>5</sub>, where a graph and its complement are no longer interchangeable;
- the proposal to leave out whole kinds of squares, which gave a simpler certificate for N<sub>6</sub> ≤ 36;
- the observation that for s = 6 the independent set need not be excluded separately, because six independent vertices
  are already a regular induced subgraph. This gave the simpler Lean statement for (3,6).

**Claude Opus 5.5 and 5.6** (AI models made by Anthropic) did most of the technical work, under his direction. For
example, Claude:

- turned the degree limits into a term that a certificate can use, and tested which limits would help before the long
  searches;
- worked out the cap terms in the form used for seven vertices, building on [FBQ], with a separate weight for each type;
- extended the search and checking programs to seven and five vertices, and to the case with no K<sub>5</sub>;
- wrote the GPU search programs, and diagnosed and fixed searches that stalled;
- wrote the programs that turn approximate solutions into exact integer certificates;
- wrote the checking programs and their tests, including tests that deliberately damaged certificates are rejected;
- wrote the Lean proofs and the programs that generate their data, following the method of [O] and [FBQ] for the complete
  proofs (none of their code is used);
- ran the exact checks, analysed failed attempts, and drafted the documentation.

**ChatGPT and Gemini**, asked for ideas, suggested, among other things, the optimisation method (Burer–Monteiro) and the
case split behind the C<sub>7</sub> and K<sub>3</sub>+C<sub>4</sub> certificates.

Every certificate can be checked with the programs here, using exact integer arithmetic. Paul Dyson takes responsibility
for the contents.

## References

- [DM26] P. W. Dyson and B. D. McKay, arXiv:2604.08215.
- [D26] P. W. Dyson, *Upper bounds for Ramsey numbers for regular induced subgraphs of order six*, arXiv:2612.14762.
- [Er1] P. Erdős, *On some of my favourite problems in various branches of combinatorics*, Annals of Discrete Mathematics 51
  (1992), 69-79.
- [Er2] P. Erdős, *Some of my favorite solved and unsolved problems in graph theory*, Quaestiones Mathematicae 16 (1993),
  333-350.
- [FBQ] A. Freitas Ramos, D. Barros Hulak and R. J. G. B. de Queiroz, *Upper bounds for Ramsey numbers of regular
  induced subgraphs, with verified certificates*, hexagon:2612.00338v2,
  https://hexagonmath.org/abs/2612.00338v2.
- [R] A. A. Razborov, *Flag algebras*, Journal of Symbolic Logic 72 (2007), 1239-1282.
- [Rad] S. P. Radziszowski, *Small Ramsey numbers*, Electronic Journal of Combinatorics, Dynamic Survey 1.
- [E] T. N. Engøy, *Are 36 people enough?*, note and certificate (14 Dec 2026),
  https://github.com/TheodorNEngoy/six-people/tree/main/36
- [E2] T. N. Engøy, proposed result N<sub>6</sub> ≤ 35 with certificate (31 Dec 2026),
  https://github.com/TheodorNEngoy/six-people/tree/main/35
- [E3] T. N. Engøy, proposed result N<sub>7</sub> ≤ 157 with certificate (31 Dec 2026),
  https://github.com/TheodorNEngoy/six-people/tree/main/seven
- [E4] T. N. Engøy, second certificate for N<sub>6</sub> ≤ 34 (31 Dec 2026),
  https://github.com/TheodorNEngoy/six-people/tree/main/34
- [O] Octopus Math, *math-killer*, a Lean proof of N<sub>6</sub> ≤ 47, https://github.com/octopus-sios/math-killer

## Licence

Two licences, assigned by path in `REUSE.toml` (REUSE specification, https://reuse.software; check with
`reuse lint`):

- the programs and the Lean proofs (`src/`, `scripts/`, `tests/`, `lean/`, `check.sh`, `check_all.sh`, `Makefile`): GNU
  GPL-3.0-or-later, text in `LICENSES/GPL-3.0-or-later.txt` (also `COPYING`);
- the certificates, expected outputs, checksum lists and this documentation (`certificates/`, `expected/`,
  `SHA256SUMS`, `README.md`, `lean/README.md`, [`METHOD.md`](METHOD.md), [`F_MINUS_T.md`](F_MINUS_T.md), `CITATION.cff`, `REUSE.toml`): Creative Commons Attribution 4.0
  International (CC-BY-4.0), text in `LICENSES/CC-BY-4.0.txt`.
