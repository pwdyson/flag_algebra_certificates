# Lean proofs for the certificates

A Lean 4 library (mathlib v4.30.0) with two kinds of proof:

- **Complete proofs**, with nothing left to other programs: seven bounds, among them N<sub>≥5</sub> = 17 and N<sub>6</sub> ≤ 39, and twelve exact values with a clique and
  an independent set excluded. Most of the bounds are weaker than those of the certificates.
- **The method, for the certificates**: if the numerical checks of a certificate hold, so does its bound. Lean proves this step (the reasoning of
  `METHOD.md`); the numerical checks are the work of `check.sh`.

## What is proved

| file | content |
|---|---|
| `RegularCert/Defs.lean` | definitions: `HasReg G k` (a regular induced subgraph on exactly k vertices), `HasRegGE G k` (on at least k) |
| `RegularCert/Sampling.lean` | the sampling identity: over all ordered samples, a square term averages to a square |
| `RegularCert/Certificate.lean` | square lines and cap lines have a nonnegative sum over the ordered samples of any graph (for cap lines: any graph for which the cap values hold); so if every window total is negative, the bound follows |
| `RegularCert/Local.lean` | the same for local terms (`pool 2`, `poolc 2`) and the degree line |
| `RegularCert/Six.lean` | the local list is enough for the local terms; the statement of every kind of certificate for five and six vertices |
| `RegularCert/Main.lean` | N<sub>≥7</sub> ≤ 89 and N<sub>7</sub> ≤ 161 |
| `RegularCert/Consequences.lean` | f(n) - t(n) ≥ 2 for 89 ≤ n ≤ 101 |

| certificates | theorem |
|---|---|
| `cert_ge7_n89`, `cert_eq7_n161` | `ge7_89`, `eq7_161` |
| `cert_eq6_n36`, `cert_ge6_n32` | `eq6_bound`, `ge6_bound` |
| `cert_eq6_n35_deg15_19`, `cert_eq6_n34_deg14_19`, `cert_eq6_n33_deg14_18` | `eq6_degree` |
| `cert_eq6_n35_noC7`, `cert_eq6_n35_noK3C4`, `cert_eq6_n35_no8` | `eq6_contains` (the first two), `eq6_no8` |
| `cert_ge6_n31_deg13_17`, `cert_ge6_n30_deg12_17`, `cert_ge6_n29_deg12_16` | `ge6_degree`; with a degree theorem as a hypothesis, `ge6_bound_of_degrees` |
| `cert_eq656_n32`, `cert_ge656_n29` | `eq656_bound`, `ge656_bound` |
| `cert_ge5_n17`, `cert_eq5_n23` | `ge5_bound`, `eq5_bound` |

## A complete proof: N<sub>6</sub> ≤ 46

The folder `N46` proves a weaker bound with nothing left to other programs: every graph on 46 or more vertices has a regular
induced subgraph on exactly six vertices (`N46.N6_le_46` in `N46/Main.lean`). Lean's kernel does the arithmetic and also checks that
the list of windows is complete.

| file | content |
|---|---|
| `Counting.lean` | the window scores of a graph on 46 vertices add up to 780 times a sum of squares, so one of them is not negative |
| `Digits.lean`, `Pick.lean`, `Vectors.lean`, `Flag.lean`, `Score.lean` | the checker works on packed integers; a window it accepts has a negative score |
| `Coverage.lean` | every graph on eight vertices without a regular induced subgraph on six is, up to the order of its vertices, one of the 10,480 windows |
| `VecChecks.lean`, `InvChecks.lean`, `WinCheck*.lean`, `CovCheck*.lean` | the kernel checks |
| `Tables.lean`, `CovTables.lean`, `Hints*.lean` | data written by the programs in `gen`; wrong data could only make a check fail |
| `Mutants.lean` | changed data are refused |

The certificate is our own: squares on windows of eight vertices, with four roots and two further vertices. The method (such windows,
packed vectors, completeness of the list by adding one vertex at a time) follows Octopus Math's Lean proof of N<sub>6</sub> ≤ 47 [O] and
Freitas Ramos, Barros Hulak and de Queiroz [FBQ] (references in the main `README.md`); none of their code is used.

## Complete proofs with windows of nine vertices

The folder `N113` proves six more bounds completely, again with the numerical checks and the completeness of every list of windows done
by Lean's kernel. HasReg and HasRegGE are as above; each bound holds for every graph on at least the stated number of vertices.

| theorem | file | statement | windows |
|---|---|---|---|
| `N113.Nge5_eq_17` | `FiveFinal.lean` | N<sub>≥5</sub> = 17, the lower bound from a graph on 16 vertices | 33,156 |
| `N113.N5_le_23` | `EqfFinal.lean` | N<sub>5</sub> ≤ 23 | 47,449 |
| `N113.Nge6_le_33` | `SixFinal.lean` | N<sub>≥6</sub> ≤ 33 | 94,293 |
| `N113.N6_le_39` | `EqsFinal.lean` | N<sub>6</sub> ≤ 39 | 95,902 |
| `N113.Nge7_le_111` | `Final.lean` | N<sub>≥7</sub> ≤ 111 | on eight vertices; 10,650 on nine for the cap |
| `N113.N7_le_400` | `EqvFinal.lean` | N<sub>7</sub> ≤ 400 | 134,841 |

**Why not the certificates of this repository?** They would be too large for the kernel. We estimated days of computing and more than 15 GB of
memory for one of them (an estimate, not a measurement). They mix several kinds of square with caps, a degree line or local terms, and the
cap values and local lists would need proofs of their own. So these proofs use other certificates, found for this purpose:

- **One kind of square**: five roots and tails of two vertices. The checker has a single formula, and one checker, proved right once, serves
  the four bounds for five and six vertices, N<sub>7</sub> ≤ 400 and the cap for N<sub>≥7</sub> ≤ 111.
- **Small data**: vectors of 16 integers of about 18 to 20 bits, equal for flags that a symmetry of the roots exchanges.
- **Complements**: for five and six vertices and N<sub>7</sub> ≤ 400 the vectors are also equal for a flag and its complement, so one check serves a graph and its complement.
- **Packed vectors**: a whole vector is one large integer, and one multiplication gives a dot product (the idea is Octopus Math's [O]).
- **Many small files**: each is checked by itself, so the memory stays small.

The price is a weaker bound. This form does not reach the N<sub>6</sub> ≤ 36 and N<sub>≥6</sub> ≤ 32 of the certificates above; our searches at 38 and at 32
stopped improving. For N<sub>≥5</sub> nothing is lost: 17 is the exact value.

For N<sub>≥7</sub> the main certificate has windows of eight vertices and one cap: in a graph with no regular induced subgraph on seven or more vertices, a
triangle has at most 16 common non-neighbours (`N113.In17.cap16`). The cap is proved by a certificate of the nine-vertex form.

## Exact values with a clique and an independent set excluded

ge6(r,s), written N<sub>≥6</sub>(r,s) in the main `README.md`, is the smallest N such that every graph on N vertices has a clique on r vertices, an independent
set on s vertices or a regular induced subgraph on at least six vertices; eq6(r,s) is the same with exactly six. The values were known from exhaustive
computer searches [D26]. `N113/SmallFinal.lean` collects ten of the twelve theorems, each with both
bounds: the upper bound for every graph on at least that number of vertices, the lower bound from a graph on one vertex fewer.

| (r,s) | ge6 | eq6 | files | upper bound |
|---|---|---|---|---|
| (3,3) | 6 | 6 | `SmallRam.lean` | complete lists |
| (3,4) | 9 | 9 | `SmallRam.lean` | complete lists |
| (3,5) | 11 | 12 | `GecFinal.lean`, `EqcFinal.lean` | certificates, 114 and 134 windows of nine vertices |
| (3,6) | 14 | 14 | `GeaFinal.lean`, `EqaFinal.lean` | certificates, 676 and 725 windows |
| (4,4) | 13 | 18 | `GfaFinal.lean`, `EqbFinal.lean` | ge6: complete lists; eq6: a certificate, 7,193 windows |
| (4,5) | 16 | 19 | `G16Final.lean`, `G45Final.lean`, folder `glue45` | gluing, 6,868 and 6,525 cases (see below) |

A certificate here has the form of the section above. A proof by complete lists adds one vertex at a time until no graph is left. For ge6(4,4) the neighbours of the
new vertex are decided one by one, and a branch ends as soon as it contains an excluded set or leads to a graph of the next list (`TreeCov.lean`); this
leaves 3,142,616 cases. We found no certificate of this form that gives ge6(4,4) ≤ 13.

For s = 6 the independent set says nothing new, since six independent vertices are a regular induced subgraph. `SmallCor.lean` states this for (3,6): every graph on at
least 14 vertices has a triangle or a regular induced subgraph on at least six vertices, the same holds with exactly six, and 13 vertices are not enough.

None of the twelve proofs uses another one of them, or a published result: each case is checked from the beginning.

The ten theorems of `SmallFinal.lean` together, from an empty folder: 5.5 hours of processor time, 68 minutes with 5 processes.

### (4,5): gluing

The certificates and complete lists do not reach N<sub>≥6</sub>(4,5) = 16 and N<sub>6</sub>(4,5) = 19: our certificates of this form stop at 20 and 21, and there are
millions of graphs to list. These two values are proved by gluing at a vertex v of largest degree D.

- The neighbours of v form a graph A on D vertices with no triangle, no five independent vertices and no excluded regular subgraph. Lean proves the complete lists of these:
  366 graphs on 1 to 10 vertices for 16, 419 on 1 to 11 vertices for 19.
- The other vertices form a graph B without a K<sub>4</sub>, four independent vertices or an excluded regular subgraph. Listing every B would give too many cases. Instead there
  is a small set of graphs on 4 to 8 vertices for each D such that every B contains one of them; Lean proves that too, by adding one vertex at a time until no graph is left.
  (For 19 and D = 11 one vertex is enough.)
- Each pair (graph A, member of the set) is one case: can the remaining pairs of vertices be chosen? The program CaDiCaL shows that they cannot and writes a refutation. Lean's
  kernel checks it, with a checker that is itself proved correct in Lean (`glue45/Rup.lean`, `GlueSat.lean`, `GlueTab.lean`; `Rup16.lean` and so on for 16). So neither CaDiCaL
  nor the programs that write the cases have to be trusted: wrong data can only make a check fail. We tried several kinds of wrong data, and all were refused.
- For the lower bounds Lean checks one graph on 15 and one on 18 vertices.

The refutations and compiled files are too large for the repository (26 GB for 19, 60 GB for 16). One program makes them again and does the whole proof; see "Build".

## What makes a complete proof fast or slow

The certificates of the complete proofs, `N46` included. N<sub>≥7</sub> ≤ 111 needs two certificates, so it has two rows.

| bound | vertices of a window | windows to score | squares (roots + tail) | root graphs | numbers per vector | other terms |
|---|---|---|---|---|---|---|
| N<sub>6</sub> ≤ 46 | 8 | 10,480 (complements listed separately) | 4+2 | 11 | 24 | none |
| N<sub>≥5</sub> = 17 | 9 | 33,156 | 5+2 | 18 | 16 | none |
| N<sub>5</sub> ≤ 23 | 9 | 47,449 | 5+2 | 18 | 16 | none |
| N<sub>≥6</sub> ≤ 33 | 9 | 94,293 | 5+2 | 18 | 16 | none |
| N<sub>6</sub> ≤ 39 | 9 | 95,902 | 5+2 | 18 | 16 | none |
| N<sub>7</sub> ≤ 400 | 9 | 134,841 | 5+2 | 18 | 16 | none |
| N<sub>≥7</sub> ≤ 111, main | 8 | 6,118 | 6+1 and 4+2 | 78 + 6 | 32 | one kind of cap, 2,878 weights |
| N<sub>≥7</sub> ≤ 111, cap | 9 | 10,650 | 5+2 | 34 | 16 | none |

The time Lean needs:

| bound | per window | all window scores | the list is complete | total processor time | time with 5 processes |
|---|---|---|---|---|---|
| N<sub>6</sub> ≤ 46 | 0.05 s | about 9 minutes | not measured separately | about 10 minutes | 5 minutes (7 processes) |
| N<sub>≥5</sub> = 17 | 0.33 s | 3.1 hours | 1.0 hours | 5.1 hours | 69 minutes |
| N<sub>5</sub> ≤ 23 | 0.32 s | 4.3 hours | 1.0 hours | 5.5 hours | 71 minutes |
| N<sub>≥6</sub> ≤ 33 | 0.29 s | 7.7 hours | 1.1 hours | 9.1 hours | 117 minutes |
| N<sub>6</sub> ≤ 39 | 0.32 s | 8.5 hours | 1.4 hours | 10.1 hours | 131 minutes |
| N<sub>7</sub> ≤ 400 | 0.34 s | 12.8 hours | 1.4 hours | 14.6 hours | 193 minutes (other programs were running) |
| N<sub>≥7</sub> ≤ 111 | 0.87 s (main), 0.36 s (cap) | 2.5 hours | 0.7 hours | 4.7 hours | 69 minutes |

- **The number of windows** matters most. The four bounds for five and six vertices with windows of nine vertices and N<sub>7</sub> ≤ 400 share one checker and need about
  0.3 s per window, so their time follows the length of the list.
- **Eight or nine vertices** matters mainly because there are far fewer graphs on eight.
- **The number of root graphs** hardly matters: each is a table lookup. The cap has 34 and takes about as long per window as the bounds with 18.
- **Complements**: for five and six vertices with windows of nine vertices and for N<sub>7</sub> ≤ 400, one calculation serves a graph and its complement. The main
  certificate for N<sub>≥7</sub> scores both. Its two kinds of square, longer vectors and cap terms also cost time; how much each costs was not measured.

The times of the bounds in `N113` were measured on one computer, each from an empty folder. Those for N<sub>≥7</sub> ≤ 111 are from an earlier certificate of the same size, for 113; a sample of windows took the same time with both. A file needs up to 3.6 GB (the main file of N<sub>7</sub> ≤ 400 up to 6.6 GB), most of it mathlib, which the processes share.

## What is not proved for the certificates

This section is about the certificates in the first tables above, not about `N46` and `N113`. Each item is a hypothesis of the theorems, or stands between
the theorems and the files:

- **the window totals**: that every total is negative (`score9`), and that the list of windows is complete (`geng` and the filters);
- **the local list**: that the local sum is nonnegative for every graph of the list, and that no graph on 16 vertices belongs to
  it (`jenum`, `local_check`);
- **the cap values** (`poolext`, `geext`, and the Ramsey numbers they use);
- **published results**: R(6,6) ≥ 102 for f(n) - t(n), and the degree theorem of [D26] for N<sub>≥6</sub> ≤ 31 and 30;
- **the certificate files**: the theorems speak of any certificate with the properties above. That the score defined in Lean is the
  one `score9` computes for these files was tested, not proved: on eight pairs of a certificate and a window, for one line of each kind that the
  certificate has (two of its cap lines), a separate program that follows the Lean definitions gave the same total as `score9`.

The theorems use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`): `RegularCert/Axioms.lean`
prints them during the build.

## Build

With [elan](https://github.com/leanprover/elan) installed, in this folder:

```
lake exe cache get     # downloads mathlib, already compiled (several GB)
lake build             # the library for the certificates
lake build N46         # the complete proof of N_6 <= 46
```

`lake build N46` needs about 10 minutes of processor time, shared between the cores, and about 1 GB of memory for each core. The library itself compiles in under a minute once mathlib is there and its files are on a fast disk.

The proofs with windows of nine vertices take hours (table above), so build them one at a time:

```
export LEAN_NUM_THREADS=5         # files compiled at the same time; use fewer if memory is short
lake build N113.FiveFinal         # N_{>=5} = 17
lake build N113.EqfFinal          # N_5 <= 23
lake build N113.SixFinal          # N_{>=6} <= 33
lake build N113.EqsFinal          # N_6 <= 39
lake build N113.Final             # N_{>=7} <= 111
lake build N113.EqvFinal          # N_7 <= 400
```

`lake build N113` builds all six. Each ends by printing its theorem's axioms, which should be the three standard ones.

The ten exact values of `SmallFinal.lean` need one more step first. Their files for ge6(4,4) = 13 (62 MB) are not in the repository; a program writes them, always the same:

```
python3 N113/gen/lists44.py N113  # Python 3.10 or later, no packages; about 4 minutes with 7 processes
lake build N113.SmallFinal
```

The two values for (4,5) have a program of their own, because their data are made on the spot. It needs a C compiler; CaDiCaL comes with Lean:

```
python3 glue45/build.py 19 /path/to/folder19 5    # N_6(4,5) = 19, with 5 processes
python3 glue45/build.py 16 /path/to/folder16 5    # N_{>=6}(4,5) = 16
```

The last line should say PROVED and name the three standard axioms. The program can be stopped and started again with the same folder: finished files are kept.
It writes nothing in this folder.

On our computer (8 cores, busy with other work, Lean limited to 6 GB of memory) the steps took, in hours added over all processes:

| | refutations (CaDiCaL) | Lean's kernel, all cases | everything else | disk space |
|---|---|---|---|---|
| 19 | 14 | about 150 | 11 | 26 GB |
| 16 | 5 | about 61 | 5 | 60 GB |

The last steps read all compiled cases and go faster with more memory.

Most of the files in `N46` and `N113` were written by the programs in their `gen` folders, which are included to show how. Nothing in a proof depends on them:
Lean checks what they wrote. Except for `lists44.py` and the programs for (4,5), the programs for `N113` need the certificates and lists of windows they started from, which are not included.
