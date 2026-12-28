# f(n) - t(n) for n ≤ 300

- f(n) is the largest k such that every graph on n vertices has a regular induced subgraph on at least k vertices; that
  is, the largest k with N<sub>≥k</sub> ≤ n.
- t(n) is the largest k with R(k,k) ≤ n: the size of clique or independent set that Ramsey's theorem guarantees.

A clique or an independent set is regular, so f(n) ≥ t(n). Erdős [Er1, Er2] asked whether f(n) - t(n) tends to
infinity. The table gives what is proved for each n up to 300. References are those of `README.md`.

| n | t(n) | f(n) | f(n) - t(n) | what changes at the start of the row |
|---|---|---|---|---|
| 1 | 1 | 1 | 0 | |
| 2-4 | 2 | 2 | 0 | R(2,2) = N<sub>≥2</sub> = 2 |
| 5 | 2 | 3 | 1 | N<sub>≥3</sub> = 5 |
| 6 | 3 | 3 | 0 | R(3,3) = 6 |
| 7-16 | 3 | 4 | 1 | N<sub>≥4</sub> = 7 |
| 17 | 3 | 5 | 2 | N<sub>≥5</sub> = 17 [DM26]; upper bound also by `cert_ge5_n17` |
| 18-20 | 4 | 5 | 1 | R(4,4) = 18 |
| 21-28 | 4 | 5 or 6 | 1 or 2 | N<sub>≥6</sub> ≥ 21 [DM26] |
| 29 | 4 | 6 | 2 | N<sub>≥6</sub> ≤ 29 [D26]; N<sub>≥7</sub> ≥ 30 [DM26] |
| 30-42 | 4 | ≥ 6 | ≥ 2 | N<sub>≥7</sub> is not known to be larger than 30 |
| 43-45 | 4 or 5 | ≥ 6 | ≥ 1 | R(5,5) ≥ 43 [Rad] |
| 46-89 | 5 | ≥ 6 | ≥ 1 | R(5,5) ≤ 46 [Rad] |
| 90-101 | 5 | ≥ 7 | ≥ 2 | N<sub>≥7</sub> ≤ 90, `cert_ge7_n90` |
| 102-159 | 5 or 6 | ≥ 7 | ≥ 1 | R(6,6) ≥ 102 [Rad] |
| 160-204 | 6 | ≥ 7 | ≥ 1 | R(6,6) ≤ 160 [Rad] |
| 205-281 | 6 or 7 | ≥ 7 | ≥ 0 | R(7,7) ≥ 205 [Rad] |
| 282-300 | 6, 7 or 8 | ≥ 7 and ≥ t(n) | ≥ 0 | R(8,8) ≥ 282 [Rad] |

So the difference is at least 1 for n = 5 and for every n with 7 ≤ n ≤ 204, and at least 2 for n = 17, for
29 ≤ n ≤ 42 and for 90 ≤ n ≤ 101. From n = 205 on, only f(n) ≥ t(n) is proved here: more would need an upper bound
on N<sub>≥8</sub>.

What is now shown, by N<sub>≥7</sub> ≤ 90:

- **f(n) - t(n) ≥ 1 for 102 ≤ n ≤ 105.** With the ranges 7 ≤ n ≤ 101 and 106 ≤ n ≤ 204 of [FBQ, Corollary 1.4],
  this gives f(n) > t(n) for every n with 7 ≤ n ≤ 204.
- **f(n) - t(n) ≥ 2 for 90 ≤ n ≤ 101.** Previously only f(n) - t(n) ≥ 1 was known for these n [FBQ].

The other rows follow from earlier results: a difference of at least 2 for 35 ≤ n ≤ 42, exactly 2 at n = 17 and exactly
1 at n = 18, 19, 20 are in [FBQ, Corollary 1.4], and at least 2 for 29 ≤ n ≤ 34 comes from N<sub>≥6</sub> ≤ 29 [D26].
