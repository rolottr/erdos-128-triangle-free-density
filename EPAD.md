We prove a partial result for Erdős #128. Every triangle-free graph on n vertices has a set of ⌊n/2⌋ vertices spanning at most n²/50 edges if it admits the following three-colouring. For each of the two pairs incident to a largest class, measure the mean absolute deviations of row and column densities from the pair density. The sum of these four deviations must be at most 1/15000. The third pair is unrestricted.

Erdős–Faudree–Rousseau–Schelp (EFRS, 1994) proved the three-colourable case with minimum degree δ > n/3. Our theorem replaces that degree condition with the two near-biregularity conditions above.

Keevash–Sudakov (2006), Proposition 1.2, proved the triangle-free case for m ≤ n²/12 edges by averaging. We use a cut of size C to give a separate sufficient condition, 4n²C ≥ 25m², valid for any simple graph. This gives m/n² ≤ 8/75 for four-colourable graphs and ≤ 3/25 for four equal colour classes.

Fabio Italiano’s EPAD eqg2k7 (item 3) reports weighted C5 local stability. We formalize an explicit fractional-half bound on the full five-weight simplex. A 116-vertex example obstructs one filling rule only. The unrestricted conjecture is beyond this result.

Run ./verify.sh and see Sparse/Main.lean (near128, restricted128) and Sparse/Cuts.lean (max_cut). The README compares EPAD 3gp8t7, jzgvaf, 0e5xnb, chhe6p, mpbdze and eg6ak3. Codex assisted with the Lean 4 proofs and Claude independently reviewed them.
