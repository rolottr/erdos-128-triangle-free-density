# Sparse halves from cuts and degree variance

**Preliminary partial result for [Erdős #128](https://www.erdosproblems.com/128).** Every triangle-free graph with a three-colouring whose two pairs incident to a largest class have total mean degree deviation at most $1/15000$ contains a set of $\lfloor n/2\rfloor$ vertices spanning at most $n^2/50$ edges.

The proofs passed Lean kernel replay and an independent AI review. The comparison with the upstream statement is textual. This release makes no claim of human peer review.

For each of those two bipartite adjacency matrices, take the mean absolute deviation of row densities from the matrix density, and the same for columns. Sum these four numbers. The third pair has no regularity requirement. The class sizes and the two densities may differ. The exact biregular case has deviation zero. An example in [the proof](proof.md) has positive deviation.

[Keevash–Sudakov (2006), Proposition 1.2](https://doi.org/10.1016/j.jctb.2005.11.003) proved the triangle-free case for $m \le n^2/12$ by averaging. Our averaging argument uses a large cut and can reach higher densities under that extra hypothesis.

**An independent cut criterion.** If a finite simple graph on $n$ vertices with $m$ edges has any cut with $C$ crossing edges and $4n^2C\ge25m^2$, it has a set of $\lfloor n/2\rfloor$ vertices spanning at most $n^2/50$ edges. No triangle restriction is needed in this criterion.

For **any four labels**, if $D$ edges have equally labelled ends, the sufficient condition is $8n^2(m-D)\ge75m^2$. In particular, a four-colourable counterexample would require $m/n^2>8/75$, or $>3/25$ with four equal colour classes. This extends the range of the [reported general low-density result](https://github.com/google-deepmind/formal-conjectures/issues/11232) ($m/n^2\le0.0978$) under extra structural hypotheses.

The proof uses an affine selection from a colour class based on common-neighbour counts. A variance bound and two positive polynomial expansions with 260 and 168 coefficients absorb the degree errors. Lean also verifies a direct moment criterion for arbitrary disjoint independent sets.

| File | Main declarations |
|---|---|
| [Rounding](Sparse/Rounding.lean) | `rounding` on arbitrary real vectors in the unit cube, `count` for induced edges |
| [Cuts](Sparse/Cuts.lean) | `max_cut`, `defect_sharp`, `four`, `balanced_four` |
| [Affine](Sparse/Affine.lean) | `affine` gives the variance saving for an independent pair |
| [Certificates](Sparse/Certificates.lean) and [Envelope](Sparse/Envelope.lean) | `positive1`, `positive2`, `moment_half` |
| [Tensor](Sparse/Tensor.lean) | A triangle-free, 30-regular, four-chromatic graph of order 116 and independence number 40 where filling a neighbourhood from one displayed class fails |
| [Pentagon](Sparse/Pentagon.lean) | `pentagon` gives the positive-part bound on the full weight simplex |
| [Three](Sparse/Three.lean) | `near_three` combines [partition identities](Sparse/Partition.lean), [scalar bounds](Sparse/Scalar.lean), [parameterization](Sparse/Param.lean) and [averaging](Sparse/Aggregate.lean) |
| [Mean](Sparse/Mean.lean), [Variance](Sparse/Variance.lean) and [Local](Sparse/Local.lean) | Finite sums, triangle-free overlap estimate and row errors |
| [Main](Sparse/Main.lean) | `near128`, `restricted128`, `remaining` |

## What is not claimed

[The pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/862ce93ad35062e515912f8820e133ef61d8398c/FormalConjectures/ErdosProblems/128.lean) is copied as the proposition `Sparse.Upstream128`. Run `./check-upstream.sh` to check the pinned file hash and exact proposition text. The theorem `remaining` proves that this proposition is equivalent to its restriction to graphs outside both established colouring regimes whose every cut fails the quadratic test. This is a kernel proof of a reduction. The automated comparison with upstream is textual. There is no proof of the unrestricted statement here.

The two restricted declarations in [Sparse/Main.lean](Sparse/Main.lean) have the following types.

```lean
theorem near128 : Restricted (@NearRegion)
theorem restricted128 : Restricted (@Region)
```

The 116-vertex example obstructs one filling rule only. It gives no counterexample to the conjecture.

## How to verify

Run `./verify.sh` for the source checks, build and axiom audit. To run individual checks, use the commands below.

Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612` are pinned. From this directory use a Linux machine with Lean installed.

```sh
lake exe cache get
lake build
./mutate.sh
python3 verify.py
python3 verify.py --self-test --control
```

The Python checks need only the standard library. The planted failure `python3 verify.py --self-test` must exit 10 with a violation. `--self-test --polynomial` tightens the scalar target and still passes, showing slack. The checks include exact small-graph rounding, pentagon weights, representative cuts and the 116-vertex example. The Lean proofs are independent of these tests.

[Kernel replay and axiom audit](lean_gate.txt) used the external research toolkit via `./audit.sh /absolute/path/to/tools/lean_gate.py`. [The mutation](mutation.txt) changes 8 to 9 in `four` without changing the proof. Lean rejects the mismatch. The ordinary build has no dependency on that toolkit.

## Prior work (27 December 2026)

- [Razborov](https://arxiv.org/abs/2104.09406) treats fractional halves and proves several cases, including independence number at least two fifths. [EPAD jzgvaf](https://erdosproblemaday.com/submission/jzgvaf) reports a refinement. We make no originality claim for rounding.
- Erdős–Faudree–Rousseau–Schelp (EFRS, 1994) proved the three-colourable case with minimum degree $\delta > n/3$, as reported by Bispo, Mendonça and Mota. Our `near_three` replaces that minimum-degree condition with near-biregularity on the two pairs incident to a largest class.
- [Bispo, Mendonça and Mota](https://arxiv.org/abs/2612.17292) address minimum degree above a third. [Dano](https://erdosproblemaday.com/submission/0e5xnb) and [Rusakiewicz Serna](https://erdosproblemaday.com/submission/chhe6p) address Vega homomorphisms. The near-biregular theorem permits arbitrarily low minimum degree and assumes no homomorphism to a specified triangle-free graph.
- [EPAD 3gp8t7](https://erdosproblemaday.com/submission/3gp8t7) excludes pentagons as well as triangles. [mpbdze](https://erdosproblemaday.com/submission/mpbdze) and [eg6ak3](https://erdosproblemaday.com/submission/eg6ak3) include stability results near pentagon blow-ups. Fabio Italiano’s [EPAD eqg2k7, item 3](https://erdosproblemaday.com/submission/eqg2k7) reports weighted $C_5$ local stability. Our auxiliary `pentagon` theorem bounds the fractional half cost over the full weight simplex by $\max(0,1/50-\delta/20-\delta^2/18)$, where $\delta$ is the largest weight minus $1/5$.
- The [registered 1/39](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000057&version=1) and [1/40](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000132&version=1) results are unconditional upper bounds. Our restricted results use 1/50.
- [Open Math Agents R5](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R5.lean) gives a sufficient bipartite-deletion budget of 0.03n² in triangle-free graphs. At edge count 8n²/75 our quadratic criterion permits 8n²/225 internal edges, exceeding 0.03n². The comparison varies with density. [R6](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R6.lean) treats pentagon concentration in triangle-free targets.

## AI involvement

Codex assisted with the proofs and Lean 4 formalization. Claude independently reviewed the statements, rebuilt the project and checked the certificates and references. Lean 4 verifies the proofs. Python supplies separate exact arithmetic checks.

## License

[Apache-2.0](LICENSE). Copyright 2026 Nicolas Fernando Martini.
