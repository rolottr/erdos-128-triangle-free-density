# Exact All-$n$ Order-7 Case B Flag Algebra SOS Certificate: $10000 |E(G)| \le 1563 n^2$

## 1. Theorem Statement (Exact All-$n$, Zero $O(1/n)$ Error)

Let $G = (V, E)$ be **any** finite triangle-free simple graph on $n = |V| \ge 1$ vertices satisfying:

1. **Case B:** For every non-adjacent pair $u, v \in V$ (including $u = v$), $|N(u) \cup N(v)| \le n / 2$.
2. **Erdős #128 Half-Density Hypothesis:** For every subset $V' \subseteq V$ with $2|V'| + 1 \ge n$ (equivalently $|V'| \ge \lfloor n/2 \rfloor$),
   $$50\,|E(G[V'])| > n^2.$$

Then $G$ satisfies the exact finite-$n$ edge-density cap
$$<!-- const:bound_den -->10000<!-- /const -->\,|E(G)| \le <!-- const:bound_num -->1563<!-- /const -->\,n^2 \quad \left(\frac{|E(G)|}{n^2} \le <!-- const:bound_frac -->1563/10000<!-- /const --> = <!-- const:bound_decimal -->0.1563<!-- /const -->\right).$$

This uses <!-- const:active_psd -->13<!-- /const --> positive semidefinite blocks of total rank <!-- const:total_rank -->31<!-- /const -->, with no linear terms.
The cap improves the Case B bound $171/1000$ in [chelindos-eng, PR #401030](https://github.com/lefttosolve2/open-math-agents/pull/401030) and the [order-six packet](../128_c28_caseB_sos/proof.md) bound $99/625$.
The Clebsch graph has density $5/32$ and satisfies the three weakened, non-strict inequalities used by the certificate. It has a sparse half, so it does not satisfy the counterexample hypothesis.

## 2. Exact With-Replacement Pullback Proof Architecture

### 2.1 Exact Fractional Half-Set Inequality (All Finite $n \ge 1$)

By pair transfer ([SparseHalf.all_weights_expensive](../../../Sparse/Campaign28/Independent.lean)), the discrete hypothesis $50\,|E(G[V'])| > n^2$ for all $|V'| \ge \lfloor n/2 \rfloor$ implies that for every fractional weight vector $w : V \to [0, 1]$ with $\sum_{x \in V} w(x) = n/2$,
$$25 \sum_{x, y \in V} \mathbf{1}_{x \sim y}\, w(x) w(y) > n^2.$$

The following inputs are proved together in [SparseHalf.sos_inputs](../../../Sparse/Campaign28/Residual.lean). Repeated roots are allowed. The verifier checks the finite coefficient inequalities. The averaging argument below is separate from the Lean proofs.

1. **Degree bound D1.** By the [independence criterion](../../../Sparse/Campaign28/Independent.lean) of [Razborov](https://arxiv.org/abs/2104.09406), an independent set of size at least $2n/5$ would give a sparse half. Since every neighborhood is independent, its size is strictly below $2n/5$. Hence for each $u$:
   $$W_{D_1}(u) := \frac{1}{5n} \sum_{x \in V} \bigl(2 - 5\,\mathbf{1}_{u \sim x}\bigr) = \frac{2n - 5|N(u)|}{5n} \ge 0.$$
2. **Case B union bound `B_size`:** For every non-adjacent pair $u \not\sim v$ (including $u = v$, since $|N(u)| < 2n/5 < n/2$):
   $$W_{B}(u, v) := \frac{1}{2n} \sum_{x \in V} \bigl(1 - 2\,\mathbf{1}_{x \in N(u) \cup N(v)}\bigr) = \frac{n - 2|N(u) \cup N(v)|}{2n} \ge 0.$$
3. **Complement density `PsiB` on $R(u, v) := V \setminus (N(u) \cup N(v))$:** For every non-adjacent $u \not\sim v$ (including $u = v$), Case B gives $|R(u, v)| \ge n/2$, so $w = \frac{n}{2|R(u,v)|}\mathbf{1}_{R(u,v)} \in [0, 1]^V$ has total weight $n/2$. Substituting $w$ into the fractional half-set inequality gives
   $$25 \left(\frac{n}{2|R(u,v)|}\right)^2 \sum_{x, y \in R(u,v)} \mathbf{1}_{x \sim y} > n^2 \iff W_{\Psi_B}(u, v) := \frac{1}{50 n^2} \sum_{x, y \in R(u,v)} \bigl(25\,\mathbf{1}_{x \sim y} - 4\bigr) > 0.$$
   Crucially, because $G$ is loopless ($\mathbf{1}_{x \sim x} = 0$), the diagonal $x = y \in R(u, v)$ contributes $-4$ in both the with-replacement tuple pullback and the exact algebraic sum above — **zero $O(1/n)$ discrepancy**.

### 2.2 With-Replacement Pullback Over $V^7$

For every $z \in V^7$, the pullback graph $H_z := G.\mathrm{comap}\,z$ on $\mathrm{Fin}\,7$ is a loopless triangle-free simple graph, hence isomorphic to one of the <!-- const:basis_count -->107<!-- /const --> canonical unlabeled triangle-free graphs on $7$ vertices ($\mathrm{OEIS\ A006785}(7) = 107$).

For each of the <!-- const:active_psd -->13<!-- /const --> active PSD blocks $\mathcal{B}$ (5 unweighted Flag Algebra SOS blocks, 2 `D1`-weighted SOS blocks, 3 `B_size`-weighted SOS blocks, and 3 `PsiB`-weighted SOS blocks; total rank <!-- const:total_rank -->31<!-- /const -->), averaging over all $z \in V^7$ independently with replacement factors over the independent coordinates outside the labeled root $\sigma$:
$$\frac{1}{n^7} \sum_{z \in V^7} \mathcal{B}(H_z) = \frac{1}{n^{|\sigma|}} \sum_{r \in V^{|\sigma|}} \mathbf{1}_{G[r] \cong \sigma} \cdot W_{\mathcal{B}}(r) \cdot \sum_{j} \left(\frac{1}{n^k} \sum_{a \in V^k} \langle v_j, \mathbf{f}_\sigma(r; a) \rangle\right)^2 \ge 0.$$
Writing $e(H)=|E(H)|/42$ for the normalized cost of a seven-vertex graph, the edge-density expectation satisfies $\frac{1}{n^7} \sum_{z \in V^7} e(H_z) = \frac{|E(G)|}{n^2}$ identically for all $n \ge 1$.

---

## 3. Exact Verification & Gate-0 Audit

The pure-stdlib verifier [`verify.py`](verify.py) reads [`cert_caseB_n7_1563_10000.json`](cert_caseB_n7_1563_10000.json) and proves using exact `int`/`Fraction` arithmetic only (zero floating-point pass/fail logic) that for **every** one of the <!-- const:basis_count -->107<!-- /const --> canonical triangle-free graphs $H$ on $\mathrm{Fin}\,7$:
$$<!-- const:bound_frac -->1563/10000<!-- /const --> - e(H) - \sum_{\mathcal{B}=1}^{<!-- const:active_psd -->13<!-- /const -->} \mathcal{B}(H) \ge <!-- const:min_slack_exact -->5223147021/437500000000000<!-- /const --> \approx +<!-- const:min_slack_float -->1.1939e-05<!-- /const --> > 0.$$

Averaging this pointwise non-negative identity over all $n^7$ pullbacks $z \in V^7$ immediately proves $10000\,|E(G)| \le 1563\,n^2$ for **all finite $n \ge 1$**.

### Soundness Cross-Checks
- **Petersen ($n = 10, |E| = 15, e = 3/20 = 0.15000$):** verified exact integer satisfaction of triangle-freeness, `D1`, `B_size` ($\min(n - 2|B|) = 0$), and `PsiB` ($\min \Psi_B = 0$) including the $u = v$ diagonal.
- **Clebsch ($n = 16, |E| = 40, e = 5/32 = 0.15625$):** verified exact integer satisfaction of triangle-freeness, `D1`, `B_size` ($\min(n - 2|B|) = 0$), and `PsiB` ($\min \Psi_B = 44 > 0$) including the $u = v$ diagonal.
- **Direction-aware `--self-test`:** tightening the bound downward to exact Clebsch density $5/32 = 0.15625$ triggers `VIOLATION:` on $104/107$ basis graphs with exit code `10`; restoring `1563/10000` passes all $107/107$ graphs with `CONTROL_OK`.
