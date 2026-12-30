# Exact All-$n$ Case B High-Density Exclusion (`625 |E(G)| <= 99 n^2`) via Order-6 Flag Algebra SOS

**Status.** Gate-0 deterministic exact-Fraction certificate (zero floating-point pass/fail arithmetic; pure Python 3.9+ standard library verifier; zero $O(1/n)$ overlap error for all finite $n \ge 1$). This is a partial reduction closing the high-density regime of Case B (`H1`) for Erdős Problem #128; it does not settle unrestricted Erdős Problem #128.

## Theorem Statement

Let $G$ be any finite triangle-free graph on $n \ge 1$ vertices satisfying:

1. **Case B:** for every pair of distinct non-adjacent vertices $u, v \in V(G)$,
   $$2\,|N(u) \cup N(v)| \le n,$$
2. **Erdős #128 half-density hypothesis:** for every subset $V' \subseteq V(G)$ with $2|V'| + 1 \ge n$ (i.e., $|V'| \ge \lfloor n/2 \rfloor$),
   $$50\,|E(G[V'])| > n^2.$$

Then
$$|E(G)| \le \text{<!-- const:bound_frac -->99/625<!-- /const -->}\,n^2 = \text{<!-- const:bound_decimal -->0.1584<!-- /const -->}\,n^2,$$
i.e. <!-- const:bound_den -->625<!-- /const --> $\cdot |E(G)| \le$ <!-- const:bound_num -->99<!-- /const --> $\cdot n^2$ (equivalently $625\,|E(G)| \le 99\,n^2$, strictly improving the [chelindos-eng, OMA PR #401030](https://github.com/lefttosolve2/open-math-agents/pull/401030) Order-6 Case B bound $1000\,|E(G)| \le 171\,n^2$ by $0.0126\,n^2$).

*(Note: A companion exact-Fraction Order-7 certificate `cert_caseB_n7_1563_10000.json` on all 107 canonical triangle-free graphs on 7 vertices further tightens the pure-polynomial Case B cap to $10000\,|E(G)| \le 1563\,n^2$, within $5 \times 10^{-5}$ of the Clebsch density $5/32 = 0.15625$.)*

## Proof Architecture (Zero $O(1/n)$ Error for All Finite $n \ge 1$)

### 1. Exact Fractional Half-Set Transfer (No Parity Loss)
For any $w \in [0, 1]^V$ with $\sum_{v \in V} w_v \ge n/2$, reduce coordinates to reach $\sum_{v} w_v = n/2$ (non-increasing $q(w) = \sum_{\{x,y\} \in E(G)} w_x w_y$). Whenever two distinct vertices $u, v$ satisfy $0 < w_u, w_v < 1$, moving $(w_u, w_v) \mapsto (w_u + t, w_v - t)$ changes $q(w)$ by $t(a_u - a_v) - \mathbf{1}_{u \sim v}\, t^2$, which is concave in $t$; hence its minimum on $[-\min(w_u, 1-w_v), \min(1-w_u, w_v)]$ is attained at an endpoint. Iterating leaves at most one fractional coordinate $v^*$ with $w_{v^*} < 1$, so $S = \{v : w_v = 1\}$ satisfies $|S| > n/2 - 1$, hence $|S| \ge \lfloor n/2 \rfloor$ for both parities of $n$, and
$$\frac{1}{n^2} q(w) \ge \frac{|E(G[S])|}{n^2} > \frac{1}{50}.$$

### 2. Exact With-Replacement 6-Tuple Pullbacks
Sample $z : \mathrm{Fin}\,6 \to V(G)$ uniformly with replacement from $V(G)^6$. Because $G$ is irreflexive and triangle-free, every pullback $G.\mathrm{comap}(z)$ is a triangle-free graph on $\mathrm{Fin}\,6$, hence isomorphic to one of the <!-- const:basis_count -->38<!-- /const --> canonical unlabeled triangle-free graphs $\mathcal{H}_6$ (OEIS `A006785(6)`). Using $e(H)=|E(H)|/30$ on this basis and writing $p_H = \Pr_{z \in V^6}[G.\mathrm{comap}(z) \cong H]$ ($p_H \ge 0$, $\sum_{H \in \mathcal{H}_6} p_H = 1$):

- **Exact edge density:** $\mathbb{E}_{z \in V^6}[|E(G.\mathrm{comap}(z))|/30] = |E(G)| / n^2 = \sum_{H \in \mathcal{H}_6} p_H \, e(H)$.
- **Exact degree cap (`D1`):** By Razborov / `@iskamag` R2, every independent set has size $< 2n/5$, so $\deg(u)/n \le 2/5$ for all $u \in V$.
- **Exact Case B union cap (`Bsize`):** For every non-adjacent pair $(u, v) \in V^2$ (including $u = v$, since $\deg(u)/n \le 2/5 < 1/2$), $|N(u) \cup N(v)|/n \le 1/2$.
- **Exact fractional half-set polynomials at $\beta = 1/50$:**
  - `P1(u)` (order 5): weight $1$ on $N(u)$ and $\alpha_u = \frac{1/2 - d_u}{1 - d_u}$ on $V \setminus N(u)$, cleared by $(1 - d_u)^2 > 0$.
  - `Psi1(u)` (order 3): uniform weight $\frac{1}{2(1 - d_u)}$ on $V \setminus N(u)$, yielding $e(V \setminus N(u)) - \frac{2}{25}(1 - d_u)^2 > 0$.
  - `PsiB(u, v)` (order 4, $u \not\sim v$): uniform weight $\frac{1}{2(1 - s)}$ on $R = V \setminus (N(u) \cup N(v))$ ($1 - s \ge 1/2$), yielding $e(R) - \frac{2}{25}(1 - s)^2 > 0$.
  - `PhiB(u, v)` (order 6, $u \not\sim v$): weight $1$ on $U = N(u) \cup N(v)$ and $\frac{1/2 - s}{1 - s}$ on $R$, cleared by $(1 - s)^2 > 0$.
- **Exact with-replacement SOS nonnegativity:** For every root tuple $\sigma \in V^r$, summing over two independent tuples $x, y \in V^{m-r}$ yields $\left(\sum_{x} f(\sigma, x)\right)^2 \ge 0$ with zero diagonal overlap error for every finite $n \ge 1$.

### 3. Exact Certificate Verification
The certificate `cert_caseB_n6_396_2500.json` uses <!-- const:active_lin -->8<!-- /const --> active nonnegative linear combinations and <!-- const:active_psd -->18<!-- /const --> active exact-integer factored PSD blocks (total rank <!-- const:total_rank -->37<!-- /const -->). Pure-stdlib exact `Fraction` evaluation in `verify.py` confirms:

1. **Basis-wide strict inequality:** For all <!-- const:basis_count -->38<!-- /const --> canonical triangle-free basis graphs $H \in \mathcal{H}_6$,
   $$\text{<!-- const:bound_frac -->99/625<!-- /const -->} - e(H) - \sum_i \lambda_i L_i(H) - \sum_b \langle Q_b, M_b(H) \rangle \ge \text{<!-- const:min_slack_exact -->738649381/50000000000000<!-- /const -->} \approx \text{<!-- const:min_slack_float -->1.4773e-05<!-- /const -->} > 0.$$
2. **Independent Petersen soundness cross-check:** On the exact with-replacement distribution $p(\text{Petersen})$ (computed over all $\binom{15}{6} = 5005$ multisets), $e(\text{Petersen}) = 3/20$ and every active linear term and PSD quadratic form evaluates to $\ge 0$.
3. **Direction-aware `--self-test`:** Tightening the claimed bound downward from `99/625` (`0.1584`) to `79/500` (`0.1580`) fails with exit code `10` and `VIOLATION:`; restoring `99/625` prints `CONTROL_OK`.
