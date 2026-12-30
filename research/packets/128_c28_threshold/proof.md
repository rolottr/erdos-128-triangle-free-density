# Case B above Petersen minimum degree

Let G be a finite triangle-free graph on n vertices. Suppose each distinct nonadjacent pair has neighborhood union of size at most n/2 (Case B of [chelindos-eng, OMA PR 401030](https://github.com/lefttosolve2/open-math-agents/pull/401030)). If every vertex has degree strictly greater than <!-- const:threshold -->3/10<!-- /const --> of n, then G has a set of size at least n/2 with at most n²/64 edges. The threshold is sharp for this stronger conclusion. The Petersen graph itself has degree three, order ten and no independent set of five, and every five vertices span at least two edges. For the latter assertion, an induced five-set with one edge would contain an independent four-set, a full star in the disjoint-pair model. An outside pair meets exactly two of those four vertices by adjacency.

The Lean theorem is `SparseHalf.Threshold.caseB` in `Rigidity.lean`. This remains a special case of Erdős 128. For context on common-neighborhood approaches see [Razborov](https://arxiv.org/abs/2006.01937) and [Wang, Yang and Zhao](https://arxiv.org/abs/2408.05547). The proof below extends the twin approach in the accompanying 4/13 packet. We make no priority claim.

## From a pentagon to a forbidden pattern

Measure sets in units of n. A vertex of degree at least 1/2 already gives an independent half. Otherwise the neighborhood union bound applies also to equal vertices. Nonneighbors have common-neighborhood mass greater than 1/10. Without a pentagon, the complement of any neighborhood is independent, by joining the two endpoints of any contrary edge to the center by two-step walks. The empty case is immediate.

Fix a pentagon c with indices modulo five. Write Z for vertices missing all of c, and Tᵢ for vertices adjacent to cᵢ₋₁ and cᵢ₊₁. Each vertex sees at most two pentagon vertices. Summing the five nonedge union inequalities at distance two gives |Z| ≥ Σ d(cᵢ) − 3/2 > 0. For z in Z let Yᵢ(z) be its neighbors in Tᵢ. Each intersection N(z) ∩ N(cᵢ) has mass greater than d(z) − 1/5. Three consecutive intersections total at most d(z) + |Yᵢ(z)|, with i the center. Thus |Yᵢ(z)| > 2d(z) − 3/5 > 0. All five intersections sum to at most twice d(z) minus the mass of its neighbors outside the T classes. This last mass is less than 1 − 3d(z) < 1/10.

If nonadjacent z,z′ in Z are distinguished by a vertex adjacent to z alone, the common neighbors of that vertex with z′ include a vertex x in some Yᵢ(z′) missing z. The common neighbors of x and z likewise include y in some Yⱼ(z) missing z′. Adjacent double classes have consecutive indices. Rotating the cycle and if necessary interchanging the roles produces the following forbidden configuration. Number the cycle 0 through 4 and its two dark nonadjacent vertices 5 and 6. There are vertices with incidence masks 50 (indices 1,4,5) and 69 (indices 0,2,6).

## The integer certificate

A profile is the mask of the anchors seen by a vertex. There are <!-- const:profiles -->44<!-- /const --> masks respecting the pentagon. A branch [m,L,R] tests the presence of m, taking L if absent, R if present. At each of the <!-- const:leaves -->31<!-- /const --> leaves [a,b,t], take the following integer combination.

* Each entry aᵢ adds that many copies of the degree of anchor i.
* Each [i,j,k] in b subtracts k times the neighborhood union of anchors i and j, which are nonadjacent.
* Each [f,u,js] in t chooses a vertex of present profile f, adds u copies of its degree and subtracts k copies of its neighborhood union with j for [j,k] in js. Each such anchor j is absent from f.

If D degrees and U unions are used, the combination is strictly greater than (3D−5U)/10 since D is positive. For a vertex of profile s, its adjacency to a chosen witness f is zero whenever s and f intersect. Otherwise allow either zero or one and maximize the term. The verifier checks the resulting contribution is at most (3D−5U)/10 on every remaining profile. Summing against profile masses gives a contradiction. Integer equality in a column is harmless. The Lean proof uses equivalent nonnegative scores after complementing unions. A witness degree paired with a subtracted union contributes at most the indicator that j is absent from s or f misses s, after adding one. HiGHS was used to discover coefficients. No solver or floating-point correctness assumption enters the proof. The injected fault decreases the first leaf's allowed score by one.

The tree also applies if every directed difference of two nonadjacent neighborhoods has size strictly below one fifth. Pair each subtracted union with one copy of the degree of one of its endpoints. This leaves minus one directed difference. The verifier checks the existence of such a pairing with at least one degree left over. Each witness union can be paired with the witness degree. Under these replacements the score arithmetic is unchanged. For example, subtracting a union and adding a degree contributes strictly more than 3/10 − 1/2 = −1/5. The Lean rules use this paired version. In the first part of the proof the five directed differences total less than one, giving |Z| > 0. Each intersection with N(z) still has mass greater than d(z) − 1/5.

## Extraction

Consequently nonadjacent members of Z are twins. Adjacent z,z′ in Z are also impossible. Choose yᵢ in Yᵢ(z) for each i and substitute y₁,y₄ into the pentagon at indices 1 and 4. Both y₀ and z′ miss this cycle and are nonadjacent, yet disagree on c₁.

For each i, replace just cᵢ by yᵢ. A vertex wᵢ missing this new pentagon must see cᵢ, since otherwise it is a twin of z and sees yᵢ. It misses all other c's. The twin lemma forces two further sets of edges.

* If w₀ missed y₃ it would miss the pentagon (c₄,y₀,c₁,c₂,y₃), as does y₄. They disagree on c₃. Reflection and rotation give all edges from wᵢ to yᵢ₊₂ and yᵢ₋₂.
* If w₂ missed w₀ it would miss (c₀,y₁,z,y₃,w₀), as does c₃. They disagree on c₄. Rotate to obtain the inner pentagon.

These edges give the 16-site Clebsch copy. The finite cover in `Dark.lean` checks that any independent support in the copy misses one of 22 listed pentagons. Hence every vertex is a twin of a copy vertex. In `Balance.lean`, 40 weighted union inequalities around a chosen class of mass w give 114 + 96w ≤ 120, so each class has mass 1/16. Eight sites inducing a matching give the required half.

For the directed-difference extension alone, equal class sizes need not follow. Instead, translate the 11 rows of `Directed.paired` in the parity matching direction. The total row weight is 28. Each endpoint of a chosen matching edge has coefficient 14 and all other sites have coefficient 4. Thus its endpoint masses sum to at most (28/5 − 4)/10 = 4/25. Take a floor half in the heavier parity side. For the degrees of its induced graph, summing the endpoint cap over edges gives Σd² ≤ (4n/25)e. Nonnegativity of Σ(d−2n/25)² then gives e ≤ n²/50. Lean checks the extension as `SparseHalf.Threshold.directed`.

The packet verifier checks the integer tree. The Lean modules check the graph implications independently, with all coefficients present as closed Lean terms.

## Trading degree for smaller differences

The threshold certificate also proves `SparseHalf.Threshold.tradeoff`. Suppose the minimum degree is δn, and for every nonedge, including the diagonal, the normalized directed difference g satisfies

    5g < 1 and 4g + 1 < 6δ.

Then some floor half has at most n²/50 edges. For instance, δ = 29/100 permits all g strictly below 37/200. Put t = max(0, 3/10 − δ). A degree contributes at least 3/10 − t. A directed difference is strictly less than 1/5 − 3t/2. If a leaf originally uses D degrees and U subtracted unions, pairing converts them to D−U degrees and U subtracted differences. Both verifiers check U > 0 and 2(D−U) ≤ 3U, so the score remains strictly above the forbidden threshold.

The same trade preserves the pentagon argument. The common-neighbor bound exceeds 1/10 + t/2. At a dark vertex z of normalized degree d, each double class Y has mass greater than 2d − 3(1/5 − 3t/2) ≥ 5t/2. The total mass of neighbors outside double classes is less than 5(1/5 − 3t/2) − 3d ≤ 1/10 − 9t/2. The remaining extraction uses only those comparisons and the strict one-fifth cap. In the formal proof the slack is measured in units of 1/(10n).
