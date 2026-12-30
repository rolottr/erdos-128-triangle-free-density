# Rigidity in Case B above minimum degree 4n/13

**Status.** Author proof with a small deterministic verification of finite facts, pending independent review. This is a special case. It does not settle the sparse-half conjecture. The proof below does not depend on a numerical SDP.

**Claim.** Let G be a nonempty finite triangle-free graph. Suppose every two distinct nonadjacent vertices have neighborhood union of size at most n/2 (Case B), and the minimum degree divided by n is strictly above <!-- const:threshold -->4/13<!-- /const -->. Then G is bipartite or a balanced blowup of the Clebsch graph. In particular it has an induced subgraph on at least floor(n/2) vertices with at most n²/64 edges.

**Context.** The split is from [chelindos-eng, OMA PR 401030](https://github.com/lefttosolve2/open-math-agents/pull/401030). For related codegree estimates under regularity see [Razborov](https://people.cs.uchicago.edu/~razborov/files/tfsr.pdf). For sparse halves on graphs already mapping to Clebsch see [Reznikov](https://hexagonmath.org/pdf/2612.03191v1). The argument here aims to force the model from the union and minimum-degree conditions. No priority claim is intended.

## Normalization and existence of a pentagon

Give each vertex mass 16/n. Write d(v) for neighborhood mass. Set ε = 5 − min d(v), so ε < 1/13. Distinct nonneighbors have common-neighborhood mass at least 2 − 2ε. If there is no pentagon, fix a vertex x. No edge uv can be disjoint from N(x) on both ends. Otherwise x and u have a common neighbor a, and x and v have a common neighbor b. Triangle-freeness makes a,b distinct, giving a pentagon x,a,u,v,b. Thus N(x) and its complement are independent. In this case the larger side suffices.

## A twin lemma for every pentagon

Take any pentagon with vertices c_i, indices modulo five. Let T_i see precisely c_{i−1},c_{i+1} among these vertices, let U_i see precisely c_i and let Z see none of them. These classes partition G since an independent set on a pentagon has size at most two. We use absolute-value signs for masses. Each T_i has mass at least 2 − 2ε by the common-neighbor bound. Counting incidences gives

    |Z| = 16 − Σ d(c_i) + Σ |T_i| ≥ Σ d(c_i) − 24 ≥ 1 − 5ε.

The middle inequality follows by adding the five nonedge union inequalities, which give 2Σ d(c_i) − Σ |T_i| ≤ 40.

Fix z in Z and put d(z)=5+d. Write Y_i=N(z)∩T_i, X_i=T_i∖Y_i, and let b be the mass of N(z) outside the T classes. Put b₀=|N(z)∩Z|, b₁=b−b₀. Each intersection N(z)∩N(c_i) has mass at least 2+d−ε. Summing the five bounds counts a double neighbor twice and a single neighbor once, giving

    2b₀ + b₁ ≤ 5ε − 3d ≤ 8ε.

In particular ε ≥ 0, b ≤ 8ε, b₀ ≤ 4ε. For each i the other four T labels can be partitioned into two pairs, each pair seeing one common cycle vertex. The corresponding two intersection bounds give Σ_{j≠i}|Y_j| ≥ 4+2d−2ε−b₁. For the reverse estimate on Y_i take three cycle vertices so that their six neighboring T labels cover every label once and i twice. The sum of their three intersections with N(z) is at most 5+d+|Y_i|. Consequently

    |Y_i|+b ≤ 1−d+2ε+b₁ ≤ 1+11ε < 2−2ε,
    |Y_i| ≥ 1+2d−3ε ≥ 1−5ε > 8ε.

We show all of Z are twins, meaning equality of their open neighborhoods. First take distinct nonadjacent z,z' in Z, using primes for the quantities at z'. If x∈Y'_i∖Y_i, then x is nonadjacent to z. Among the Y classes, x can meet only Y_{i−1} and Y_{i+1}, since all other labels share a cycle neighbor with it. It misses all Y' classes by triangle-freeness. It must meet both Y_{i−1} and Y_{i+1} by the bound on one class plus b. Thus Y_j∖Y'_j is nonempty for both adjacent indices j. Repeat with z and z' interchanged. Every two steps advance by two indices with the original orientation, which reaches all five indices.

Put C=Σ|Y_i∩Y'_i|. Summing the five lower bounds on the common neighborhoods of z and x_i gives

    5(2−2ε) ≤ 2(5+d−b−C) + 5b.

Hence twice the common mass of z and z' is at most 2C+2b ≤ 2d+5b+10ε ≤ 35ε−13d ≤ 48ε. This contradicts 4−4ε > 48ε. Interchanging z,z' proves equality of all Y classes. Their neighborhoods can now differ by at most b or b' on either side. A distinguishing vertex adjacent to one but not the other would have common mass at least 2−2ε with the other, entirely outside the first neighborhood. This is impossible. Finally any two adjacent members of Z have a third member of Z adjacent to neither since |Z| > 8ε ≥ 2·4ε. They would be twins via this third vertex, impossible for an adjacent pair. This proves the twin lemma.

## Extracting a Clebsch copy

The following applications of the twin lemma use different pentagons. Keep the unprimed labels above.

1. For each i replace both c_{i−1} and c_{i+1} by arbitrary members of Y_{i−1} and Y_{i+1}. These new vertices are nonadjacent because of z. Their cycle incidences give a pentagon. All Y_i see none of this new pentagon, so Y_i is a twin class in the sense that all its vertices are twins. Each member of X_i must meet both Y_{i±1} by the same one-class bound as before, and therefore sees both classes completely.
2. Replace just c_i by a member of Y_i. Every old Z vertex sees that member by the twin lemma. The vertices seeing none of this new cycle form a set W_i inside U_i of mass at least 1−5ε, consisting of twins. They miss Y_i and both Y_{i±1}. They also miss z since |W_i| > b. Their required common mass with z forces them to see both Y_{i±2} completely. These five W classes are pairwise disjoint.
3. W_i and W_{i+1} share a Y neighbor, so there is no edge between them. For u∈W_i, v∈W_{i+2}, a common neighbor must avoid four of the five Y classes by triangle-freeness. If it did not see z it would violate the bound on one class plus b (it is not z). Thus every common neighbor lies in N(z), and none lies in Y because the Y labels meeting u and v are disjoint. The common mass is at most b < 2−2ε, forcing adjacency.

Use c_i as X representatives, one vertex of each Y_i and W_i, and z. The resulting 16-site graph has exactly the following edges, with indices modulo five.

* X_i to X_{i±1}, Y_{i±1}, W_i.
* Y_i to z and W_{i±2}, in addition to the X edges.
* W_i to W_{i±2}, in addition to the preceding edges.

This is the Clebsch graph. For example, label z by the empty set, Y_i by the four-set missing i, X_i by the pair {i−1,i+1} and W_i by the pair {i−2,i+2}. Adjacency means symmetric difference of size four.

## Extending and balancing the copy

The neighbors in the copy of any vertex form an independent subset. The attached verifier checks all <!-- const:profiles -->393<!-- /const --> independent subsets, including the empty one. Each avoids some pentagon in the copy, and every such pentagon has a unique copy vertex seeing none of it. By the twin lemma the given vertex is a twin of this copy vertex. Distinct copy vertices have distinct neighborhoods by the verified degree and common-neighbor counts. Thus the whole graph is a blowup.

Let w_i be the 16 class masses, summing to 16. Each nonedge union in the copy has eight sites, and each site occurs equally often in these unions. Indeed among the 80 unordered distinct nonedges, those incident to at least one of the five neighbors of a fixed site number 5·10−10=40, since these neighbors are independent. Hence the average union mass is eight and all union inequalities are equalities.

Fix a site i and sum the ten union equalities involving it. Every neighboring class is counted ten times, its own class zero times, and every other class three times since nonneighbors have two common neighbors in the copy. Thus 7d(i)−3w_i=32. With A the integer adjacency matrix of the copy, this says A(w−1)=(3/7)(w−1). A monic integer characteristic polynomial cannot have a nonintegral rational root, so w=1. Finally X₀,X₂,Y₀,Y₂,Y₃,Y₄,W₃,W₄ give a half containing <!-- const:edges -->4<!-- /const --> template edges, hence n²/64 actual edges.

## Verification scope

The program enumerates all 2¹⁶ supports without symmetry pruning and all five-site subsets. A 2-regular simple graph on five vertices is a pentagon. It records a digest of a cycle and dark-site witness for each independent support, checks degrees, codegrees, the half, and strict endpoint arithmetic. The direction-aware planted control tightens the edge cap from four to three. The graph-theoretic deductions above require separate review.
