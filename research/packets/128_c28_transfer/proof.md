# Regression scope for the half transfer

For each labelled simple graph of order 0 through 4, every denominator k from 1 through 3 and every vector of numerators between 0 and k, compare the cost to the minimum at floor mass, multiplied by k². The program performs <!-- const:tests -->23454<!-- /const --> comparisons. It also checks a witness of density <!-- const:sharp -->1/50<!-- /const --> in balanced pentagon blowups with four scales, and the two-fold cover templates. This is a finite sanity check only. The quantified results require Lean replay.

# An explicit sufficient neighborhood for each template

**Status.** The five-slice inequalities and rounding are Lean checked in `Matching.lean` and `Transfer.lean`. The construction of the slices from a near-template graph below is an author argument, pending independent review. The program checks finite template facts and rational inequalities. It cannot certify the graph argument.

Norin and Yepremyan [Sections 4–6](https://arxiv.org/abs/1311.5818) establish local stability and use an extension of Petersen by five extra vertices. Here we use their ordinary and star types with a direct calculation on induced matchings. For the independence approach and earlier explicit results see [Rusakiewicz Serna](https://github.com/jrusakie/erdos-128). We make no priority claim.

**Claim.** Let H be the pentagon or the Petersen graph, written as the graph of disjoint pairs of a five-element set in the latter case. Let m be its order. Suppose a triangle-free graph on n positive vertices has a partition into m original classes U_p, each of size within <!-- const:tol -->0.0075<!-- /const --> n of n/m. Suppose at most <!-- const:sigma -->0.00000025<!-- /const --> n² unordered edges are missing between classes adjacent in H. There is no separate restriction on other edges. Then some set of at least floor(n/2) vertices has at most n²/50 edges.

Normalize vertex counts by n and unordered edge counts by n². Use the same normalization for the sum of weights and the weighted cost. Work throughout with the original graph, including all extra edges.

## Reassigning vertices

Put τ = 0.0005, so the missing-edge budget is τ². For each vertex v let J(v) contain the labels where v sees more than τ mass of the original class. This is independent in H. Otherwise two sets of neighbors of v, in a required pair of classes, would force more than τ² missing edges by triangle-freeness.

Call v strong for p if it sees more than half of each U_q for q adjacent to p. A vertex strong for p has N_H(p) contained in J(v). Every two nonadjacent labels (also equal labels) have a common neighbor in H. Thus J(v) equals N_H(p) in this case, and the label is unique since the neighborhoods are distinct. Assign v to p. Two strong vertices assigned to nonadjacent or equal labels cannot be adjacent, because their two strict majorities in a common neighbor class intersect.

Let D consist of vertices not strong for their original label. Each such vertex misses at least 0.0925/2 mass in a required class. Counting missing edges at both ends gives |D|/n ≤ 4τ²/0.0925 < 0.000020. Only vertices of D can move. Remaining unassigned vertices are called weak. Assign each weak vertex to any ordinary p with J(v) contained in N_H(p), if one exists. On a pentagon this always works. In Petersen an independent family of pairs either consists of pairs from a triple (the neighbors of its complementary pair), or is contained in the star through one element i. Indeed for two intersecting pairs ab, ac, any pair not through a must equal bc, in which case every pair lies in abc. Place a weak vertex without an ordinary option in an exceptional class Z_i for such a star.

Let w denote mass of weak vertices assigned to ordinary labels and Y total exceptional mass (zero for a pentagon). Every final ordinary class has mass between 1/m−0.008 and 1/m+0.008. Each of the w vertices fails the majority condition for its assigned label. It therefore misses at least 0.04625−0.000020 mass of **strong** vertices in an adjacent final class, retaining those outside D. These missing edges are counted once at the weak end. Each weak vertex sees at most 0.00352 mass outside its allowed ordinary neighbors or exceptional star, including every possible neighbor in D. Indeed at most seven original labels are outside its allowed set, each contributing at most τ, and D costs at most 0.000020 more.

## Five restrictions

Take characteristic functions for the cells of each slice in `Matching.lean`. R is the union of the displayed pairs and the isolated cell. In each pair order the cells by mass a ≤ b and write t = a+b. Let L be the sum of the paired masses and y the mass in the isolated cell. For k pairs put d = (1−2y−L)/k. If 0 ≤ 2(t−d) ≤ 3a in every pair, remove (t−d)/2 mass proportionally from the smaller side of each. The new mass is 1/2. For a complete pair its doubled cost is at most (td−(a−b)²)/2 since the unthinned side is larger. Each missing edge saves at least 1/4 of its unordered cost, and each extra edge adds at most one. This is the ordered error 2 extra minus (1/2) missing used by `Slice.price`.

* Pentagon. For each i take its whole ordinary cell as isolated, and its two non-neighbor cells as one pair. Here t=L lies in [0.384,0.416], y in [0.192,0.208] and d in [0.168,0.232]. The fill condition holds. Each class occurs once isolated and twice paired. Thus Σy=1, ΣL=2 and Σ(a²+b²)=2Σy². The sum of the five doubled costs before errors is at most 1−Σ(yL+a²+b²) ≤ 1/5. Indeed the subtracted sum is half the sum of the ten squares (y+a)² and (y+b)², whose ten bases sum to four.
* Petersen. For i in the five-element set, take Z_i as isolated and the six ordinary labels avoiding i. The disjoint-pair graph there is three independent edges. Edges between Z_i and its allowed star are excluded by construction. Here L lies in [0.552,0.648], t in [0.184,0.216], y in [0,0.000020], and 0.117 ≤ d ≤ 0.150. The fill condition holds. We have ΣL=3(1−Y), Σy=Y. The summed doubled cost before errors is at most Σ L(1−2y−L)/6 ≤ 1/5−Y/15. This follows by expanding Σ(L−3/5)² ≥ 0 and using L ≥ 1/2 in the term with y.

Every required edge of H occurs in exactly one paired cell pair. For Petersen the omitted element is unique, and for the pentagon the isolated class is unique. Every extra edge inside a restriction has a weak endpoint, because strong vertices only realize ordinary template edges. Ordinary template edges inside a restriction are exactly the paired ones. Since each vertex occurs in at most three restrictions, the sum of ordered errors is at most

    6 · 0.00352 (w+Y) − (0.04625−0.000020) w / 2 ≤ Y/15.

Thus one of the five half weights has doubled cost at most 1/25. Apply `round_down` with integer mass floor(n/2) and the original vertex scale. This proves the claimed implication. No assertion here forces an arbitrary graph in Case A or B to have such a partition.

## Checks

The verifier enumerates independent type supports including the empty support, checks edge multiplicities and matching cells, prices the extreme points of each interval used for filling, and tests 201 small perturbations. For the planted fault, `--self-test` runs `--plant` in a subprocess, checks its exit status 10 and violation message, then restores the control. No search over large graphs is used.
