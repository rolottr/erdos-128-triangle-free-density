# Two residual examples and a weighted deletion inequality

The two examples satisfy the structural hypotheses in `SparseHalf.Residual` and have cheap halves. Thus one cannot prove the hypotheses mutually inconsistent. They are obstructions to that strategy. They satisfy Erdős 128.

## Exact examples

Use the graph on integers modulo n with edges in both directions for each listed difference. The program checks that all neighborhoods are independent, every distinct nonadjacent pair has a common neighbor, every second neighborhood spans an edge and every tested neighborhood union or complement S with 2|S| ≥ n satisfies 50e(S) > 4|S|². The diagonal pair is included, as are adjacent pairs. It also checks the remaining degree, density and difference inequalities. In both graphs deleting at most n/10000 vertices removes none. A pentagon coloring would give an independent set of at least two fifths by taking the largest preimage of a nonadjacent pair, contradicting the computed independence number.

* For Case A use n = 11 with differences 1 and 3. The maximum union at a nonedge has size seven. A minimum floor half is {0,2,4,6,8} with <!-- const:first -->1<!-- /const --> edge. The least margin 50e(S) − 4|S|² among the pair tests is six.
* For Case B use n = 20 with differences 2, 5 and 6. The maximum nonedge union has size ten. Use residues 0 and 1 modulo four for a minimum half with <!-- const:second -->5<!-- /const --> edges. The minimum pair margin is fifty. Both 1 and 13 miss every vertex of the pentagon 0,2,4,9,14. They are nonadjacent and have different neighborhoods. In particular the dark twin theorem does not extend to equality at degree 3n/10.

The script computes the minimum in each graph by enumerating every floor half containing 0. Translation sends some member of every such sized set to 0. The planted fault asks for the first witness to have no edges.

## The sparse end of the range

The Lean modules `Thin` and `Transfer` prove the desired half bound for all triangle-free graphs with e/n² at most <!-- const:cutoff -->37/400<!-- /const --> for n positive, and also cover the empty graph. A [public repository by van Diest](https://github.com/matthewvandiest89-web/erdos128-0p1956) reports a higher sparse cutoff. We give an elementary step for arbitrary vertex weights.

Write w for weights in [0,1], m for their sum, d for the vector Aw, and K for wᵀAw ≤ cm². Put E = A(wd), using coordinatewise multiplication inside the parentheses. There is a vertex i with

    2Eᵢ ≥ K + 2dᵢ² − amdᵢ − (1−a)cm²

for m positive and a ≤ 1. Multiply by wᵢ and sum, using ΣwᵢEᵢ = Σwᵢdᵢ². Delete a fraction p of the weight of each neighbor of i, choosing p = 1 for dᵢ ≤ sm and p = sm/dᵢ otherwise, with s = 159/1000. Independence of the neighborhood makes the new ordered cost exactly K − 2pEᵢ. The remaining mass is at least (1−s)m.

For each of the four rows in the script the new cost is at most b(m−pdᵢ)². With x = dᵢ/m the sufficient quadratics for the two branches are respectively

    (2+b)x² − (a+2b)x + b − (1−a)c ≥ 0,
    2sx² − (sa+c−b(1−s)²)x + sac ≥ 0.

The script checks their discriminants with exact rationals. Lean separately proves sufficiency, verifies the same constants and iterates. Starting from all weights one, the four rows take ordered density 0.185 to at most 0.16 and leave mass at least (841/1000)⁴ n ≥ n/2. Uniform rescaling then gives ordered cost at most n²/25. Pair transfer rounds this to a floor half.
