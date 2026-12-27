# Sparse halves from cuts and degree variance

An edge always counts once. Write \(n\) for the order, \(m\) for the number of edges and \(F(x)\) for the sum of \(x_i x_j\) over edges. Our target coefficient is <!-- const:target -->1/50<!-- /const -->. Lean's bilinear form satisfies \(B(x,x)=2F(x)\).

## A cut criterion

For any cut with \(C\) crossing edges, the following condition suffices in any finite simple graph.

\[
4n^2 C\ge25m^2.
\]

To see this, move mass between two strictly fractional vertices in the direction of smaller current neighbour sum until one becomes integral. The change in cost is the nonpositive first-order term minus the product of the squared step and the adjacency indicator. Thus the number of fractional vertices decreases. Drop the last fraction, if present. The resulting set has size the floor of the total mass and costs no more. For integer mass this identifies the two minima, since every set gives a feasible indicator. The handshaking lemma identifies the indicator cost with the edge count of the induced graph.

For \(n>0\), let the larger shore have size \(L\), let \(k=n/(2L)\) and let \(x\) be \(k\) times its indicator. Both \(x\) and \(1-x\) have mass \(n/2\). Edge by edge,
\[
(2-k)F(x)+kF(1-x)=km-k^2 C.
\]
If every half fails, the right side exceeds \(n^2/25\). Multiplying by \(4C\) and completing the square proves the strict reverse of our cut criterion when \(C>0\). For \(C=0\) failure forces \(m>0\). At order zero the empty set works.

For a labelling by four colours let \(D\) count monochromatic edges. Across the three cuts formed by pairing the colours, each nonmonochromatic edge crosses exactly twice. Summation gives a sufficient condition
\[
8n^2(m-D)\ge75m^2.
\]
For a proper four-colouring this gives \(75m\le 8n^2\). When all classes have equal size each cut has \(k=1\), giving the stronger threshold \(25m\le3n^2\). The formal balanced hypothesis says that all three displayed cuts bisect the vertices.

## An independent pair and its moments

Take disjoint independent sets \(S,T\), with \(S\) nonempty. Put \(a=|S|/n\), \(u=1/2-|T|/n\). For a uniform vertex of \(S\), let \(P\) be its number of neighbours in \(T\) divided by \(n\), with mean \(m_1\) and variance \(w\). Select all of \(T\) and use rates \((u-k(P-m_1))/a\) on \(S\). They lie in the unit interval when
\[
k\ge0,\qquad k(1/2-u-m_1)\le u,\qquad u+km_1\le a.
\]
The normalized cost is exactly \(u m_1-kw\). This is the content of `Sparse.affine` in unnormalized units. For a root in a triangle-free graph, its neighbourhood is a possible \(T\), and the degrees into it are codegrees.

Here is the quantitative certificate in `Sparse.moment_half`. The two nonnegative parameters \(z,y\) in `Envelope` define nominal values \(r,l,e,h,v\) by clearing denominators. With \(a_0=(5+9z)/(15+22z)\), \(b=1-a_0\), \(L=1/(50a_0(1/2-a_0))\), \(q_{\rm off}=a_0(1-2L+(1+z)^2/[25(5+9z)(5+4z)])y/(1+y)\), these are
\[
l=1/2-bL-q_{\rm off},\quad r=a_0-l,\quad e=b/4,\quad
h=bL^2+2Lq_{\rm off}+q_{\rm off}^2/(1-2a_0),\quad
v=8a_0(1-2a_0)[L(L+q_{\rm off}/a_0)]^2/(25a_0 b-2).
\]
The Lean definitions use the cleared equations directly. For \(c=\) <!-- const:core -->39/2000<!-- /const --> the two strict inequalities are
\[
h(lh-c)<rv,\qquad e(lh-c)<lv .
\]
After clearing positive denominators the expansions have <!-- const:first -->260<!-- /const --> and <!-- const:second -->168<!-- /const --> positive coefficients. Lean checks the identities by ring normalization. Python independently recovers coefficients by Newton interpolation.

Write \(\epsilon=\) <!-- const:tolerance -->1/15000<!-- /const -->. Require \(r,l\ge\epsilon\), \(h,e\ge1/12\), \(r+l\le2(h+e)\), \(h+l\le1\), \(v\le1/20\), and the measurable conditions
\[
a\ge r+l,\quad |u-l|\le\epsilon,\quad
1/2-u-m_1\le e+\epsilon,\quad m_1\le h+\epsilon,\quad w\ge v-\epsilon .
\]
The nominal slope \(k_0=\min(r/h,l/e)\) is at most two and gives \(lh-k_0v<c\). The slope \(\max(0,k_0-3/1000)\) meets the actual capacity constraints with cost below the target.

For example, take the categorical product of a triangle and the graph on integers modulo eight with differences 3, 4 and 5. Take one colour class and the neighbourhood of one vertex in it. The normalized codegrees have mean \(3/32\) and variance \(71/9216\). The parameters \(z=0,y=75/629\) give \((r,l,e,h,v)=(1/12,1/4,1/6,939/10000,123201/25000000)\). The finite graph data are checked in Python. The nominal parameters are checked in Lean.

## Three colour classes with small degree deviations

Let \(A,B,C\) be disjoint independent sets covering the vertices, with masses \(a\ge b\ge c\) in units of \(n\). On each of \(A\times B\) and \(A\times C\) take the mean absolute deviation of row densities from the pair density, and likewise for column densities. Let \(\eta\) be the sum of the four deviations. We prove that \(\eta\le1/15000\) suffices for a sparse half in a triangle-free graph. The degrees across \(B\times C\) have no regularity requirement.

Assume every half fails. Every independent set then has mass below half, so all three parts are nonempty. Let the pair densities be \(p,q,t\) in the order AB, AC, BC. Filling a whole class and taking a constant rate from another gives
\[
p,q>L,\qquad t>1/(50b(1/2-b))\ge T=2/(25a(1-a))\ge8/25.
\]
Here \(b\ge(1-a)/2\). On each BC edge, the two relative degrees into A sum to at most one. Integrating gives \(t(p+q-1)\le\eta\), hence \(p+q<3001/3000\) and \(a<9/22\).

Set \(D=bp+cq\), \(h_0=bp^2+cq^2\), \(s=(D-(1-a)L)/a\), \(l=1/2-D\). We have \(0\le s<3001/3000-2L\). The parameterization above covers this range. Indeed \(z=(15a-5)/(9-22a)\), and the surplus \((1+z)^2/[25(5+9z)(5+4z)]\) is at least \(1/3000\). Use the unique nonnegative \(y\) giving the required \(q_{\rm off}=as\). For the nominal values above,
\[
h_0\le h,\quad D-h_0\le (1-a)/4,\quad
v\le4bc\left((pq)^2/(1-T)-(pq)^2\right)=V_*.
\]
The first follows by expanding about \(L\) and using \(b,c\ge1-2a\). The last follows from \(bc\ge a(1-2a)\) and \(pq\ge L(L+s)\). The polynomial certificates therefore supply \(0\le k\le2\) with
\[
k(D-h_0)\le l,\quad l+kh_0\le a,\quad lh_0-kV_*<39/2000 .
\]

For a root \(i\in A\) let \(x_i\) be its neighbourhood mass. For \(j\in A\) let \(P_{ij}\) be their common neighbourhood mass. Write \(m_i=E_j P_{ij}\), \(v_i=E_j(P_{ij}-m_i)^2\). All expectations use the uniform distribution on the indicated class. The neighbourhood and A are disjoint independent sets. The affine argument gives, for every feasible slope \(t'\),
\[
1/50<(1/2-x_i)m_i-t'v_i.
\]
The nominal slope need not be feasible. Put \(X_i=|x_i-D|\) and \(Y_i=|m_i-h_0|\). The local comparison in `Local.lean` proves
\[
1/50+k(E_jP_{ij}^2-h_0^2)\le lh_0+2X_i+4Y_i.
\]
For detail, if the required fill exceeds \(a\), then \(x_i<1/6\) and the large \(X_i\) covers the left side since \(D\ge0.21\). Otherwise the zero slope is feasible. For positive variance the slope making the cost exactly the target must violate a capacity constraint. Using \(v_i\le m_i(x_i-m_i)\), each violation bounds the lost variance saving by a linear combination of \(X_i,Y_i\). The zero variance case uses only the zero slope.

For incidence matrices \(M,N\) on AB and AC let \(U_{ij}=E_B M_{iB}M_{jB}\), \(Q_{ij}=E_C N_{iC}N_{jC}\) and \(W_{uv}=E_A M_{Au}N_{Av}\). Then \(P=bU+cQ\) and \(E(UQ)=E(W^2)\) by swapping sums. The row and column deviation bounds give \(EX,EY\le0.41\eta\). For example the mean absolute deviation of \(E_j U_{ij}\) from \(p^2\) is at most the sum of the two AB errors, by inserting the column mean and then the row mean.

Also \(EW\ge pq-\epsilon\) and \(W\) vanishes on BC edges. Expanding the nonnegative square against the complementary indicator with coefficient \(pq/(1-T)\le2\) gives \(EW^2\ge(pq)^2/(1-T)-4\epsilon\). Expanding \((bU-cQ-(bp^2-cq^2))^2\) and using the mean errors just bounded gives
\[
EP^2\ge4bc\,EW^2+(bp^2-cq^2)^2-0.41\epsilon.
\]
Since \(bc\le1/8\), we get \(EP^2-h_0^2\ge V_*-2.41\epsilon\). Averaging the local comparison would now imply
\[
1/50<39/2000+(6\cdot0.41+2\cdot2.41)/15000,
\]
which fails by \(11/750000\). This argument uses the actual incidence matrices throughout. It requires no graph repair or external large-independence theorem.

A finite check replaces every vertex of the 24-vertex product above by 32 independent twins, then deletes one AB edge. Its deviation sum is \(255/4194304\), strictly positive and below the threshold. In particular the hypotheses allow unequal degrees.

## Other checks

The 116-vertex example has four copies of a 29-vertex blow-up of the Grötzsch graph. Connect vertices in different copies exactly when their base types are adjacent. Each original pentagon vertex has multiplicity three, each shadow two and the apex four. Each vertex sees ten neighbours in each of the other copies. A three-colouring would repeat a colour within the four representatives of each type, giving a three-colouring of the base. Recolouring pentagon vertices of the apex colour with the corresponding shadow colours would then two-colour an odd cycle.

For independence, any type appearing in two or more copies excludes all its neighbouring types. The kernel checks all 2,048 masks of repeated types. Taking all shadows attains the upper bound <!-- const:alpha -->40<!-- /const -->. To extend a neighbourhood to 58 vertices from one copy requires 28 more vertices. Only the root copy has room. Omitting one vertex there leaves at least nine neighbours for each of the 30 selected vertices, hence at least 270 edges. Python checks a different half costing 180. This obstructs one algorithm, not the conjecture.

For arbitrary nonnegative pentagon masses summing to one, put \(\delta=\max_i w_i-1/5\). An independent pair of mass at least half gives cost zero. Otherwise the two independent pairs containing a largest class and the pair of its neighbours have total mass \(1+\max_i w_i\). Some pair has mass \(s\ge2/5+\delta/3\). Fill both classes and attach the deficit to the lighter endpoint. The outside class has enough capacity because its complement with the chosen pair removed is another independent pair. The cost is at most \(s(1/2-s)/2\). Thus the global upper bound is
\[
\max(0,1/50-\delta/20-\delta^2/18).
\]
The positive part is essential for \(\delta>3/10\).
