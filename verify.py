#!/usr/bin/env python3
"""Exact cut, rounding, affine, polynomial, pentagon and product checks."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json
import random
import sys

TARGET = Q(1, 50)
HALF = Q(1, 2)
CORE = Q(39, 2000)
EPSILON = Q(1, 15000)


def need(ok, label):
    if not ok:
        print("VIOLATION:", label)
        raise SystemExit(10)


def envelope(z, t, target):
    a = (5 + 9*z) / (15+22*z)
    w = 1-a
    k = HALF-a
    low = 1/(50*a*k)
    u = a*(1-2*low+(1+z)**2/(25*(5+9*z)*(5+4*z)))*t/(1+t)
    d = w*low+u
    h = w*low**2+2*low*u+u**2/(1-2*a)
    v = 8*a*(1-2*a)*(low*(low+u/a))**2/(25*a*w-2)
    ell = HALF-d
    gap = ell*h-target
    return (d-k)*v-h*gap, 4*ell*v-w*gap


def polynomial_values(z, t, target):
    # Positive common denominators for H, V and D in the manuscript.
    U, A = 15+22*z, 5+9*z
    K, W = U-2*A, U-A
    F = 25*A*K*(1+t)
    dh, dv, dd = U*K*F**2, F**4*(25*A*W-2*U**2), U*F
    f, g = envelope(Q(z), Q(t), target)
    # Clear the two products separately by their common multiples.
    return f*4000*dd*dh**2*dv, g*4000*U*dd*dh*dv


def interpolate(values):
    """Newton forward differences at consecutive integers starting at zero."""
    coeff = [Q(0)]*len(values)
    basis = [Q(1)]
    for j in range(len(values)):
        for i, v in enumerate(basis):
            coeff[i] += v*values[0]
        values = [b-a for a, b in zip(values, values[1:])]
        basis = [(a-j*b)/(j+1) for a, b in zip([Q(0)]+basis, basis+[Q(0)])]
    return coeff


def certify(target):
    # D denominator bidegree (3,1), H (6,2), V (10,4).
    # D-k and ell have the same denominator up to factor 2.
    sizes = [(25, 9), (20, 7)]
    grid = [[polynomial_values(i, j, target) for j in range(10)] for i in range(26)]
    counts = []
    for side, (m, n) in enumerate(sizes):
        rows = [interpolate([x[side] for x in row[:n+1]]) for row in grid[:m+1]]
        cols = [interpolate(list(col)) for col in zip(*rows)]
        for j, col in enumerate(cols):
            for i, val in enumerate(col):
                need(val > 0, f"envelope {side} coefficient ({i},{j}) = {val}")
        for z, t in [(27, 11), (46, 23), (103, 2)]:
            check = sum(v*z**i*t**j for j, col in enumerate(cols)
                        for i, v in enumerate(col))
            need(check == polynomial_values(z, t, target)[side], "interpolation")
        counts.append(sum(map(len, cols)))
        print("coefficient minimum", min(map(min, cols)), "sum", sum(map(sum, cols)))
    print("positive coefficient counts", counts)
    return counts


def graph(n, edges):
    g = [set() for _ in range(n)]
    for i, j in edges:
        g[i].add(j)
        g[j].add(i)
    return g


def from_rule(n, rule):
    return graph(n, ((i, j) for i, j in combinations(range(n), 2) if rule(i, j)))


def edges(g):
    return [(i, j) for i, s in enumerate(g) for j in sorted(s) if i < j]


def cost(g, x):
    return sum(x[i]*x[j] for i, j in edges(g))


def rounding(g, x):
    x = list(map(Q, x))
    start = sum(x)
    while True:
        frac = [i for i, v in enumerate(x) if 0 < v < 1]
        if len(frac) < 2:
            break
        i, j = frac[:2]
        slope = sum(x[k] for k in g[i])-sum(x[k] for k in g[j])
        eps = -min(x[i], 1-x[j]) if slope >= 0 else min(1-x[i], x[j])
        x[i] += eps
        x[j] -= eps
    need(sum(x) == start and all(0 <= v <= 1 for v in x), "capacity or mass")
    return [int(v) for v in x]


def check_rounding():
    cases = 0
    for n in range(5):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            g = graph(n, (e for j, e in enumerate(possible) if mask >> j & 1))
            for a in product(range(3), repeat=n):
                x = rounding(g, [Q(i, 2) for i in a])
                need(sum(x) == sum(a)//2 and 4*cost(g, x) <= cost(g, a), "rounding")
                cases += 1
    print("rounding checks", cases)


def check_cycle(weights, bound):
    total = sum(weights)
    choices = []
    for i in range(5):
        a, b, c, d, e = weights[i:]+weights[:i]
        deficit = total-2*(a+c)
        if deficit <= 0:
            choices.append(0)
        else:
            if 2*d >= deficit:
                choices.append(c*deficit)
            if 2*e >= deficit:
                choices.append(a*deficit)
    # D = 5 n delta. Multiply twice the cost inequality by 450 * denominator.
    d = 5*max(weights)-total
    cap = 900*bound.numerator*total**2 - (9*d*total+2*d*d)*bound.denominator
    need(choices and 450*bound.denominator*min(choices) <= max(0, cap),
         f"pentagon {weights}")


def blow(g, weights, copies=1):
    types = [i for i, w in enumerate(weights) for _ in range(w)]*copies
    block = sum(weights)
    return from_rule(len(types), lambda i, j: types[j] in g[types[i]]
                     and (copies == 1 or i//block != j//block))


def template(k, vega=False):
    n = 3*k-1
    g = from_rule(n, lambda i, j: k <= j-i <= 2*k-1)
    if not vega:
        return g
    e = edges(g)+[(n+6, n+7)]
    for i in range(3):
        for j in range(2):
            p = n+i+3*j
            e.append((p, n+6+j))
            e.extend((p, u) for u in range(i*k, min(n, (i+1)*k)))
        e.extend((n+i, n+3+j) for j in range(3) if j != i)
    return graph(n+8, e)


def groetzsch():
    e = [(i, (i+1) % 5) for i in range(5)]
    for i in range(5):
        e.extend([(i+5, 10), (i+5, (i+1) % 5), (i+5, (i-1) % 5)])
    return graph(11, e)


def higman_sims():
    generator = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
    blocks = []
    for word in range(4096):
        x = 0
        for i in range(12):
            if word >> i & 1:
                x ^= generator << i
        if x & 1 and bin(x).count("1") == 7:
            blocks.append({i for i in range(1, 23) if x >> i & 1})
    need(len(blocks) == 77, "Witt blocks")
    e = [(0, i) for i in range(1, 23)]
    for j, s in enumerate(blocks):
        e.extend((i, j+23) for i in s)
        e.extend((i+23, j+23) for i in range(j) if not s & blocks[i])
    g = graph(100, e)
    need(all(len(v) == 22 for v in g) and
         all(len(g[i] & g[j]) == (0 if i in g[j] else 6)
             for i, j in combinations(range(100), 2)), "HS parameters")
    return g


def suite():
    pent = template(2)
    yield "balanced", blow(pent, [4]*5)
    yield "skew", blow(pent, [2, 4, 5, 3, 5])
    pairs = list(combinations(range(5), 2))
    yield "Petersen", from_rule(10, lambda i, j: not set(pairs[i]) & set(pairs[j]))
    yield "Clebsch", from_rule(16, lambda i, j: i ^ j in {1, 2, 4, 8, 15})
    yield "Groetzsch", groetzsch()
    yield "HS", higman_sims()
    yield "union", graph(16, edges(pent)+[(i, j) for i in range(5, 9) for j in range(9, 16)])
    rng = random.Random(128)
    for k in range(2, 7):
        yield f"Gamma{k}", template(k)
        for vega in [False, True]:
            g = template(k, vega)
            for variant in range(4 if vega else 1):
                weights = [rng.randrange(1, 5) for _ in g]
                if variant & 1:
                    weights[0] = 0
                if variant & 2:
                    weights[-1] = 0
                yield f"weighted-{k}-{int(vega)}-{variant}", blow(g, weights)
    for n in range(12, 24):
        g = graph(n, [])
        pairs = list(combinations(range(n), 2))
        rng.shuffle(pairs)
        for i, j in pairs:
            if not g[i] & g[j]:
                g[i].add(j)
                g[j].add(i)
        yield f"random{n}", g
    yield "tensor3", blow(template(3), [1]*8, 3)
    yield "tensor4", blow(groetzsch(), [3]*5+[2]*5+[4], 4)

def check_transfer():
    # Bound the averaged loss from the actual row and column deviations.
    # D and common-degree errors each cost at most .41 epsilon before scaling.
    # The second-moment bound loses a further (2+.41) epsilon.
    loss = (2+4)*Q(41, 100) + 2*Q(241, 100)
    margin = TARGET-CORE-loss*EPSILON
    need(margin > 0, "irregular perturbation")
    print("perturbation margin", margin, float(margin))
    # The larger parameter rectangle absorbs 1/15000 divided by 8/25.
    need(1+EPSILON/Q(8, 25) < Q(3001, 3000), "degree excess")
    for z in [Q(0), Q(1, 10**8), Q(1), Q(9, 7), Q(10**7)]:
        for y in [Q(0), Q(3, 5), Q(75, 629), Q(10**6)]:
            f, g = envelope(z, y, CORE)
            need(f > 0 and g > 0, "parameter corner")
    # Start with tensor3, duplicate each vertex 32 times and delete one AB edge.
    # A and B have size m. Mean pair degree falls by 1/m, with one exceptional row.
    m = 8*32
    degree = 3*32
    error = 4*Q(m-1, m**3)
    need(error <= EPSILON and Q(degree*m-1, m*m) > Q(9, 25), "near regular probe")
    base = blow(template(3), [1]*8, 3)
    block = [sum(j+8 in base[i] for j in range(8)) for i in range(8)]
    need(block == [3]*8, "eight-type degree")
    # Replace the (0,3) block's first entry by zero after uniform expansion.
    rows = [0]*m
    cols = [0]*m
    for i in range(m):
        for j in range(m):
            if j//32+8 in base[i//32] and (i,j) != (0,96):
                rows[i] += 1
                cols[j] += 1
    density = Q(sum(rows), m*m)
    measured = sum(abs(Q(d, m)-density) for d in rows+cols)/m
    need(measured == error and min(rows) < max(rows), "perturbed pair deviations")
    print("near example", measured, float(measured), "pair density", density, float(density))
    group = set(range(8))
    # The unmodified affine half is still feasible in the subgraph.
    root = base[0]
    moments = [Q(len(base[i] & root), 24) for i in group]
    mean = sum(moments)/len(group)
    variance = sum((x-mean)**2 for x in moments)/len(group)
    need(len(root) == 6 and not root & group and not any(root & base[i] for i in root)
         and mean == Q(3, 32) and variance == Q(71, 9216), "moment witness")
    need(mean <= Q(939, 10000)+EPSILON and Q(1, 4)-mean <= Q(1, 6)+EPSILON
         and variance >= Q(123201, 25000000)-EPSILON, "moment hypotheses")
    print("moment witness", mean, float(mean), variance, float(variance))
    score = sum(affine(base, group, v) for v in group)/(8*24**2)
    need(score <= CORE, "tensor3 affine mean")



def split_checks(g, classes, e):
    n = len(g)
    parts = [set() for _ in range(4)]
    for j, s in enumerate(classes):
        parts[j % 4].update(s)
    total = 0
    values = []
    for j in (1, 2, 3):
        big = parts[0] | parts[j]
        if 2*len(big) < n:
            big = set(range(n))-big
        h = Q(len(big), n)-HALF
        p = HALF/(HALF+h)
        b = sum(i in big and k in big for i, k in e)
        s = sum(i not in big and k not in big for i, k in e)
        total += b+s
        thin = [p if i in big else 0 for i in range(n)]
        complement = [1-v for v in thin]
        scores = [p*p*b, s+(1-p)*(len(e)-s-b)+(1-p)**2*b]
        need(sum(thin) == Q(n, 2) and cost(g, thin) == scores[0]
             and cost(g, complement) == scores[1], "complementary class cuts")
        values.extend(scores)
        cross = len(e) - b - s
        need((2-p)*scores[0] + p*scores[1] == p*len(e)-p*p*cross, "cut identity")
        if min(scores) > n*n*TARGET:
            need(4*n*n*cross < 25*len(e)**2, "quadratic cut bound")
    defects = sum(i in group and k in group for group in parts for i, k in e)
    need(total == len(e)+2*defects, "colour defect counting")
    if min(values) > n*n*TARGET:
        need(8*n*n*(len(e)-defects) < 75*len(e)**2, "quadratic defect bound")
    if len(classes) <= 4:
        need(total == len(e), "four-class counting")
        if min(values) > n*n*TARGET:
            need(75*len(e) > 8*n*n, "four-class density")
    # Delete one vertex and restore a half unit. Test the extension cost
    # directly on the uniform fractional half of the remaining vertices.
    v = min(range(n), key=lambda i: len(g[i]))
    rest = [HALF if i != v else 0 for i in range(n)]
    before = cost(g, rest)
    rest[v] = HALF
    need(sum(rest) == Q(n, 2) and cost(g, rest)-before <= HALF*len(g[v]),
         "vertex restoration")


def fill(g, base, pool):
    # Work in half-vertex units, including odd orders.
    left = len(g)-2*len(base)
    if left < 0 or left > 2*len(pool):
        return None
    ds = sorted(len(g[i] & base) for i in pool)
    return 2*sum(ds[:left//2]) + (ds[left//2] if left % 2 else 0)


def affine(g, group, root):
    n = len(g)
    d = len(g[root])
    left = Q(n, 2)-d
    if not 0 <= left <= len(group):
        return None
    codeg = [len(g[i] & g[root]) for i in sorted(group)]
    mean = Q(sum(codeg), len(group))
    caps = []
    if mean:
        caps.append((len(group)-left)/mean)
    if mean < d:
        caps.append(left/(d-mean))
    slope = min(caps, default=Q(0))
    weights = [(left-slope*(v-mean))/len(group) for v in codeg]
    need(sum(weights) == left and all(0 <= v <= 1 for v in weights), "affine mass")
    val = sum(v*x for v, x in zip(codeg, weights))
    need(2*val >= fill(g, g[root], group), "lowest codegrees")
    return val


def groups(g, name):
    if name.startswith("tensor"):
        size = len(g)//int(name[-1])
        return [set(range(i, i+size)) for i in range(0, len(g), size)]
    out = []
    remaining = set(range(len(g)))
    while remaining:
        group = set()
        for v in sorted(remaining):
            if not group & g[v]:
                group.add(v)
        remaining -= group
        out.append(group)
    return out


def graph_checks(name, g):
    n = len(g)
    e = edges(g)
    need(all(not g[i] & g[j] for i, j in e), "triangle "+name)
    half = rounding(g, [HALF]*n)
    need(sum(half) == n//2 and 4*cost(g, half) <= len(e), "uniform "+name)
    classes = groups(g, name)
    split_checks(g, classes, e)
    need(all(not s & g[v] for s in classes for v in s), "partition")
    pair, root, linear = [], [], []
    for s in classes:
        for t in classes:
            if s != t:
                z = fill(g, s, t)
                if z is not None:
                    pair.append(Q(z, 2))
        for v, adj in enumerate(g):
            z = fill(g, adj, s-adj)
            if z is not None:
                root.append(Q(z, 2))
            if v in s:
                val = affine(g, s, v)
                if val is not None:
                    linear.append(val)
    # Independent class + uniformly scaled complement.
    uniform = []
    for s in classes:
        if len(s)*2 >= n:
            uniform.append(Q(0))
            continue
        rate = Q(n-2*len(s), 2*(n-len(s)))
        cut = sum(len(g[v]) for v in s)
        val = rate*cut+rate**2*(len(e)-cut)
        uniform.append(val)
        x = [1 if i in s else rate for i in range(n)]
        need(cost(g, x) == val and cost(g, rounding(g, x)) <= val, "independent fill")
    if name == "tensor3":
        need(min(pair) == 12 and min(linear) <= TARGET*n*n, "three colours")
    if name == "tensor4":
        need(len(g) == 116 and all(len(r) == 30 for r in g), "product regularity")
        need(min(pair) == 290 and min(root) == 270, "four colours")
        labels = [i for i, w in enumerate([3]*5+[2]*5+[4]) for _ in range(w)]*4
        witness = {i for i, v in enumerate(labels) if v in {0, 2, 5, 7, 8, 9}}
        witness.update([17, 18])
        need(len(witness) == 58 and sum(i in witness and j in witness for i, j in e)
             == 180, "tensor4 alternative")
    def show(vals):
        if not vals:
            return "-"
        score = min(vals)/n**2
        return f"{score} ({float(score):.6f})"
    print(name, n, "pair", show(pair), "root", show(root), "affine", show(linear),
          "flat", show(uniform))


def four_alpha():
    g = groetzsch()
    w = [3]*5+[2]*5+[4]
    best = 0
    for bits in range(1 << len(g)):
        s = {i for i in range(len(g)) if bits >> i & 1}
        adj = set().union(*(g[i] for i in s))
        if not adj & s:
            best = max(best, sum(4*w[i] if i in s else w[i] if i not in adj else 0
                                 for i in range(len(g))))
    need(best == 40, "tensor4 independence")
    return best


def main():
    if "--self-test" in sys.argv:
        if "--control" in sys.argv:
            check_cycle([2]*5, TARGET)
            certify(CORE)
            print("CONTROL_OK")
        elif "--polynomial" in sys.argv:
            certify(Q(1, 100))
        else:
            check_cycle([2]*5, Q(1, 51))
        return
    print("target", TARGET, float(TARGET), "tensor4 margin", Q(270, 116**2)-TARGET,
          float(Q(270, 116**2)-TARGET))
    counts = certify(CORE)
    check_rounding()
    for x in product(range(6), repeat=5):
        if any(x):
            check_cycle(list(x), TARGET)
    for scale in [10**2, 10**5, 10**10]:
        for off in [-1, 0, 1]:
            check_cycle([scale+off, scale-off, scale, scale, scale], TARGET)
    check_cycle([1, 0, 0, 0, 0], TARGET)
    best = four_alpha()
    check_transfer()
    for name, g in suite():
        graph_checks(name, g)
    constants = dict(target=str(TARGET), first=str(counts[0]), second=str(counts[1]),
                     alpha=str(best))
    script = Path(__file__)
    constants.update(core=str(CORE), tolerance=str(EPSILON))
    manifest = dict(script=script.name, script_sha256=sha256(script.read_bytes()).hexdigest(),
                    constants=constants)
    path = script.with_name("constants.json")
    if "--emit" in sys.argv:
        path.write_text(json.dumps(manifest, indent=2, sort_keys=True)+"\n")
    else:
        need(json.loads(path.read_text()) == manifest, "constants manifest")
    print("route B exact checks complete")


if __name__ == "__main__":
    main()
