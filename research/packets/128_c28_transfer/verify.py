"""Finite regressions only. The quantified transfer is proved separately in Lean."""
import hashlib
import json
from itertools import combinations, product
from pathlib import Path
import sys
import subprocess


def cost(edges, a):
    return sum(a[i] * a[j] for i, j in edges)


def check(edges, a, k, extra=0):
    m = sum(a) // k
    best = min(sum(i in s and j in s for i, j in edges)
               for s in combinations(range(len(a)), m))
    if (best + extra) * k * k > cost(edges, a):
        print("VIOLATION: rounding", edges, a, k, best, extra)
        raise SystemExit(10)


def test_control(plant):
    check([(0, 1)], (2, 2), 2, int(plant))
    print("CONTROL_OK")


def charts():
    # 1000 total units. Use twice the amount removed, so halves stay integral.
    from itertools import combinations as pairs
    types = list(pairs(range(5), 2))
    hits = 0
    for b in (0, 1, 5, 10, 15):
        for j in range(10):
            for delta in (-5, 0, 5):
                x = {e: 100 for e in types}
                x[types[j]] += delta
                x[types[(j+1) % 10]] -= delta + b
                total = 0
                for i in range(5):
                    y = b if i == 0 else 0
                    L = sum(v for e,v in x.items() if i not in e)
                    if L < 500:
                        raise SystemExit("short matching")
                    total += L * (1000-2*y-L)
                    for e,f in pairs(types, 2):
                        if set(e) & set(f) or i in e or i in f:
                            continue
                        a,c = sorted((x[e], x[f]))
                        q6 = 3*(a+c) - (1000-2*y-L)
                        if not 0 <= 2*q6 <= 9*a:
                            raise SystemExit("bad removal fraction")
                        if 2*(6*a-q6)*c > (a+c)*(1000-2*y-L)-3*(a-c)**2:
                            raise SystemExit("bad matching cost")
                if 5*total + 2000*b > 6000000:
                    raise SystemExit("bad apex budget")
                hits += 1
    for v in product((-10,0,10), repeat=5):
        if sum(v):
            continue
        x = [200+i for i in v]
        total = 0
        for i in range(5):
            a,c = sorted((x[i-2], x[(i+2)%5]))
            q = a+c+x[i]-500
            if not 0 <= 4*q <= 3*a:
                raise SystemExit("bad C5 fraction")
            total += (a-q)*c
        if total > 100000:
            raise SystemExit("bad C5 budget")
        hits += 1
    return hits


def stability():
    # Millionths of n. Missing-edge hypothesis uses unordered edges.
    scale = 10**6
    tolerance, threshold, shifted = 7500, 500, 20
    budget = threshold**2
    checks = 0
    for m in (5,10):
        types = list(range(m))
        kg = list(combinations(range(5), 2))
        if m == 5:
            adj = lambda i,j: (i-j) % 5 in (1,4)
            apex = []
            cores = [{(i-2)%5, (i+2)%5} for i in range(5)]
            slices = [c | {i} for i,c in enumerate(cores)]
        else:
            adj = lambda i,j: not set(kg[i]) & set(kg[j])
            apex = [{i for i in types if j in kg[i]} for j in range(5)]
            cores = [set(types)-a for a in apex]
            slices = cores
        nbr = [{j for j in types if adj(i,j)} for i in types]
        edges = [(i,j) for i,j in combinations(types,2) if adj(i,j)]
        for mask in range(2**m):
            support = {i for i in types if mask >> i & 1}
            if any({i,j} <= support for i,j in edges):
                continue
            if not any(support <= n for n in nbr+apex):
                raise SystemExit("unclassified support")
            checks += 1
        for i,j in product(types, repeat=2):
            if not adj(i,j) and not nbr[i] & nbr[j]:
                raise SystemExit("no common template neighbour")
        if any(sum(i in c for c in slices) > 3 for i in types):
            raise SystemExit("extra edge multiplicity")
        for i,j in edges:
            if sum({i,j} <= c for c in cores) != 1:
                raise SystemExit("missing edge multiplicity")
        for c,r in zip(cores,slices):
            if any(sum(adj(i,j) for j in r) != int(i in c) for i in r):
                raise SystemExit("bad matching restriction")
        low = scale//m - tolerance
        if shifted*low <= 4*budget:
            raise SystemExit("exceptional size cap")
        loss = low//2-shifted
        leak = (m-len(nbr[0]))*threshold+shifted
        if 12*leak > loss or 90*leak > scale:
            raise SystemExit("error credit")
        lo,hi = scale//m-8000,scale//m+8000
        ylo,yhi = (lo,hi) if m == 5 else (0,shifted)
        k = len(cores[0])//2
        for a,b,y,L in product((lo,hi),(lo,hi),(ylo,yhi),(2*k*lo,2*k*hi)):
            diff = k*(a+b)-(scale-2*y-L)
            if not 0 <= 2*diff <= 3*k*a or (k == 3 and 2*L < scale):
                raise SystemExit("fill corner")
    print("Independent profiles", checks, "missing budget", budget, "/", scale**2, "= 0.00000025")


def independence():
    from fractions import Fraction as F
    for m in range(1,9):
        for r in range(1,m+1):
            p = F(r,m)
            q = 1-p
            for a,b,c in product(range(3),repeat=3):
                lhs = q*(1+p)*(2*p*a+p*p*c)+p*p*(2*q*b+q*q*c)
                rhs = 2*p*q*a+2*p*p*q*(a+b+c)
                if lhs != rhs or 4*p*q > 1:
                    raise SystemExit("mixture inequality")
    for n in range(1,6):
        E = list(combinations(range(n),2))
        for mask in range(1 << len(E)):
            N = [set() for i in range(n)]
            for j,(u,v) in enumerate(E):
                if mask >> j & 1:
                    N[u].add(v)
                    N[v].add(u)
            if any(N[u] & N[v] for u in range(n) for v in N[u]):
                continue
            I = max((set(s) for t in range(n+1) for s in combinations(range(n),t)
                     if all(N[u].isdisjoint(s) for u in s)), key=len)
            J = {v for v in range(n) if 2*len(I & N[v]) > len(I)}
            R = set(range(n))-I-J
            if any(J & N[v] for v in J) or any(N[v] & R & N[u] for v in I for u in N[v] & R):
                raise SystemExit("lost independent set")


def main():
    if "--plant" in sys.argv:
        test_control(True)
        return
    if "--self-test" in sys.argv:
        p = subprocess.run([sys.executable, __file__, "--plant"], capture_output=True, text=True)
        if p.returncode != 10 or "VIOLATION: rounding" not in p.stdout:
            raise SystemExit("missed planted tightening")
        print(p.stdout.strip())
        test_control(False)
        return
    count = 0
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for j, e in enumerate(pairs) if mask >> j & 1]
            for k in (1, 2, 3):
                for a in product(range(k + 1), repeat=n):
                    check(edges, a, k)
                    count += 1
    cycle = [(i, (i + 1) % 5) for i in range(5)]
    for k in (2, 10, 1000, 10**8):
        a = (k, 0, k, k // 2, 0)
        check(cycle, a, k)
        if 50 * cost(cycle, a) != (5 * k) ** 2:
            raise SystemExit("C5 half scaling")
    for parts in ([(i, (i + 2) % 5) for i in range(5)], list(combinations(range(5), 2))):
        if any(len(set(p)) != 2 for p in parts):
            raise SystemExit("bad cover")
        if len(parts) == 5 and any(set(parts[i]) & set(parts[j]) for i, j in cycle):
            raise SystemExit("C5 cover")
    print('Chart regression cases', charts())
    stability()
    independence()
    constants = {"tests": str(count), "sharp": "1/50", "tol": "0.0075", "sigma": "0.00000025"}
    Path(__file__).with_name("constants.json").write_text(json.dumps({
        "script": "verify.py", "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "constants": constants}, sort_keys=True) + "\n")
    print(json.dumps(constants, sort_keys=True))
    print("C5 scaled margin 0 (0.000000), bound 1/50 = 0.020000")


if __name__ == "__main__":
    main()
