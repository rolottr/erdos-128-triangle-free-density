#!/usr/bin/env python3
"""Pure-stdlib, exact-Fraction Gate-0 verifier for the Order-7 Case B Flag Algebra SOS certificate
proving 10000 * |E(G)| <= 1563 * n^2 (e(G) <= 0.1563, within 0.00005 of Clebsch 5/32 = 0.15625,
improving Dec 29 OMA PR #401030's 0.171 by 0.0147) for ALL finite triangle-free Case-B graphs
satisfying the Erdos #128 half-density hypothesis (50 * e(G[V']) > n^2 for all |V'| >= floor(n/2)).

Zero external dependencies (Python 3.9+ stdlib only); zero floating-point arithmetic in pass/fail
decisions (exact int/Fraction only; floats printed solely for human readability).
Only 13 active PSD blocks (total rank 31) and 0 linear terms are used!
"""
import argparse
import hashlib
import itertools
import json
import math
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

VIOLATION_EXIT_CODE = 10


def canonical_tf_graphs(n):
    """Enumerate all unlabeled triangle-free graphs on n vertices as n x n 0/1 tuples."""
    if n == 1:
        return [((0,),)]
    prev = canonical_tf_graphs(n - 1)
    seen = set()
    out = []
    for G in prev:
        for mask in range(1 << (n - 1)):
            nbrs = [i for i in range(n - 1) if (mask >> i) & 1]
            ok = True
            for a in range(len(nbrs)):
                u = nbrs[a]
                for b in range(a + 1, len(nbrs)):
                    if G[u][nbrs[b]]:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            rows = [list(G[i]) + [1 if i in nbrs else 0] for i in range(n - 1)]
            rows.append([1 if i in nbrs else 0 for i in range(n - 1)] + [0])
            degs = tuple(sorted(sum(r) for r in rows))
            groups = defaultdict(list)
            for v in range(n):
                groups[sum(rows[v])].append(v)
            ordered = [groups[d] for d in sorted(groups.keys())]
            best = None
            for gp in itertools.product(*(itertools.permutations(g) for g in ordered)):
                p = [v for g in gp for v in g]
                bits = 0
                bit = 1
                for i in range(n):
                    ri = rows[p[i]]
                    for j in range(i + 1, n):
                        if ri[p[j]]:
                            bits |= bit
                        bit <<= 1
                if best is None or bits < best:
                    best = bits
            key = (degs, best)
            if key not in seen:
                seen.add(key)
                out.append(tuple(tuple(r) for r in rows))
    return out


def precompute_flag_lookup(sigma, m):
    """Enumerate canonical triangle-free flags on m vertices extending labeled root sigma,
    and build a fast bitmask lookup table indexed by all (m-r)! unlabeled-vertex orderings."""
    r = len(sigma)
    k = m - r
    if k == 0:
        return [sigma], {0: 0}, [()]
    cur = [sigma]
    for step in range(k):
        cn = r + step
        nxt = []
        seen = set()
        perms_u = list(itertools.permutations(range(r, cn + 1)))
        for G in cur:
            for mask in range(1 << cn):
                nbrs = [i for i in range(cn) if (mask >> i) & 1]
                ok = True
                for a in range(len(nbrs)):
                    u = nbrs[a]
                    for b in range(a + 1, len(nbrs)):
                        if G[u][nbrs[b]]:
                            ok = False
                            break
                    if not ok:
                        break
                if not ok:
                    continue
                rows = [list(G[i]) + [1 if i in nbrs else 0] for i in range(cn)]
                rows.append([1 if i in nbrs else 0 for i in range(cn)] + [0])
                best = None
                for pt in perms_u:
                    p = tuple(range(r)) + pt
                    bits = 0
                    bit = 1
                    for i in range(cn + 1):
                        ri = rows[p[i]]
                        for j in range(max(i + 1, r), cn + 1):
                            if ri[p[j]]:
                                bits |= bit
                            bit <<= 1
                    if best is None or bits < best:
                        best = bits
                if best not in seen:
                    seen.add(best)
                    nxt.append(tuple(tuple(rw) for rw in rows))
        cur = nxt

    lookup = {}
    perms_u = list(itertools.permutations(range(r, m)))
    for idx, H in enumerate(cur):
        for pt in perms_u:
            p = tuple(range(r)) + pt
            bits = 0
            bit = 1
            for i in range(m):
                ri = H[p[i]]
                for j in range(max(i + 1, r), m):
                    if ri[p[j]]:
                        bits |= bit
                    bit <<= 1
            lookup[bits] = idx
    return cur, lookup, perms_u


def flag_idx_fast(H, verts, r, m, lookup):
    bits = 0
    bit = 1
    for i in range(m):
        ri = H[verts[i]]
        for j in range(max(i + 1, r), m):
            if ri[verts[j]]:
                bits |= bit
            bit <<= 1
    return lookup[bits]


def root_embeddings(H, sigma):
    """Yield all ordered injective embeddings of labeled root sigma into H."""
    r = len(sigma)
    n = len(H)
    out = []

    def rec(pos, chosen, used_mask):
        if pos == r:
            out.append(tuple(chosen))
            return
        row_s = sigma[pos]
        for v in range(n):
            if (used_mask >> v) & 1:
                continue
            ok = True
            Hv = H[v]
            for j in range(pos):
                if Hv[chosen[j]] != row_s[j]:
                    ok = False
                    break
            if ok:
                chosen.append(v)
                rec(pos + 1, chosen, used_mask | (1 << v))
                chosen.pop()

    rec(0, [], 0)
    return out


def exact_n7_block_eval_vecs(basis, r, m, sigma, weight_num_fn, weight_den, vecs):
    """Directly compute exact integer quadratic-form values sum_{vec} v^T M_H v (with common denominator)
    across all 107 basis graphs H in basis for a single active PSD block.
    Avoids building dense Fraction matrices — exact integer accumulation only!
    """
    N = 7
    k = m - r
    fl, lk, _ = precompute_flag_lookup(sigma, m)
    F = len(fl)
    for vec in vecs:
        if len(vec) != F:
            raise ValueError(f"Dimension mismatch: expected {F}, got {len(vec)}")

    # Precompute symmetric vector weights: w_pair[f1][f2] = sum_{vec} vec[f1] * vec[f2]
    # Note: since M_sym[f1,f2] = (M[f1,f2] + M[f2,f1]) / (2 * fall_fact * weight_den),
    # v^T M_sym v = (sum_{f1,f2} M[f1,f2] * v[f1] * v[f2]) / (fall_fact * weight_den).
    d = 0 if weight_num_fn is None else (N - r - 2 * k)
    L = r + 2 * k + d
    denom = (math.factorial(N) // math.factorial(N - L)) * weight_den

    # Special fast path for (r=1, m=4, d=0): 3+3=6 remaining vertices split into disjoint triples
    if r == 1 and m == 4 and weight_num_fn is None:
        denom_14 = 5040
        out = []
        for H in basis:
            acc = 0
            for u in range(N):
                rem = [v for v in range(N) if v != u]
                trip_f = {c: flag_idx_fast(H, (u,) + c, 1, 4, lk) for c in itertools.combinations(rem, 3)}
                rset = set(rem)
                for c1, f1 in trip_f.items():
                    c2 = tuple(sorted(rset - set(c1)))
                    f2 = trip_f[c2]
                    # 36 = 3! * 3! ordered pairs of triples
                    s = 0
                    for vec in vecs:
                        s += vec[f1] * vec[f2]
                    acc += 36 * s
            out.append(acc)
        return F, out, denom_14

    out = []
    if k == 1:
        mask_to_f = {sum((1 << i) for i in range(r) if flag[i][r]): fi for fi, flag in enumerate(fl)}
        for H in basis:
            acc = 0
            for roots in root_embeddings(H, sigma):
                rem = [v for v in range(N) if v not in roots]
                f_of = {v: mask_to_f[sum((1 << i) for i in range(r) if H[roots[i]][v])] for v in rem}
                if d == 0:
                    # sum_{a != b in rem} sum_vec vec[f_a] * vec[f_b]
                    for vec in vecs:
                        vs = [vec[f_of[v]] for v in rem]
                        sv = sum(vs)
                        ssq = sum(x * x for x in vs)
                        acc += sv * sv - ssq
                elif d == 1:
                    for aux0 in rem:
                        w = weight_num_fn(H, roots, (aux0,))
                        if w == 0:
                            continue
                        sub = [v for v in rem if v != aux0]
                        s_tot = 0
                        for vec in vecs:
                            vs = [vec[f_of[v]] for v in sub]
                            sv = sum(vs)
                            ssq = sum(x * x for x in vs)
                            s_tot += sv * sv - ssq
                        acc += w * s_tot
                elif d == 2:
                    for aux0 in rem:
                        for aux1 in rem:
                            if aux1 == aux0:
                                continue
                            w = weight_num_fn(H, roots, (aux0, aux1))
                            if w == 0:
                                continue
                            sub = [v for v in rem if v != aux0 and v != aux1]
                            s_tot = 0
                            for vec in vecs:
                                vs = [vec[f_of[v]] for v in sub]
                                sv = sum(vs)
                                ssq = sum(x * x for x in vs)
                                s_tot += sv * sv - ssq
                            acc += w * s_tot
            out.append(acc)
        return F, out, denom

    # k == 2
    for H in basis:
        acc = 0
        for roots in root_embeddings(H, sigma):
            rem = [v for v in range(N) if v not in roots]
            n_rem = len(rem)
            pair_f = {}
            for ai in range(n_rem):
                a = rem[ai]
                for bi in range(ai + 1, n_rem):
                    b = rem[bi]
                    fi = flag_idx_fast(H, roots + (a, b), r, m, lk)
                    pair_f[(ai, bi)] = fi
            for i1 in range(n_rem):
                for i2 in range(i1 + 1, n_rem):
                    f1 = pair_f[(i1, i2)]
                    for j1 in range(n_rem):
                        if j1 == i1 or j1 == i2:
                            continue
                        for j2 in range(j1 + 1, n_rem):
                            if j2 == i1 or j2 == i2:
                                continue
                            f2 = pair_f[(j1, j2)]
                            s = 0
                            for vec in vecs:
                                s += vec[f1] * vec[f2]
                            if s == 0:
                                continue
                            if d == 0:
                                acc += 4 * s
                            elif d == 1:
                                wsum = 0
                                for ui in range(n_rem):
                                    if ui in (i1, i2, j1, j2):
                                        continue
                                    wsum += weight_num_fn(H, roots, (rem[ui],))
                                if wsum != 0:
                                    acc += 4 * wsum * s
        out.append(acc)
    return F, out, denom


def get_block_spec(name, tf3, tf4, tf5):
    """Return (r, m, sigma, weight_num_fn, weight_den) for each supported Order-7 PSD block."""
    s1 = ((0,),)
    s2_ne = ((0, 0), (0, 0))
    s2_e = ((0, 1), (1, 0))

    if name == "SOS_r1_m4":
        return (1, 4, s1, None, 1)
    if name.startswith("SOS_r3_") and name.endswith("_m5"):
        idx = int(name.split("_")[2])
        return (3, 5, tf3[idx], None, 1)
    if name.startswith("SOS_r5_") and name.endswith("_m6"):
        idx = int(name.split("_")[2])
        return (5, 6, tf5[idx], None, 1)
    if name == "WSOS_D1_r2ne_m4":
        return (2, 4, s2_ne, lambda H, r, aux: 2 - 5 * H[r[0]][aux[0]], 5)
    if name == "WSOS_D1_r2e_m4":
        return (2, 4, s2_e, lambda H, r, aux: 2 - 5 * H[r[0]][aux[0]], 5)
    if name == "WSOS_Bsize_r2ne_m4":
        return (2, 4, s2_ne, lambda H, r, aux: 1 - 2 * (1 if (H[r[0]][aux[0]] or H[r[1]][aux[0]]) else 0), 2)
    if name.startswith("WSOS_Bsize_r4_"):
        parts = name.split("_")
        idx = int(parts[3])
        ab = parts[4]
        a, b = int(ab[0]), int(ab[1])
        sigma = tf4[idx]
        if sigma[a][b] != 0:
            raise ValueError(f"Invalid non-edge ({a},{b}) in {name}")
        return (
            4, 5, sigma,
            lambda H, r, aux, a=a, b=b: 1 - 2 * (1 if (H[r[a]][aux[0]] or H[r[b]][aux[0]]) else 0),
            2,
        )
    if name.startswith("WSOS_PsiB_r3_"):
        parts = name.split("_")
        idx = int(parts[3])
        ab = parts[4]
        a, b = int(ab[0]), int(ab[1])
        sigma = tf3[idx]
        if sigma[a][b] != 0:
            raise ValueError(f"Invalid non-edge ({a},{b}) in {name}")
        return (
            3, 4, sigma,
            lambda H, r, aux, a=a, b=b: (
                (25 * H[aux[0]][aux[1]] - 4)
                if (not H[r[a]][aux[0]] and not H[r[b]][aux[0]] and not H[r[a]][aux[1]] and not H[r[b]][aux[1]])
                else 0
            ),
            50,
        )
    raise ValueError(f"Unknown block name: {name}")


def petersen_graph():
    """Return exact 10x10 adjacency matrix of the Petersen graph."""
    A = [[0] * 10 for _ in range(10)]
    for i in range(5):
        A[i][(i + 1) % 5] = A[(i + 1) % 5][i] = 1
        A[5 + i][5 + (i + 2) % 5] = A[5 + (i + 2) % 5][5 + i] = 1
        A[i][5 + i] = A[5 + i][i] = 1
    return tuple(tuple(r) for r in A)


def clebsch_graph():
    """Return exact 16x16 adjacency matrix of the Clebsch graph (folded 5-cube: F_2^4, wt in {1, 4})."""
    A = [[0] * 16 for _ in range(16)]
    for u in range(16):
        for v in range(16):
            w = bin(u ^ v).count("1")
            if w == 1 or w == 4:
                A[u][v] = 1
    return tuple(tuple(r) for r in A)


def check_finite_graph_hypotheses(name, G):
    """Exact integer soundness audit on a finite triangle-free graph G:
    Verify triangle-freeness, D1 (2n >= 5 deg(u)), Case B (n >= 2 |N(u) U N(v)| for all u !~ v incl u=v),
    and PsiB (sum_{x,y in R(u,v)} (25 * 1_{x~y} - 4) >= 0 for all u !~ v incl u=v).
    """
    n = len(G)
    # 1. Triangle-free
    for u in range(n):
        for v in range(u + 1, n):
            if G[u][v]:
                for w in range(v + 1, n):
                    if G[u][w] and G[v][w]:
                        return False, f"{name} contains triangle ({u},{v},{w})"
    # 2. D1
    for u in range(n):
        du = sum(G[u])
        if 2 * n < 5 * du:
            return False, f"{name} violates D1 at u={u}: deg={du}"
    # 3. Case B & PsiB (including u == v, matching with-replacement root diagonal!)
    min_b_slack = None
    min_psi_val = None
    for u in range(n):
        for v in range(n):
            if G[u][v]:
                continue
            R = [w for w in range(n) if not G[u][w] and not G[v][w]]
            b_size = n - len(R)
            b_slack = n - 2 * b_size
            if min_b_slack is None or b_slack < min_b_slack:
                min_b_slack = b_slack
            if b_slack < 0:
                return False, f"{name} violates Case B at ({u},{v}): |B|={b_size}"
            psi = 0
            for x in R:
                Gx = G[x]
                for y in R:
                    psi += 25 * Gx[y] - 4
            if min_psi_val is None or psi < min_psi_val:
                min_psi_val = psi
            if psi < 0:
                return False, f"{name} violates PsiB at ({u},{v}): psi={psi}"
    e_num = sum(sum(r) for r in G) // 2
    e_frac = Fraction(e_num, n * n)
    return True, (
        f"{name} (n={n}, |E|={e_num}, e={e_frac}={float(e_frac):.5f}): "
        f"TF=OK, min(n-2|B|)={min_b_slack}, min(PsiB)={min_psi_val}"
    )


def verify_certificate(cert, target_bound=None, check_benchmarks=True):
    """Exact-Fraction verification of the Order-7 Case B SOS identity across all 107 TF graphs on Fin 7."""
    basis = canonical_tf_graphs(7)
    if len(basis) != 107:
        return False, {"reason": f"Expected 107 basis graphs, got {len(basis)}"}
    tf3 = canonical_tf_graphs(3)
    tf4 = canonical_tf_graphs(4)
    tf5 = canonical_tf_graphs(5)

    if target_bound is None:
        target = Fraction(int(cert["target_bound_num"]), int(cert["target_bound_den"]))
    else:
        target = target_bound

    D_v = int(cert["D_v"])
    if D_v <= 0:
        return False, {"reason": "Non-positive D_v"}

    bench_msgs = []
    if check_benchmarks:
        for bname, B in [("Petersen", petersen_graph()), ("Clebsch", clebsch_graph())]:
            ok_b, msg_b = check_finite_graph_hypotheses(bname, B)
            if not ok_b:
                return False, {"reason": f"Benchmark soundness failed: {msg_b}"}
            bench_msgs.append(msg_b)

    active_psd = cert["active_psd"]
    n_b = len(basis)
    lhs = [Fraction(sum(sum(r) for r in H), 2 * 42) for H in basis]
    D_v_sq = D_v * D_v
    total_rank = 0

    for blk in active_psd:
        bname = blk["name"]
        vecs = [[int(x) for x in v] for v in blk["vecs"]]
        total_rank += len(vecs)
        r, m, sigma, wfn, wden = get_block_spec(bname, tf3, tf4, tf5)
        _, vals_int, denom = exact_n7_block_eval_vecs(basis, r, m, sigma, wfn, wden, vecs)
        full_den = denom * D_v_sq
        for h in range(n_b):
            if vals_int[h] != 0:
                lhs[h] += Fraction(vals_int[h], full_den)

    min_slack = None
    worst_h = -1
    violations = []
    for h in range(n_b):
        slack = target - lhs[h]
        if min_slack is None or slack < min_slack:
            min_slack = slack
            worst_h = h
        if slack < 0:
            violations.append((h, slack))

    ok = (len(violations) == 0)
    return ok, {
        "basis_count": n_b,
        "target_exact": f"{target.numerator}/{target.denominator}",
        "target_float": float(target),
        "active_psd_count": len(active_psd),
        "total_rank": total_rank,
        "min_slack_exact": f"{min_slack.numerator}/{min_slack.denominator}",
        "min_slack_float": float(min_slack),
        "worst_h": worst_h,
        "violation_count": len(violations),
        "benchmarks": " ; ".join(bench_msgs) if bench_msgs else "skipped",
    }


def run_self_test(cert):
    """Direction-aware self-test invoking the real verify_certificate() entry point:
    1. Planted violation: tighten target bound downward from 1563/10000 (0.1563) to 5/32 (0.15625,
       exact Clebsch density, strictly below SDP optimum 0.15625014) -> must FAIL with code 10 + VIOLATION:.
    2. Positive control: restore 1563/10000 (0.1563) -> must PASS with CONTROL_OK.
    """
    planted_target = Fraction(5, 32)
    ok_bad, info_bad = verify_certificate(cert, target_bound=planted_target, check_benchmarks=False)
    if ok_bad:
        print("SELF_TEST_FAIL: planted tightened bound 5/32 unexpectedly passed!", file=sys.stderr)
        sys.exit(1)
    print(
        f"VIOLATION: planted_tightened_bound={info_bad['target_exact']} ({info_bad['target_float']:.6f}) "
        f"failed on {info_bad['violation_count']}/107 basis graphs, "
        f"min_slack={info_bad['min_slack_exact']} ({info_bad['min_slack_float']:+.6e})"
    )

    ok_good, info_good = verify_certificate(cert, target_bound=None)
    if not ok_good:
        print(f"SELF_TEST_FAIL: positive control failed: {info_good}", file=sys.stderr)
        sys.exit(1)
    print(
        f"CONTROL_OK: restored bound {info_good['target_exact']} ({info_good['target_float']:.6f}) "
        f"passed all 107/107 basis graphs with min_slack={info_good['min_slack_exact']} ({info_good['min_slack_float']:+.6e})"
    )
    sys.exit(VIOLATION_EXIT_CODE)


def main():
    parser = argparse.ArgumentParser(description="Verify exact-Fraction Order-7 Case B SOS certificate.")
    parser.add_argument("--cert", default="cert_caseB_n7_1563_10000.json", help="Certificate JSON path")
    parser.add_argument("--self-test", action="store_true", help="Run direction-aware planted-violation self-test")
    parser.add_argument("--write-constants", default="", help="Optional path to emit constants.json")
    args = parser.parse_args()

    here = Path(__file__).resolve().parent
    cert_path = Path(args.cert)
    if not cert_path.is_absolute():
        cert_path = here / cert_path
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    if args.self_test:
        run_self_test(cert)

    ok, info = verify_certificate(cert)
    cert_sha256 = hashlib.sha256(cert_path.read_bytes()).hexdigest()
    script_sha256 = hashlib.sha256(Path(__file__).resolve().read_bytes()).hexdigest()

    print("=== Order-7 Case B Exact-Fraction SOS Verification ===")
    print(f"Certificate: {cert_path.name} (sha256={cert_sha256[:16]}...)")
    print(f"Basis graphs verified: {info['basis_count']}/107 (OEIS A006785(7) = 107)")
    print(f"Target edge density cap: {info['target_exact']} ({info['target_float']:.6f}) [Clebsch = 5/32 = 0.156250; PR #401030 = 0.171000]")
    print(f"Active certificate terms: 0 linear + {info['active_psd_count']} PSD blocks (total rank {info['total_rank']})")
    print(f"Finite-graph exact soundness audit: {info['benchmarks']}")
    print(f"Worst-case basis graph slack (H={info['worst_h']}): {info['min_slack_exact']} ({info['min_slack_float']:+.8e})")

    if not ok:
        print(f"VERIFICATION FAILED: {info['violation_count']} violations", file=sys.stderr)
        sys.exit(VIOLATION_EXIT_CODE)

    if args.write_constants:
        cpath = Path(args.write_constants)
        if not cpath.is_absolute():
            cpath = here / cpath
        manifest = {
            "script": "verify.py",
            "script_sha256": script_sha256,
            "certificate": cert_path.name,
            "certificate_sha256": cert_sha256,
            "constants": {
                "basis_count": str(info["basis_count"]),
                "bound_num": str(cert["target_bound_num"]),
                "bound_den": str(cert["target_bound_den"]),
                "bound_frac": info["target_exact"],
                "bound_decimal": f"{info['target_float']:.4f}",
                "active_psd": str(info["active_psd_count"]),
                "total_rank": str(info["total_rank"]),
                "min_slack_exact": info["min_slack_exact"],
                "min_slack_float": f"{info['min_slack_float']:.4e}",
            },
        }
        with open(cpath, "w", encoding="utf-8") as f:
            json.dump(manifest, f, indent=2)
        print(f"Wrote constants manifest: {cpath.name}")

    print("RESULT: EXACT_FRACTION_PASS (107/107 basis graphs strictly verified)")


if __name__ == "__main__":
    main()
