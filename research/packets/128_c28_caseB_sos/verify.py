#!/usr/bin/env python3
"""Pure-stdlib, exact-Fraction Gate-0 verifier for the Order-6 Case B Flag Algebra SOS certificate
proving 2500 * |E(G)| <= 396 * n^2 (e(G) <= 0.1584) for all finite triangle-free Case-B graphs
satisfying the Erdős #128 half-density hypothesis (50 * e(G[V']) > n^2 for all |V'| >= floor(n/2)).

Zero external dependencies (Python 3.9+ stdlib only); zero floating-point arithmetic in pass/fail
decisions (exact int/Fraction only; floats printed solely for human readability).
"""
import argparse
import hashlib
import itertools
import json
import os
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


def rooted_tf_flags(sigma, m):
    """Enumerate all canonical triangle-free flags on m vertices extending labeled root sigma."""
    r = len(sigma)
    k = m - r
    if k == 0:
        return [sigma], {0: 0}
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
        best = None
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
            if best is None or bits < best:
                best = bits
        lookup[best] = idx
    return cur, lookup


def sub_flag_idx(H, idx_list, r, m, perms_k, lookup):
    best = None
    for pt in perms_k:
        q = [idx_list[i] for i in range(r)] + [idx_list[i] for i in pt]
        bits = 0
        bit = 1
        for i in range(m):
            ri = H[q[i]]
            for j in range(max(i + 1, r), m):
                if ri[q[j]]:
                    bits |= bit
                bit <<= 1
        if best is None or bits < best:
            best = bits
    return lookup[best]


def build_exact_active_evaluators(basis, active_lin_names, active_psd_names):
    """Build exact Fraction evaluations ONLY for the active linear constraints and active PSD blocks
    referenced in the certificate, directly from the 720 permutations of Fin 6 (zero floats!).
    """
    n_b = len(basis)
    perms6 = list(itertools.permutations(range(6)))
    s1 = ((0,),)
    s2_ne = ((0, 0), (0, 0))
    s2_e = ((0, 1), (1, 0))
    tf3 = canonical_tf_graphs(3)
    tf4 = canonical_tf_graphs(4)

    lin_map = {}

    # Check which linear families are needed
    need_D1 = any(nm.startswith("D1_lin_") for nm in active_lin_names)
    need_Bs = any(nm.startswith("Bsize_lin_") for nm in active_lin_names)
    need_P1 = any(nm.startswith("P1_lin_") for nm in active_lin_names)
    need_PsiB = any(nm.startswith("PsiB_lin_") for nm in active_lin_names)
    need_PhiB = any(nm.startswith("PhiB_lin_") for nm in active_lin_names)
    need_Psi1 = any(nm.startswith("Psi1_lin_") for nm in active_lin_names)

    if need_D1:
        fl, lk = rooted_tf_flags(s1, 5)
        pk = list(itertools.permutations(range(1, 5)))
        acc = [[0] * n_b for _ in range(len(fl))]
        for h_idx, H in enumerate(basis):
            for p in perms6:
                fi = sub_flag_idx(H, (p[0], p[2], p[3], p[4], p[5]), 1, 5, pk, lk)
                acc[fi][h_idx] += (2 - 5 * H[p[0]][p[1]])
        for fi in range(len(fl)):
            nm = f"D1_lin_{fi}"
            if nm in active_lin_names:
                lin_map[nm] = [Fraction(v, 3600) for v in acc[fi]]

    if need_Bs:
        fl, lk = rooted_tf_flags(s2_ne, 5)
        pk = list(itertools.permutations(range(2, 5)))
        acc = [[0] * n_b for _ in range(len(fl))]
        for h_idx, H in enumerate(basis):
            for p in perms6:
                u, v, w = p[0], p[1], p[2]
                if H[u][v]:
                    continue
                fi = sub_flag_idx(H, (u, v, p[3], p[4], p[5]), 2, 5, pk, lk)
                inU = 1 if (H[u][w] or H[v][w]) else 0
                acc[fi][h_idx] += (1 - 2 * inU)
        for fi in range(len(fl)):
            nm = f"Bsize_lin_{fi}"
            if nm in active_lin_names:
                lin_map[nm] = [Fraction(v, 1440) for v in acc[fi]]

    if need_P1:
        acc = [[0] * n_b for _ in range(2)]
        for h_idx, H in enumerate(basis):
            for p in perms6:
                u, z1, z2, x, y, t = p
                fi = H[u][t]
                d1, d2 = H[u][z1], H[u][z2]
                val = -4 * (1 - d1) * (1 - d2)
                if H[x][y]:
                    ux, uy = H[u][x], H[u][y]
                    if ux == 1 and uy == 0:
                        val += 100 * (1 - 2 * d1) * (1 - d2)
                    elif ux == 0 and uy == 0:
                        val += 25 * (1 - 2 * d1) * (1 - 2 * d2)
                acc[fi][h_idx] += val
        for fi in range(2):
            nm = f"P1_lin_{fi}"
            if nm in active_lin_names:
                lin_map[nm] = [Fraction(v, 200 * 720) for v in acc[fi]]

    if need_PsiB:
        fl, lk = rooted_tf_flags(s2_ne, 4)
        pk = list(itertools.permutations(range(2, 4)))
        acc = [[0] * n_b for _ in range(len(fl))]
        for h_idx, H in enumerate(basis):
            for p in perms6:
                u, v, x, y, t1, t2 = p
                if H[u][v]:
                    continue
                if not H[u][x] and not H[v][x] and not H[u][y] and not H[v][y]:
                    fi = sub_flag_idx(H, (u, v, t1, t2), 2, 4, pk, lk)
                    acc[fi][h_idx] += (25 * H[x][y] - 4)
        for fi in range(len(fl)):
            nm = f"PsiB_lin_{fi}"
            if nm in active_lin_names:
                lin_map[nm] = [Fraction(v, 50 * 720) for v in acc[fi]]

    if need_PhiB:
        acc = [0] * n_b
        for h_idx, H in enumerate(basis):
            tot = 0
            for p in perms6:
                u, v, z1, z2, x, y = p
                if H[u][v]:
                    continue
                s1v = 1 if (H[u][z1] or H[v][z1]) else 0
                s2v = 1 if (H[u][z2] or H[v][z2]) else 0
                val = -4 * (1 - s1v) * (1 - s2v)
                if H[x][y]:
                    xU = 1 if (H[u][x] or H[v][x]) else 0
                    yU = 1 if (H[u][y] or H[v][y]) else 0
                    if xU and yU:
                        val += 100 * (1 - s1v) * (1 - s2v)
                    elif xU and not yU:
                        val += 100 * (1 - s1v) * (1 - 2 * s2v)
                    elif (not xU) and (not yU):
                        val += 25 * (1 - 2 * s1v) * (1 - 2 * s2v)
                tot += val
            acc[h_idx] = tot
        if "PhiB_lin_0" in active_lin_names:
            lin_map["PhiB_lin_0"] = [Fraction(v, 200 * 720) for v in acc]

    if need_Psi1:
        fl, lk = rooted_tf_flags(s1, 4)
        pk = list(itertools.permutations(range(1, 4)))
        acc = [[0] * n_b for _ in range(len(fl))]
        for h_idx, H in enumerate(basis):
            for p in perms6:
                u, x, y, t1, t2, t3 = p
                if not H[u][x] and not H[u][y]:
                    fi = sub_flag_idx(H, (u, t1, t2, t3), 1, 4, pk, lk)
                    acc[fi][h_idx] += (25 * H[x][y] - 4)
        for fi in range(len(fl)):
            nm = f"Psi1_lin_{fi}"
            if nm in active_lin_names:
                lin_map[nm] = [Fraction(v, 50 * 720) for v in acc[fi]]

    # Build active PSD blocks
    def build_psd(r, m, sigma, w_fn, w_den):
        k = m - r
        fl, lk = rooted_tf_flags(sigma, m)
        F = len(fl)
        pk = list(itertools.permutations(range(r, m)))
        sp = [(i, j, sigma[i][j]) for i in range(r) for j in range(i + 1, r)]
        denom = 2 * 720 * w_den
        out = []
        for H in basis:
            mat = [[0] * F for _ in range(F)]
            for p in perms6:
                ok = True
                for i, j, val in sp:
                    if H[p[i]][p[j]] != val:
                        ok = False
                        break
                if not ok:
                    continue
                w = w_fn(H, p)
                if w == 0:
                    continue
                f1 = sub_flag_idx(H, p[:r] + p[r:r + k], r, m, pk, lk)
                f2 = sub_flag_idx(H, p[:r] + p[r + k:r + 2 * k], r, m, pk, lk)
                mat[f1][f2] += w
            out.append([[Fraction(mat[i][j] + mat[j][i], denom) for j in range(F)] for i in range(F)])
        return out

    psd_specs = {
        "SOS_r0_m3": (0, 3, (), lambda H, p: 1, 1),
        "SOS_r1_m3": (1, 3, s1, lambda H, p: 1, 1),
        "SOS_r2ne_m4": (2, 4, s2_ne, lambda H, p: 1, 1),
        "SOS_r2e_m4": (2, 4, s2_e, lambda H, p: 1, 1),
        "WSOS_D1_r1_m3": (1, 3, s1, lambda H, p: 2 - 5 * H[p[0]][p[5]], 5),
        "WSOS_PsiB_r2ne_m3": (
            2, 3, s2_ne,
            lambda H, p: (25 * H[p[4]][p[5]] - 4) if (not H[p[0]][p[4]] and not H[p[1]][p[4]] and not H[p[0]][p[5]] and not H[p[1]][p[5]]) else 0,
            50,
        ),
        "WSOS_Psi1_r2ne_m3": (
            2, 3, s2_ne,
            lambda H, p: (25 * H[p[4]][p[5]] - 4) if (not H[p[0]][p[4]] and not H[p[0]][p[5]]) else 0,
            50,
        ),
        "WSOS_Psi1_r2e_m3": (
            2, 3, s2_e,
            lambda H, p: (25 * H[p[4]][p[5]] - 4) if (not H[p[0]][p[4]] and not H[p[0]][p[5]]) else 0,
            50,
        ),
    }
    for idx, s4 in enumerate(tf4):
        psd_specs[f"SOS_r4_{idx}_m5"] = (4, 5, s4, lambda H, p: 1, 1)
    for idx, s3 in enumerate(tf3):
        for j in range(3):
            psd_specs[f"WSOS_D1_r3_{idx}_v{j}"] = (3, 4, s3, lambda H, p, j=j: 2 - 5 * H[p[j]][p[5]], 5)
        for a in range(3):
            for b in range(a + 1, 3):
                if s3[a][b] == 0:
                    psd_specs[f"WSOS_Bsize_r3_{idx}_{a}{b}"] = (
                        3, 4, s3,
                        lambda H, p, a=a, b=b: 1 - 2 * (1 if (H[p[a]][p[5]] or H[p[b]][p[5]]) else 0),
                        2,
                    )

    psd_map = {}
    for nm in active_psd_names:
        if nm not in psd_specs:
            raise ValueError(f"Unknown PSD block name in certificate: {nm}")
        psd_map[nm] = build_psd(*psd_specs[nm])

    return lin_map, psd_map


def graph_key(H):
    """Canonical isomorphism key for an n x n 0/1 adjacency tuple."""
    n = len(H)
    degs = tuple(sorted(sum(r) for r in H))
    groups = defaultdict(list)
    for v in range(n):
        groups[sum(H[v])].append(v)
    ordered = [groups[d] for d in sorted(groups.keys())]
    best = None
    for gp in itertools.product(*(itertools.permutations(g) for g in ordered)):
        p = [v for g in gp for v in g]
        bits = 0
        bit = 1
        for i in range(n):
            ri = H[p[i]]
            for j in range(i + 1, n):
                if ri[p[j]]:
                    bits |= bit
                bit <<= 1
        if best is None or bits < best:
            best = bits
    return (degs, best)


def exact_petersen_soundness_check(basis, lin_map, psd_map, active_lin, active_psd):
    """Independently compute the exact with-replacement 6-tuple distribution p(Petersen)
    (via all C(15, 6) = 5,005 multisets in pure integer arithmetic) and verify that:
      - e(Petersen) == 3/20 (exact)
      - every active linear term evaluates to >= 0 on p(Petersen)
      - every active PSD quadratic form evaluates to >= 0 on p(Petersen)
    This guards against any sign or scaling error in the constraint evaluators.
    """
    import math
    verts = list(itertools.combinations(range(5), 2))
    A = [[1 if set(verts[i]).isdisjoint(verts[j]) else 0 for j in range(10)] for i in range(10)]
    key_to_idx = {graph_key(H): idx for idx, H in enumerate(basis)}
    counts = [0] * len(basis)
    fact6 = 720
    for comb in itertools.combinations_with_replacement(range(10), 6):
        denom = 1
        run = 1
        for i in range(1, 6):
            if comb[i] == comb[i - 1]:
                run += 1
            else:
                denom *= math.factorial(run)
                run = 1
        denom *= math.factorial(run)
        wt = fact6 // denom
        sub = tuple(tuple(A[u][v] for v in comb) for u in comb)
        counts[key_to_idx[graph_key(sub)]] += wt
    tot = 10 ** 6
    if sum(counts) != tot:
        return False, "Petersen multiset weight sum mismatch"
    p_pet = [Fraction(c, tot) for c in counts]
    ev = [Fraction(sum(sum(r) for r in H), 2 * 30) for H in basis]
    e_pet = sum(ev[h] * p_pet[h] for h in range(38))
    if e_pet != Fraction(3, 20):
        return False, f"Expected e(Petersen)=3/20, got {e_pet}"
    for item in active_lin:
        val = sum(lin_map[item["name"]][h] * p_pet[h] for h in range(38))
        if val < 0:
            return False, f"Petersen violated linear constraint {item['name']}: {val}"
    for blk in active_psd:
        Me = psd_map[blk["name"]]
        F = len(Me[0])
        for vec in blk["vecs"]:
            val = Fraction(0)
            for h in range(38):
                ph = p_pet[h]
                if ph == 0:
                    continue
                Me_h = Me[h]
                q_h = Fraction(0)
                for a in range(F):
                    va = int(vec[a])
                    if va == 0:
                        continue
                    row_a = Me_h[a]
                    for b in range(F):
                        vb = int(vec[b])
                        if vb != 0 and row_a[b] != 0:
                            q_h += va * vb * row_a[b]
                val += ph * q_h
            if val < 0:
                return False, f"Petersen violated PSD block {blk['name']}: {val}"
    return True, f"e(Petersen)={e_pet} (0.150000), all {len(active_lin)} lin & {len(active_psd)} PSD blocks >= 0"


def verify_certificate(cert, target_bound=None, check_petersen=True):
    """Verify exact Fraction positivity of the SOS identity across all 38 triangle-free graphs on Fin 6.
    Returns (ok, details_dict). Never uses floating point for pass/fail!
    """
    basis = canonical_tf_graphs(6)
    if len(basis) != 38:
        return False, {"reason": f"Expected 38 basis graphs, got {len(basis)}"}

    if target_bound is None:
        target = Fraction(int(cert["target_bound_num"]), int(cert["target_bound_den"]))
    else:
        target = target_bound

    D_lam = int(cert["D_lam"])
    D_v = int(cert["D_v"])
    if D_lam <= 0 or D_v <= 0:
        return False, {"reason": "Non-positive certificate denominator"}

    active_lin = cert["active_lin"]
    active_psd = cert["active_psd"]

    # Check nonnegativity of all linear weights
    for item in active_lin:
        if int(item["weight"]) < 0:
            return False, {"reason": f"Negative linear weight on {item['name']}"}

    lin_names = {item["name"] for item in active_lin}
    psd_names = {item["name"] for item in active_psd}
    lin_map, psd_map = build_exact_active_evaluators(basis, lin_names, psd_names)

    pet_msg = "skipped"
    if check_petersen:
        pet_ok, pet_msg = exact_petersen_soundness_check(basis, lin_map, psd_map, active_lin, active_psd)
        if not pet_ok:
            return False, {"reason": f"Petersen soundness failed: {pet_msg}"}

    ev = [Fraction(sum(sum(r) for r in H), 2 * 30) for H in basis]

    min_slack = None
    worst_h = -1
    violations = []
    D_v_sq = Fraction(D_v * D_v)
    total_rank = 0
    for blk in active_psd:
        total_rank += len(blk["vecs"])

    for h in range(38):
        lhs = ev[h]
        for item in active_lin:
            w = int(item["weight"])
            lhs += Fraction(w, D_lam) * lin_map[item["name"]][h]
        for blk in active_psd:
            Me_h = psd_map[blk["name"]][h]
            F = len(Me_h)
            q_acc = Fraction(0)
            for vec in blk["vecs"]:
                if len(vec) != F:
                    return False, {"reason": f"Dimension mismatch in block {blk['name']}"}
                for a in range(F):
                    va = int(vec[a])
                    if va == 0:
                        continue
                    row_a = Me_h[a]
                    for b in range(F):
                        vb = int(vec[b])
                        if vb != 0 and row_a[b] != 0:
                            q_acc += va * vb * row_a[b]
            lhs += q_acc / D_v_sq
        slack = target - lhs
        if min_slack is None or slack < min_slack:
            min_slack = slack
            worst_h = h
        if slack < 0:
            violations.append((h, slack))

    ok = (len(violations) == 0)
    return ok, {
        "basis_count": 38,
        "target_exact": f"{target.numerator}/{target.denominator}",
        "target_float": float(target),
        "active_lin_count": len(active_lin),
        "active_psd_count": len(active_psd),
        "total_rank": total_rank,
        "min_slack_exact": f"{min_slack.numerator}/{min_slack.denominator}",
        "min_slack_float": float(min_slack),
        "worst_h": worst_h,
        "violation_count": len(violations),
        "petersen_soundness": pet_msg,
    }


def run_self_test(cert):
    """Direction-aware self-test invoking the real verify_certificate() entry point:
    1. Planted violation: tighten target bound downward from 396/2500 (0.1584) to 395/2500 (0.1580 < 0.158339) -> must FAIL with code 10 + VIOLATION:.
    2. Positive control: restore 396/2500 (0.1584) -> must PASS with code 0 + CONTROL_OK.
    """
    planted_target = Fraction(395, 2500)
    ok_bad, info_bad = verify_certificate(cert, target_bound=planted_target, check_petersen=False)
    if ok_bad:
        print("SELF_TEST_FAIL: planted tightened bound 395/2500 unexpectedly passed!", file=sys.stderr)
        sys.exit(1)
    print(
        f"VIOLATION: planted_tightened_bound={info_bad['target_exact']} ({info_bad['target_float']:.6f}) "
        f"failed on {info_bad['violation_count']}/38 basis graphs, "
        f"min_slack={info_bad['min_slack_exact']} ({info_bad['min_slack_float']:+.6e})"
    )

    ok_good, info_good = verify_certificate(cert, target_bound=None)
    if not ok_good:
        print(f"SELF_TEST_FAIL: positive control failed: {info_good}", file=sys.stderr)
        sys.exit(1)
    print(
        f"CONTROL_OK: restored bound {info_good['target_exact']} ({info_good['target_float']:.6f}) "
        f"passed all 38/38 basis graphs with min_slack={info_good['min_slack_exact']} ({info_good['min_slack_float']:+.6e})"
    )
    sys.exit(VIOLATION_EXIT_CODE)


def main():
    parser = argparse.ArgumentParser(description="Verify exact-Fraction Order-6 Case B SOS certificate.")
    parser.add_argument("--cert", default="cert_caseB_n6_396_2500.json", help="Certificate JSON path")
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

    print(f"=== Order-6 Case B Exact-Fraction SOS Verification ===")
    print(f"Certificate: {cert_path.name} (sha256={cert_sha256[:16]}...)")
    print(f"Basis graphs verified: {info['basis_count']}/38 (OEIS A006785(6) = 38)")
    print(f"Target edge density cap: {info['target_exact']} ({info['target_float']:.6f}) [vs PR #401030: 171/1000 = 0.171000]")
    print(f"Active certificate terms: {info['active_lin_count']} linear + {info['active_psd_count']} PSD blocks (total rank {info['total_rank']})")
    print(f"Petersen exact soundness audit: {info['petersen_soundness']}")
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
                "active_lin": str(info["active_lin_count"]),
                "active_psd": str(info["active_psd_count"]),
                "total_rank": str(info["total_rank"]),
                "min_slack_exact": info["min_slack_exact"],
                "min_slack_float": f"{info['min_slack_float']:.4e}",
            },
        }
        with open(cpath, "w", encoding="utf-8") as f:
            json.dump(manifest, f, indent=2)
        print(f"Wrote constants manifest: {cpath.name}")

    print("RESULT: EXACT_FRACTION_PASS (38/38 basis graphs strictly verified)")


if __name__ == "__main__":
    main()
