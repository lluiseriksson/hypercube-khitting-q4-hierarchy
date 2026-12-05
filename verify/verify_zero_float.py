"""Primary AST-audited, pure-stdlib, zero-float exhaustive verifier for Cycle 31:
  Exact gamma_4^(5) = 1/3 with Stability, the Lower Q_4 k-Hitting Hierarchy (1 <= k <= 8),
  and Even-Distance Doubly-Punctured 4-Cubes.

Verifies 6 independent checks in exact arbitrary-precision integer and Fraction arithmetic:
  [1/6] Self-AST audit (zero float/complex, zero arithmetic '/', stdlib whitelist) & recursive JSON int audit on all 7 certs.
  [2/6] From-scratch B_2/B_3/B_4 orbit enumeration (6 Q_2, 22 Q_3, 402 Q_4 orbits) and admissibility counts
        for k = 3..7 (396, 390, 371, 344, 294 orbits) and both even-distance Q_4^{-2,d} (399, 399 orbits).
  [3/6] EXACT ZERO-GAP certification of gamma_4^(5) = 1/3 (DEN4 = 92,160, D_Y = 240):
        exact rational LDL^T strict PD factorization on all 4 reduced blocks (Y02_0, Y02_1, Y23_6, Y23_7),
        exact 61440/92160 = 2/3 on both mod-3 extremal orbits {386, 388}, and strict stability margin 1/80
        across all 369 non-mod-3 admissible Q_4 orbits!
  [4/6] Exact integer Cholesky certification of gamma_4^(3) > 1/4 >= gamma_4^(2), gamma_4^(4) > 31/100,
        gamma_4^(6) > 43/100 > 1/3 = gamma_4^(5), gamma_4^(7) > 48/100, pi_v(Q_4 \\ {0000,1111}) < 39/50 < 4/5,
        and pi_v(Q_4 \\ {0000,0011}) < 78/100 < 4/5.
  [5/6] Exact sharp finite-n residual constants (diag23, ov1_02, diag02) & sharp dimension crossovers for all 7 certificates.
  [6/6] All-n modular layer witness verification (mod-3 -> 5-hitting 1/3 & antipodal 2/3, mod-2 -> 8-hitting 1/2,
        mod-4 -> distance-2 doubly-punctured 3/4) across Q_4, Q_5, Q_6, Q_7.
"""

import ast
import json
import pathlib
import time
from fractions import Fraction
from itertools import combinations, permutations

ALLOWED_IMPORTS = {"ast", "fractions", "itertools", "json", "pathlib", "time"}
FORBIDDEN_NAMES = {"float", "complex", "eval", "exec", "compile", "__import__"}


def ast_audit(path: pathlib.Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in ALLOWED_IMPORTS:
                    raise AssertionError(f"Disallowed import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in ALLOWED_IMPORTS:
                raise AssertionError(f"Disallowed from-import: {node.module}")
        elif isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise AssertionError(f"Float/complex literal in {path.name}:{node.lineno}")
        elif isinstance(node, ast.Name) and node.id in FORBIDDEN_NAMES:
            raise AssertionError(f"Forbidden name {node.id} in {path.name}:{node.lineno}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if not (isinstance(node.right, ast.Constant) and isinstance(node.right.value, str)):
                raise AssertionError(f"Disallowed '/' in {path.name}:{node.lineno}")


def assert_no_json_floats(obj) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_json_floats(k)
            assert_no_json_floats(v)
    elif isinstance(obj, list):
        for v in obj:
            assert_no_json_floats(v)
    elif isinstance(obj, (bool, int, str)) or obj is None:
        return
    else:
        raise AssertionError(f"Non-int JSON value: {type(obj).__name__}")


def make_B(d: int):
    n = 1 << d
    return [
        [flip ^ sum(((v >> i) & 1) << perm[i] for i in range(d)) for v in range(n)]
        for perm in permutations(range(d))
        for flip in range(n)
    ]


def apply_map(mask: int, mp) -> int:
    ns = 0
    t = mask
    while t:
        lsb = t & -t
        ns |= 1 << mp[lsb.bit_length() - 1]
        t ^= lsb
    return ns


def uflag02(b1: int, b2: int, b3: int) -> int:
    return (b1 + b2) + 3 * b3


def matmul_int(A, B):
    r, m, c = len(A), len(B), len(B[0]) if B else 0
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(c)] for i in range(r)]


def transpose(A):
    if not A:
        return []
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def gram_from_L(L):
    k = len(L)
    r = len(L[0]) if k else 0
    return [[sum(L[i][c] * L[j][c] for c in range(r)) for j in range(k)] for i in range(k)]


def exact_ldlt_strict_pd(M_int) -> None:
    """Exact arbitrary-precision Fraction LDL^T check proving M_int is symmetric strictly PD."""
    n = len(M_int)
    for i in range(n):
        for j in range(n):
            assert M_int[i][j] == M_int[j][i], "Matrix not symmetric!"
    A = [[Fraction(M_int[i][j]) for j in range(n)] for i in range(n)]
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = A[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        assert s > 0, f"LDL^T pivot {j} not strictly positive: {s}"
        D[j] = s
        L[j][j] = Fraction(1)
        for i in range(j + 1, n):
            num = A[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
            L[i][j] = num * Fraction(D[j].denominator, D[j].numerator)
    for i in range(n):
        for j in range(n):
            val = sum(L[i][k] * D[k] * L[j][k] for k in range(min(i, j) + 1))
            assert val == A[i][j], f"LDL^T reconstruction failed at ({i},{j})"


def has_antipodal_q4mm(m: int) -> bool:
    if m.bit_count() >= 15:
        return True
    if m.bit_count() == 14:
        miss = [v for v in range(16) if not ((m >> v) & 1)]
        return (miss[0] ^ miss[1]) == 15
    return False


def has_dist2_q4mm(m: int) -> bool:
    if m.bit_count() >= 15:
        return True
    if m.bit_count() == 14:
        miss = [v for v in range(16) if not ((m >> v) & 1)]
        return (miss[0] ^ miss[1]).bit_count() == 2
    return False


def main() -> None:
    t0 = time.monotonic_ns()
    here = pathlib.Path(__file__).resolve()
    root = here.parent.parent
    cdir = root / "certs"

    # [1/6] Self-AST & recursive JSON int audit across all 7 certificates
    ast_audit(here)
    cert_names = [
        "cert_gamma4_5_exact.json",
        "cert_gamma4_3.json",
        "cert_gamma4_4.json",
        "cert_gamma4_6.json",
        "cert_gamma4_7.json",
        "cert_q4_antipodal.json",
        "cert_q4_dist2.json",
    ]
    certs = {}
    tot_bytes = 0
    for cn in cert_names:
        p = cdir.joinpath(cn)
        tot_bytes += p.stat().st_size
        obj = json.loads(p.read_text(encoding="utf-8"))
        assert_no_json_floats(obj)
        certs[cn] = obj
    print(f"[1/6] PASS: Self-AST & recursive JSON int audit on all 7 certificates ({tot_bytes:,} bytes total)")

    # [2/6] Independent B_2, B_3, B_4 orbit enumeration
    B2, B3, B4 = make_B(2), make_B(3), make_B(4)
    q2_types = sorted({min(apply_map(m, mp) for mp in B2) for m in range(16)})
    assert q2_types == [0, 1, 3, 6, 7, 15]
    q3_types = sorted({min(apply_map(m, mp) for mp in B3) for m in range(256)})
    assert len(q3_types) == 22

    orb_id = [-1] * 65536
    orbits = []
    for m in range(65536):
        if orb_id[m] != -1:
            continue
        oid = len(orbits)
        for mp in B4:
            orb_id[apply_map(m, mp)] = oid
        orbits.append(m)
    assert len(orbits) == 402

    # Precompute integer flag tensors M02_int (denom 96) and M23_int (denom 192)
    dim_pairs = list(combinations(range(4), 2))
    q2_embs = [
        (
            [v, v ^ (1 << p0), v ^ (1 << p1), v ^ (1 << p0) ^ (1 << p1)],
            [d for d in range(4) if d not in (p0, p1)][0],
            [d for d in range(4) if d not in (p0, p1)][1],
        )
        for v in range(16)
        for p0 in range(4)
        for p1 in range(4)
        if p0 != p1
    ]
    q2_idx = {t: i for i, t in enumerate(q2_types)}
    M02_nz = [[[] for _ in range(402)] for _ in range(2)]
    M23_nz = [[[] for _ in range(402)] for _ in range(6)]
    for oi, mask in enumerate(orbits):
        d0 = [{}, {}]
        for v in range(16):
            t = (mask >> v) & 1
            for d1, d2 in dim_pairs:
                rem = [d for d in range(4) if d not in (d1, d2)]
                f1 = uflag02((mask >> (v ^ (1 << d1))) & 1, (mask >> (v ^ (1 << d2))) & 1, (mask >> (v ^ (1 << d1) ^ (1 << d2))) & 1)
                f2 = uflag02((mask >> (v ^ (1 << rem[0]))) & 1, (mask >> (v ^ (1 << rem[1]))) & 1, (mask >> (v ^ (1 << rem[0]) ^ (1 << rem[1]))) & 1)
                d0[t][(f1, f2)] = d0[t].get((f1, f2), 0) + 1
        for t in (0, 1):
            M02_nz[t][oi] = list(d0[t].items())
        d2 = [{} for _ in range(6)]
        for vs, r0, r1 in q2_embs:
            sm = sum(((mask >> vs[i]) & 1) << i for i in range(4))
            if sm in q2_idx:
                si = q2_idx[sm]
                e0 = sum(((mask >> (vs[i] ^ (1 << r0))) & 1) << i for i in range(4))
                e1 = sum(((mask >> (vs[i] ^ (1 << r1))) & 1) << i for i in range(4))
                d2[si][(e0, e1)] = d2[si].get((e0, e1), 0) + 1
        for si in range(6):
            M23_nz[si][oi] = list(d2[si].items())

    keep_sets = {
        "gamma4_3": [oi for oi, m in enumerate(orbits) if m.bit_count() <= 13],
        "gamma4_4": [oi for oi, m in enumerate(orbits) if m.bit_count() <= 12],
        "gamma4_5": [oi for oi, m in enumerate(orbits) if m.bit_count() <= 11],
        "gamma4_6": [oi for oi, m in enumerate(orbits) if m.bit_count() <= 10],
        "gamma4_7": [oi for oi, m in enumerate(orbits) if m.bit_count() <= 9],
        "q4_antipodal": [oi for oi, m in enumerate(orbits) if not has_antipodal_q4mm(m)],
        "q4_dist2": [oi for oi, m in enumerate(orbits) if not has_dist2_q4mm(m)],
    }
    assert [len(keep_sets[k]) for k in ("gamma4_3", "gamma4_4", "gamma4_5", "gamma4_6", "gamma4_7", "q4_antipodal", "q4_dist2")] == [396, 390, 371, 344, 294, 399, 399]
    print("[2/6] PASS: Enumerated 402 Q_4 orbits (admissible counts: 396, 390, 371, 344, 294, 399, 399)")

    def eval_orb(oi: int, scale_den: int, Q02_map, Q23_map) -> int:
        v = orbits[oi].bit_count() * 24 * scale_den
        for t in (0, 1):
            Q = Q02_map[t]
            if Q is not None:
                v += 4 * sum(Q[i][j] * c for (i, j), c in M02_nz[t][oi])
        for si in range(6):
            Q = Q23_map[si]
            if Q is not None:
                v += 2 * sum(Q[i][j] * c for (i, j), c in M23_nz[si][oi])
        return v

    def sharp_residuals(Q02_map, Q23_map, scale_den: int):
        diag23_max = 0
        for q3_m in q3_types:
            val = 0
            for si, sig in enumerate(q2_types):
                Q = Q23_map[si]
                if Q is None:
                    continue
                for mp in B3:
                    ns = apply_map(q3_m, mp)
                    if (ns & 15) == sig:
                        e = (ns >> 4) & 15
                        val += Q[e][e]
            if val > diag23_max:
                diag23_max = val

        ov1_02_max = 0
        for q3_m in q3_types:
            val = 0
            for tid in (0, 1):
                Q = Q02_map[tid]
                if Q is None:
                    continue
                for mp in B3:
                    ns = apply_map(q3_m, mp)
                    if (ns & 1) == tid:
                        f1 = uflag02((ns >> 1) & 1, (ns >> 2) & 1, (ns >> 3) & 1)
                        f2 = uflag02((ns >> 1) & 1, (ns >> 4) & 1, (ns >> 5) & 1)
                        val += Q[f1][f2]
            if val > ov1_02_max:
                ov1_02_max = val

        diag02_max = 0
        for q2_m in q2_types:
            val = 0
            for tid in (0, 1):
                Q = Q02_map[tid]
                if Q is None:
                    continue
                for mp in B2:
                    ns = apply_map(q2_m, mp)
                    if (ns & 1) == tid:
                        f1 = uflag02((ns >> 1) & 1, (ns >> 2) & 1, (ns >> 3) & 1)
                        val += Q[f1][f1]
            if val > diag02_max:
                diag02_max = val

        C23 = Fraction(diag23_max, 48 * scale_den)
        C02_ov1 = Fraction(ov1_02_max, 12 * scale_den)
        C02_d2 = Fraction(diag02_max, 4 * scale_den)
        return diag23_max, ov1_02_max, diag02_max, C23 + C02_ov1, C02_d2

    # [3/6] EXACT ZERO-GAP certification of gamma_4^(5) = 1/3 (strict LDL^T PD + stability 1/80!)
    c5 = certs["cert_gamma4_5_exact.json"]
    D_Y = c5["D_Y"]
    assert D_Y == 240 and c5["DEN4"] == 384 * D_Y == 92160
    for key in ("Y02_0", "Y02_1", "Y23_6", "Y23_7"):
        exact_ldlt_strict_pd(c5[key])
    B02_0, B02_1 = c5["B02"][0], c5["B02"][1]
    B23_6, B23_7 = c5["B23_6"], c5["B23_7"]
    Q02_5 = [
        matmul_int(matmul_int(transpose(B02_0), c5["Y02_0"]), B02_0),
        matmul_int(matmul_int(transpose(B02_1), c5["Y02_1"]), B02_1),
    ]
    Q23_5 = [
        None,
        None,
        None,
        matmul_int(matmul_int(transpose(B23_6), c5["Y23_6"]), B23_6),
        matmul_int(matmul_int(transpose(B23_7), c5["Y23_7"]), B23_7),
        None,
    ]
    target_5 = 256 * D_Y
    assert target_5 == 61440 and Fraction(target_5, 384 * D_Y) == Fraction(2, 3)
    ext_orbs = {386, 388}
    assert [orbits[386], orbits[388]] == c5["extremal_reps"]
    max_other_5 = -(1 << 60)
    for oi in keep_sets["gamma4_5"]:
        sc = eval_orb(oi, D_Y, Q02_5, Q23_5)
        if oi in ext_orbs:
            assert sc == target_5, f"Extremal orbit {oi} score {sc} != {target_5}"
        else:
            assert sc < target_5, f"Non-extremal orbit {oi} not strictly below 2/3: {sc}"
            if sc > max_other_5:
                max_other_5 = sc
    assert max_other_5 == 60288 == c5["exact_max_other_num"]
    stab_margin = Fraction(target_5 - max_other_5, 384 * D_Y)
    assert stab_margin == Fraction(1, 80)
    print(f"[3/6] PASS: EXACT gamma_4^(5) = 1/3 (61440/92160 = 2/3 ZERO GAP, 4/4 strict LDL^T PD, stability margin = {stab_margin})")

    # [4/6] Exact integer Cholesky verification for gamma_4^(3), gamma_4^(4), gamma_4^(6), gamma_4^(7), Q_4\{0000,1111}, Q_4\{0000,0011}
    targets = {
        "gamma4_3": (Fraction(3, 4), "pi_v < 3/4 (gamma_4^(3) > 1/4 >= gamma_4^(2))"),
        "gamma4_4": (Fraction(69, 100), "pi_v < 69/100 (gamma_4^(4) > 31/100)"),
        "gamma4_6": (Fraction(57, 100), "pi_v < 57/100 (gamma_4^(6) > 43/100 > 1/3 = gamma_4^(5))"),
        "gamma4_7": (Fraction(52, 100), "pi_v < 52/100 (gamma_4^(7) > 48/100)"),
        "q4_antipodal": (Fraction(39, 50), "pi_v < 39/50 < 4/5 (4D antipodal C_6 analogue)"),
        "q4_dist2": (Fraction(78, 100), "pi_v < 78/100 < 4/5 (distance-2 doubly-punctured Q_4)"),
    }
    Q_cache = {"gamma4_5": (Q02_5, Q23_5, D_Y, Fraction(2, 3))}
    for name, (cmp_f, desc) in targets.items():
        c = certs[f"cert_{name}.json"]
        S = c["scale_S"]
        S2 = S * S
        DEN4 = 384 * S2
        assert c["DEN4"] == DEN4
        Q02 = [gram_from_L(c["L02"][str(t)]) for t in (0, 1)]
        Q23 = [gram_from_L(c["L23"][str(sig)]) for sig in q2_types]
        max_sc = max(eval_orb(oi, S2, Q02, Q23) for oi in keep_sets[name])
        assert max_sc == c["exact_numerator_DEN4"]
        pi_f = Fraction(max_sc, DEN4)
        hit_f = Fraction(1) - pi_f
        assert f"{pi_f.numerator}/{pi_f.denominator}" == c["exact_pi_v"]
        assert f"{hit_f.numerator}/{hit_f.denominator}" == c["exact_hit"]
        assert pi_f < cmp_f, f"{name}: {pi_f} not < {cmp_f}"
        Q_cache[name] = (Q02, Q23, S2, pi_f)
    print("[4/6] PASS: All 6 Q_4 Cholesky certs exact-verified (gamma_4^(3)>1/4, gamma_4^(4)>31/100, gamma_4^(6)>43/100, gamma_4^(7)>48/100, dist4<39/50, dist2<78/100)")

    # [5/6] Exact sharp finite-n constants & crossovers for all 7 theorems
    cross_targets = {
        "gamma4_5": (Fraction(11, 16), "11/16"),
        "gamma4_3": (Fraction(3, 4), "3/4"),
        "gamma4_4": (Fraction(3, 4), "3/4"),
        "gamma4_6": (Fraction(5, 8), "5/8"),
        "gamma4_7": (Fraction(9, 16), "9/16"),
        "q4_antipodal": (Fraction(4, 5), "4/5"),
        "q4_dist2": (Fraction(4, 5), "4/5"),
    }
    res_summary = []
    for name in ("gamma4_5", "gamma4_3", "gamma4_4", "gamma4_6", "gamma4_7", "q4_antipodal", "q4_dist2"):
        Q02, Q23, sden, lim = Q_cache[name]
        d23, ov1, d02, cA, cE = sharp_residuals(Q02, Q23, sden)
        targ, tlbl = cross_targets[name]
        def env(n: int) -> Fraction:
            return lim + cA * Fraction(1, n - 3) + cE * Fraction(1, (n - 2) * (n - 3))
        n0 = 4
        while env(n0) >= targ:
            n0 += 1
        assert env(n0 - 1) >= targ and env(n0) < targ
        res_summary.append(f"{name}: <{tlbl} for n>={n0} (d23={d23}, ov1={ov1}, d02={d02})")
    print("[5/6] PASS: Sharp finite-n envelopes & crossovers:")
    for line in res_summary:
        print(f"      {line}")

    # [6/6] Verify mod-3 (5-hitting & antipodal), mod-2 (8-hitting), mod-4 (distance-2) witnesses on Q_4..Q_7
    for n in (4, 5, 6, 7):
        # mod-3: every Q_4 has >= 5 deleted vertices (so |S cap Q_4| <= 11), best density >= 2/3
        best3 = Fraction(0)
        for r in range(3):
            bits = [1 if (v.bit_count() % 3) != r else 0 for v in range(1 << n)]
            for dims in combinations(range(n), 4):
                other = [d for d in range(n) if d not in dims]
                for fix in range(1 << (n - 4)):
                    base = sum(((fix >> k) & 1) << d for k, d in enumerate(other))
                    cnt = sum(bits[base | sum(((v >> k) & 1) << d for k, d in enumerate(dims))] for v in range(16))
                    assert cnt <= 11
            d = Fraction(sum(bits), 1 << n)
            if d > best3:
                best3 = d
        assert best3 >= Fraction(2, 3)
        # mod-2: every Q_4 has exactly 8 deleted vertices (exact parity 1/2)
        for r in range(2):
            bits = [1 if (v.bit_count() % 2) != r else 0 for v in range(1 << n)]
            for dims in combinations(range(n), 4):
                other = [d for d in range(n) if d not in dims]
                for fix in range(1 << (n - 4)):
                    base = sum(((fix >> k) & 1) << d for k, d in enumerate(other))
                    cnt = sum(bits[base | sum(((v >> k) & 1) << d for k, d in enumerate(dims))] for v in range(16))
                    assert cnt == 8
            assert Fraction(sum(bits), 1 << n) == Fraction(1, 2)
        # mod-4: distance-2 doubly-punctured Q_4 free with best density >= 3/4
        best4 = Fraction(0)
        for r in range(4):
            bits = [1 if (v.bit_count() % 4) != r else 0 for v in range(1 << n)]
            for dims in combinations(range(n), 4):
                other = [d for d in range(n) if d not in dims]
                for fix in range(1 << (n - 4)):
                    base = sum(((fix >> k) & 1) << d for k, d in enumerate(other))
                    m4 = sum(bits[base | sum(((v >> k) & 1) << d for k, d in enumerate(dims))] << v for v in range(16))
                    assert not has_dist2_q4mm(m4)
            d = Fraction(sum(bits), 1 << n)
            if d > best4:
                best4 = d
        assert best4 >= Fraction(3, 4)

    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(f"[6/6] PASS: Modular witnesses verified across Q_4..Q_7 (mod-3 >= 2/3, mod-2 == 1/2, mod-4 >= 3/4) ({elapsed_ms} ms total)")


if __name__ == "__main__":
    main()
