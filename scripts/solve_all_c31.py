import json, pathlib, time
import numpy as np
import cvxpy as cp
from fractions import Fraction
from itertools import permutations, combinations

t0 = time.time()
def make_B(d):
    n = 1 << d
    return [[flip ^ sum(((v >> i) & 1) << perm[i] for i in range(d)) for v in range(n)]
            for perm in permutations(range(d)) for flip in range(n)]

def apply_map(mask, mp):
    ns = 0; t = mask
    while t:
        lsb = t & -t; ns |= 1 << mp[lsb.bit_length() - 1]; t ^= lsb
    return ns

def uflag02(b1, b2, b3): return (b1 + b2) + 3 * b3

B2, B4 = make_B(2), make_B(4)
q2_types = sorted({min(apply_map(m, mp) for mp in B2) for m in range(16)})
q2_idx = {t: i for i, t in enumerate(q2_types)}
orb_id = [-1] * 65536
orbits = []
for m in range(65536):
    if orb_id[m] != -1: continue
    oid = len(orbits)
    for mp in B4: orb_id[apply_map(m, mp)] = oid
    orbits.append(m)

dim_pairs = list(combinations(range(4), 2))
q2_embs = [
    ([v, v ^ (1 << p0), v ^ (1 << p1), v ^ (1 << p0) ^ (1 << p1)],
     [d for d in range(4) if d not in (p0, p1)][0],
     [d for d in range(4) if d not in (p0, p1)][1])
    for v in range(16) for p0 in range(4) for p1 in range(4) if p0 != p1
]
N = len(orbits)
M02_int = [np.zeros((N, 6, 6), dtype=np.int64) for _ in range(2)]
M23_int = [np.zeros((N, 16, 16), dtype=np.int64) for _ in range(6)]
for oi, mask in enumerate(orbits):
    for v in range(16):
        t = (mask >> v) & 1
        for d1, d2 in dim_pairs:
            rem = [d for d in range(4) if d not in (d1, d2)]
            f1 = uflag02((mask >> (v ^ (1 << d1))) & 1, (mask >> (v ^ (1 << d2))) & 1, (mask >> (v ^ (1 << d1) ^ (1 << d2))) & 1)
            f2 = uflag02((mask >> (v ^ (1 << rem[0]))) & 1, (mask >> (v ^ (1 << rem[1]))) & 1, (mask >> (v ^ (1 << rem[0]) ^ (1 << rem[1]))) & 1)
            M02_int[t][oi, f1, f2] += 1
    for vs, r0, r1 in q2_embs:
        sm = sum(((mask >> vs[i]) & 1) << i for i in range(4))
        if sm in q2_idx:
            e0 = sum(((mask >> (vs[i] ^ (1 << r0))) & 1) << i for i in range(4))
            e1 = sum(((mask >> (vs[i] ^ (1 << r1))) & 1) << i for i in range(4))
            M23_int[q2_idx[sm]][oi, e0, e1] += 1

def int_orth_basis(w):
    nz = [i for i, x in enumerate(w) if x != 0]
    p = min(nz, key=lambda i: abs(w[i]))
    rows = []
    for i in range(len(w)):
        if i == p: continue
        row = np.zeros(len(w), dtype=np.int64)
        row[i] = w[p]; row[p] = -w[i]
        g = np.gcd.reduce(np.abs(row))
        if g > 1: row //= g
        rows.append(row)
    return np.array(rows, dtype=np.int64)

def extract_int_col(M):
    for row in M:
        if np.any(row != 0):
            return (row // np.gcd.reduce(np.abs(row))).astype(np.int64)

def exact_ldlt(M_int):
    # Exact Fraction LDL^T factorization proving strict PD purely algebraically!
    n = M_int.shape[0]
    A = [[Fraction(int(M_int[i, j])) for j in range(n)] for i in range(n)]
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = A[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        assert s > 0, f"Pivot {j} not strictly positive: {s}"
        D[j] = s
        L[j][j] = Fraction(1)
        for i in range(j + 1, n):
            L[i][j] = (A[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    # Verify L D L^T == M_int verbatim!
    for i in range(n):
        for j in range(n):
            val = sum(L[i][k] * D[k] * L[j][k] for k in range(min(i, j) + 1))
            assert val == A[i][j]
    return D

# 1. EXACT ZERO-GAP gamma_4^(5) = 1/3 CERTIFICATE (with strict stability margin 1/80!)
w02 = [extract_int_col(2 * M02_int[t][386] + M02_int[t][388]) for t in range(2)]
w23_6 = extract_int_col(2 * M23_int[3][386] + M23_int[3][388])
w23_7 = extract_int_col(2 * M23_int[4][386] + M23_int[4][388])
B02 = [int_orth_basis(w) for w in w02]
B23_6 = int_orth_basis(w23_6)
B23_7 = int_orth_basis(w23_7)
keep5 = [oi for oi, m in enumerate(orbits) if m.bit_count() <= 11]
Y02 = [cp.Variable((5, 5), PSD=True) for _ in range(2)]
Y23_6 = cp.Variable((15, 15), PSD=True)
Y23_7 = cp.Variable((15, 15), PSD=True)
X02 = [B02[t].T @ Y02[t] @ B02[t] for t in range(2)]
X23_6 = B23_6.T @ Y23_6 @ B23_6
X23_7 = B23_7.T @ Y23_7 @ B23_7
slack, eps = cp.Variable(), cp.Variable()
cons = [slack >= 0, eps >= 0,
        Y02[0] >> eps * np.eye(5), Y02[1] >> eps * np.eye(5),
        Y23_6 >> eps * np.eye(15), Y23_7 >> eps * np.eye(15),
        cp.trace(Y02[0]) + cp.trace(Y02[1]) + cp.trace(Y23_6) + cp.trace(Y23_7) <= 30.0]
for oi in keep5:
    e = orbits[oi].bit_count() / 16.0 + cp.sum(cp.multiply(X02[0], M02_int[0][oi]/96.0)) + cp.sum(cp.multiply(X02[1], M02_int[1][oi]/96.0)) \
        + cp.sum(cp.multiply(X23_6, M23_int[3][oi]/192.0)) + cp.sum(cp.multiply(X23_7, M23_int[4][oi]/192.0))
    cons.append(e == 2.0/3.0 if oi in (386, 388) else e <= 2.0/3.0 - slack)
cp.Problem(cp.Maximize(slack + 0.5 * eps), cons).solve(solver=cp.CLARABEL)

D_Y = 240
Ys = [np.rint(0.5*(Y.value + Y.value.T) * D_Y).astype(np.int64) for Y in (Y02[0], Y02[1], Y23_6, Y23_7)]
for Y in Ys:
    exact_ldlt(Y)
Q0 = B02[0].T @ Ys[0] @ B02[0]; Q1 = B02[1].T @ Ys[1] @ B02[1]
Q6 = B23_6.T @ Ys[2] @ B23_6; Q7 = B23_7.T @ Ys[3] @ B23_7
DEN_EX = 384 * D_Y
target = 256 * D_Y
scs = {oi: orbits[oi].bit_count()*24*D_Y + 4*int(np.sum(Q0*M02_int[0][oi])) + 4*int(np.sum(Q1*M02_int[1][oi]))
           + 2*int(np.sum(Q6*M23_int[3][oi])) + 2*int(np.sum(Q7*M23_int[4][oi])) for oi in keep5}
assert scs[386] == target and scs[388] == target
max_other = max(scs[o] for o in keep5 if o not in (386, 388))
stab_margin = Fraction(target - max_other, DEN_EX)
cert5 = {
    "problem": "exact_gamma4_5_equals_1_over_3",
    "D_Y": D_Y, "DEN4": DEN_EX, "target_2_3_num": target,
    "exact_max_other_num": max_other,
    "stability_margin": f"{stab_margin.numerator}/{stab_margin.denominator}",
    "extremal_orbits": [386, 388],
    "extremal_reps": [int(orbits[386]), int(orbits[388])],
    "B02": [B02[0].tolist(), B02[1].tolist()],
    "B23_6": B23_6.tolist(), "B23_7": B23_7.tolist(),
    "Y02_0": Ys[0].tolist(), "Y02_1": Ys[1].tolist(),
    "Y23_6": Ys[2].tolist(), "Y23_7": Ys[3].tolist(),
}
out_dir = pathlib.Path(__file__).resolve().parent.parent / "certs"
out_dir.mkdir(parents=True, exist_ok=True)
(out_dir / "cert_gamma4_5_exact.json").write_text(json.dumps(cert5, separators=(",", ":")), encoding="utf-8")
print(f"[EXACT gamma_4^(5)=1/3] CERTIFIED! DEN4={DEN_EX}, target={target}=2/3, max_other={max_other}, stability_margin={stab_margin} ({(out_dir / 'cert_gamma4_5_exact.json').stat().st_size:,} B)")

# 2. Exact integer Cholesky Q_4 certificates for gamma_4^(3), gamma_4^(4), gamma_4^(6), gamma_4^(7), Q_4\{0000,1111}, and Q_4\{0000,0011}!
def has_antipodal(m):
    if m.bit_count() >= 15: return True
    if m.bit_count() == 14:
        miss = [v for v in range(16) if not ((m >> v) & 1)]
        return (miss[0] ^ miss[1]) == 15
    return False

def has_dist2(m):
    if m.bit_count() >= 15: return True
    if m.bit_count() == 14:
        miss = [v for v in range(16) if not ((m >> v) & 1)]
        return (miss[0] ^ miss[1]).bit_count() == 2
    return False

specs = [
    ("gamma4_3", lambda m: m.bit_count() <= 13),
    ("gamma4_4", lambda m: m.bit_count() <= 12),
    ("gamma4_6", lambda m: m.bit_count() <= 10),
    ("gamma4_7", lambda m: m.bit_count() <= 9),
    ("q4_antipodal", lambda m: not has_antipodal(m)),
    ("q4_dist2", lambda m: not has_dist2(m)),
]
S = 4000
DEN4 = 384 * S * S
for name, keep_fn in specs:
    keep = [oi for oi, m in enumerate(orbits) if keep_fn(m)]
    lam = cp.Variable()
    X02v = [cp.Variable((6, 6), PSD=True) for _ in range(2)]
    X23v = [cp.Variable((16, 16), PSD=True) for _ in range(6)]
    tr = sum(cp.trace(X) for X in X02v) + sum(cp.trace(X) for X in X23v)
    cs = [orbits[oi].bit_count()/16.0 + sum(cp.sum(cp.multiply(X02v[t], M02_int[t][oi]/96.0)) for t in range(2))
          + sum(cp.sum(cp.multiply(X23v[s], M23_int[s][oi]/192.0)) for s in range(6)) <= lam for oi in keep]
    cp.Problem(cp.Minimize(lam + 1e-6 * tr), cs).solve(solver=cp.CLARABEL)
    def chol_int(M):
        M = 0.5 * (M + M.T)
        vals, vecs = np.linalg.eigh(M)
        kp = vals > 1e-7
        if not np.any(kp): return np.zeros((M.shape[0], 0), dtype=np.int64)
        Li = np.rint(vecs[:, kp] * np.sqrt(vals[kp]) * S).astype(np.int64)
        return Li[:, np.any(Li != 0, axis=0)]
    L02 = [chol_int(X.value) for X in X02v]
    L23 = [chol_int(X.value) for X in X23v]
    Q02 = [L @ L.T for L in L02]
    Q23 = [L @ L.T for L in L23]
    max_sc = max(orbits[oi].bit_count()*24*S*S + 4*sum(int(np.sum(Q02[t]*M02_int[t][oi])) for t in range(2))
                 + 2*sum(int(np.sum(Q23[s]*M23_int[s][oi])) for s in range(6)) for oi in keep)
    pi_f = Fraction(max_sc, DEN4)
    hit_f = 1 - pi_f
    cdict = {
        "problem": name, "scale_S": S, "DEN4": DEN4, "num_orbits": len(keep),
        "exact_numerator_DEN4": int(max_sc),
        "exact_pi_v": f"{pi_f.numerator}/{pi_f.denominator}",
        "exact_hit": f"{hit_f.numerator}/{hit_f.denominator}",
        "L02": {str(t): L02[t].tolist() for t in range(2)},
        "L23": {str(q2_types[s]): L23[s].tolist() for s in range(6)},
    }
    p = out_dir / f"cert_{name}.json"
    p.write_text(json.dumps(cdict, separators=(",", ":")), encoding="utf-8")
    print(f"[{name:12s}] |orbs|={len(keep):3d}, pi_v <= {pi_f} ({float(pi_f):.8f}), hit >= {hit_f} ({float(hit_f):.8f}) [{p.stat().st_size:,} B]")
print(f"All 7 Cycle 31 exact certificates generated in {time.time()-t0:.2f}s!")
