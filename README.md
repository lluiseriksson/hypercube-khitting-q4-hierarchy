# Exact 5-Hitting Density $\gamma_4^{(5)} = 1/3$ with Quantitative Stability and the Lower $k$-Hitting Hierarchy of the 4-Cube

Exact zero-gap rational $L D L^\top$ certificate (`3,091` bytes, $D_Y = 240$, $D_4 = 92{,}160$) + six exact integer Cholesky certificates (`27,880` bytes total), dual independent AST-audited zero-float pure-stdlib Python verifiers, and zero-dependency Lean 4.31.0 formalization proving:

- **Theorem 1.1 (EXACT $\gamma_4^{(5)} = 1/3$ with Quantitative Stability Margin $1/80$):**
  $$\gamma_4^{(5)} = \frac{1}{3} \quad \text{EXACT (zero gap!)}, \qquad \frac{|T|}{2^n} \ge \frac{1}{3} + \frac{1}{80}\delta_{\text{non-mod3}}(T) - \frac{359}{80(n-3)} - \frac{53}{30(n-2)(n-3)}$$
  strictly beating trivial $Q_4$-averaging ($5/16$) for all $n \ge 219$ (sharp at $n = 218$).
- **Theorem 1.2 (Lower $Q_4$ $k$-Hitting Hierarchy $3 \le k \le 7$ & Unconditional Strict Separations):**
  - $\gamma_4^{(2)} \le 1/4 < 5{,}271{,}571 / 20{,}480{,}000 = 0.2574009 \le \gamma_4^{(3)} \le 1/3$ ($n \ge 2140 < 3/4$),
  - $31/100 < 59{,}870{,}137 / 192{,}000{,}000 = 0.3118236 \le \gamma_4^{(4)} \le 1/3$ ($n \ge 321 < 3/4$),
  - $\gamma_4^{(5)} = 1/3 < 43/100 < 165{,}741{,}439 / 384{,}000{,}000 = 0.4316183 \le \gamma_4^{(6)} \le 1/2$ ($n \ge 1108 < 5/8$),
  - $48/100 < 30{,}835{,}573 / 64{,}000{,}000 = 0.4818058 \le \gamma_4^{(7)} \le \gamma_4^{(8)} = 1/2$ ($n \ge 577 < 9/16$).
- **Theorem 1.3 (Even-Distance Doubly-Punctured 4-Cubes):**
  - $2/3 \le \pi_v(Q_4 \setminus \{0000, 1111\}) \le 79{,}798{,}843 / 102{,}400{,}000 < 39/50 < 4/5$ ($n \ge 408$),
  - $3/4 \le \pi_v(Q_4 \setminus \{0000, 0011\}) \le 6{,}212{,}457 / 8{,}000{,}000 < 78/100 < 4/5$ ($n \ge 395$).

## Quick Verification

```bash
# 1. Primary AST-audited zero-float verifier (6/6 checks, all 7 certs + exact Fraction LDL^T, ~0.56s)
python3 verify/verify_zero_float.py

# 2. Independent cross-verifier & verbatim Fraction global-to-local SOS identity audit (5/5 checks, ~0.32s)
python3 verify/verify_cross_and_invariance.py

# 3. Zero-dependency Lean 4.31.0 formalization (~1.4s, 0 sorry, 0 native_decide, standard axioms only)
cd lean && lake build && lake exe khitting-q4-hierarchy
```

## Author & License

Lluis Eriksson (`editor@airr.science`), Independent Researcher, Östersund, Sweden. Released under the MIT License.
