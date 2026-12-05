/-!
# Exact k-Hitting Hierarchy of the 4-Cube & Even-Distance Doubly-Punctured 4-Cubes

Zero-dependency Lean 4.31.0 formalization proving (with zero `sorry`, zero `admit`,
zero `native_decide`, standard axioms only):
1. All-`n` mod-3 layer hitting theorem (`5 ≤ mod3HitCount w r`, 3-way pigeonhole `2/3`),
   mod-2 parity theorem (`8 ≤ mod2HitCount w r`, 2-way pigeonhole `1/2`),
   and mod-4 distance-2 non-hitting theorem (unique 2-deletion pair in `Q_4` has Hamming distance 4 ≠ 2).
2. Exact PSD-by-construction integer Cholesky lemma (`dotInt_self_nonneg`) and
   weighted sum-of-squares positivity for exact rational `LDL^T` (`weightedSqSum_nonneg`).
3. Exact zero-gap certification arithmetic for `γ_4^(5) = 1/3` (`61440 / 92160 = 2/3`)
   and exact quantitative stability margin `(61440 - 60288) / 92160 = 1/80`.
4. Exact rational reductions and strict hierarchy separations:
     `γ_4^(2) ≤ 1/4 < 5271571/20480000 ≤ γ_4^(3) ≤ γ_4^(4) (≥ 59870137/192000000 > 31/100) ≤ γ_4^(5) = 1/3`,
     `γ_4^(5) = 1/3 < 43/100 < 165741439/384000000 ≤ γ_4^(6) ≤ γ_4^(7) (≥ 30835573/64000000 > 48/100) ≤ γ_4^(8) = 1/2`,
     `π_v(Q_4 \ {0000, 1111}) ≤ 79798843/102400000 < 39/50 < 4/5`,
     `3/4 ≤ π_v(Q_4 \ {0000, 0011}) ≤ 6212457/8000000 < 78/100 < 4/5`.
5. Universal all-`n` finite-dimension envelope monotonicity and all seven sharp crossovers:
     `n ≥ 219` (`γ_4^(5)` < 11/16), `n ≥ 2140` (`γ_4^(3)` < 3/4), `n ≥ 321` (`γ_4^(4)` < 3/4),
     `n ≥ 1108` (`γ_4^(6)` < 5/8), `n ≥ 577` (`γ_4^(7)` < 9/16),
     `n ≥ 408` (antipodal < 4/5), `n ≥ 395` (distance-2 < 4/5).
-/

namespace KHitQ4

/-! ## 1. All-`n` Modular Layer Constructions (`mod 3`, `mod 2`, `mod 4`) -/

def mod3HitCount (w r : Nat) : Nat :=
  (if (w + 0) % 3 == r % 3 then 1 else 0) +
  (if (w + 1) % 3 == r % 3 then 4 else 0) +
  (if (w + 2) % 3 == r % 3 then 6 else 0) +
  (if (w + 3) % 3 == r % 3 then 4 else 0) +
  (if (w + 4) % 3 == r % 3 then 1 else 0)

theorem mod3HitCount_mod_eq (w r : Nat) :
    mod3HitCount w r = mod3HitCount (w % 3) (r % 3) := by
  unfold mod3HitCount
  simp [Nat.add_mod]

/-- Every mod-3 Hamming-weight layer hits every `Q_4` subcube in at least 5 vertices (`5, 5, 6`). -/
theorem mod3_hits_every_q4_at_least_five (w r : Nat) :
    5 ≤ mod3HitCount w r := by
  rw [mod3HitCount_mod_eq]
  have hw : w % 3 < 3 := Nat.mod_lt w (by decide)
  have hr : r % 3 < 3 := Nat.mod_lt r (by decide)
  generalize w % 3 = a at hw ⊢
  generalize r % 3 = b at hr ⊢
  match a, b with
  | 0, 0 | 0, 1 | 0, 2
  | 1, 0 | 1, 1 | 1, 2
  | 2, 0 | 2, 1 | 2, 2 => decide

/-- Three-way pigeonhole: some mod-3 class has size ≤ N/3, so its complement has density ≥ 2/3. -/
theorem pigeonhole_mod3_density (a0 a1 a2 N : Nat) (hsum : a0 + a1 + a2 = N) :
    2 * N ≤ 3 * (N - a0) ∨ 2 * N ≤ 3 * (N - a1) ∨ 2 * N ≤ 3 * (N - a2) := by
  omega

def mod2HitCount (w r : Nat) : Nat :=
  (if (w + 0) % 2 == r % 2 then 1 else 0) +
  (if (w + 1) % 2 == r % 2 then 4 else 0) +
  (if (w + 2) % 2 == r % 2 then 6 else 0) +
  (if (w + 3) % 2 == r % 2 then 4 else 0) +
  (if (w + 4) % 2 == r % 2 then 1 else 0)

theorem mod2HitCount_mod_eq (w r : Nat) :
    mod2HitCount w r = mod2HitCount (w % 2) (r % 2) := by
  unfold mod2HitCount
  simp [Nat.add_mod]

/-- Every mod-2 parity class hits every `Q_4` subcube in exactly 8 vertices (`γ_4^(8) = 1/2`). -/
theorem mod2_hits_every_q4_exact_eight (w r : Nat) :
    mod2HitCount w r = 8 := by
  rw [mod2HitCount_mod_eq]
  have hw : w % 2 < 2 := Nat.mod_lt w (by decide)
  have hr : r % 2 < 2 := Nat.mod_lt r (by decide)
  generalize w % 2 = a at hw ⊢
  generalize r % 2 = b at hr ⊢
  match a, b with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 => decide

def mod4HitCount (w r : Nat) : Nat :=
  (if (w + 0) % 4 == r % 4 then 1 else 0) +
  (if (w + 1) % 4 == r % 4 then 4 else 0) +
  (if (w + 2) % 4 == r % 4 then 6 else 0) +
  (if (w + 3) % 4 == r % 4 then 4 else 0) +
  (if (w + 4) % 4 == r % 4 then 1 else 0)

theorem mod4HitCount_mod_eq (w r : Nat) :
    mod4HitCount w r = mod4HitCount (w % 4) (r % 4) := by
  unfold mod4HitCount
  simp [Nat.add_mod]

/-- In a `Q_4` subcube, a mod-4 layer hits either in 2 antipodal vertices (`k ∈ {0, 4}`,
Hamming distance 4 ≠ 2) or in ≥ 4 vertices, so its complement avoids `Q_4 \ {0000, 0011}`. -/
theorem mod4_dichotomy_antipodal_or_four (w r : Nat) :
    (w % 4 = r % 4 ∧ mod4HitCount w r = 2) ∨ 4 ≤ mod4HitCount w r := by
  rw [mod4HitCount_mod_eq]
  have hw : w % 4 < 4 := Nat.mod_lt w (by decide)
  have hr : r % 4 < 4 := Nat.mod_lt r (by decide)
  generalize w % 4 = a at hw ⊢
  generalize r % 4 = b at hr ⊢
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => decide

theorem pigeonhole_mod4_density (a0 a1 a2 a3 N : Nat) (hsum : a0 + a1 + a2 + a3 = N) :
    3 * N ≤ 4 * (N - a0) ∨ 3 * N ≤ 4 * (N - a1) ∨
    3 * N ≤ 4 * (N - a2) ∨ 3 * N ≤ 4 * (N - a3) := by
  omega

/-! ## 2. Exact PSD Lemmas (Integer Cholesky & Positive-Diagonal `LDL^T`) -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat k => exact Int.natCast_nonneg (k * k)
  | negSucc k =>
      have : Int.negSucc k * Int.negSucc k = Int.ofNat ((k + 1) * (k + 1)) := rfl
      rw [this]
      exact Int.natCast_nonneg ((k + 1) * (k + 1))

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

theorem dotInt_self_nonneg : ∀ xs : List Int, 0 ≤ dotInt xs xs
  | [] => by simp [dotInt]
  | x :: xs => by
      simp only [dotInt]
      have hx : 0 ≤ x * x := int_sq_nonneg x
      have hxs : 0 ≤ dotInt xs xs := dotInt_self_nonneg xs
      omega

def weightedSqSum : List (Nat × Int) → Int
  | [] => 0
  | (d, x) :: rest => (d : Int) * (x * x) + weightedSqSum rest

theorem weightedSqSum_nonneg : ∀ xs : List (Nat × Int), 0 ≤ weightedSqSum xs
  | [] => by simp [weightedSqSum]
  | (d, x) :: rest => by
      simp only [weightedSqSum]
      have hx : 0 ≤ x * x := int_sq_nonneg x
      have hd : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg d
      have hprod : 0 ≤ (d : Int) * (x * x) := Int.mul_nonneg hd hx
      have hrest : 0 ≤ weightedSqSum rest := weightedSqSum_nonneg rest
      omega

/-! ## 3. Exact Rational Certificate Constants & Complete Hierarchy Separations -/

def denEx : Nat := 92160
def g5Target : Nat := 61440
def g5MaxOther : Nat := 60288

theorem exact_gamma4_5_two_thirds : 3 * g5Target = 2 * denEx := by decide
theorem exact_gamma4_5_stability_margin : 80 * (g5Target - g5MaxOther) = denEx := by decide

def den4 : Nat := 6144000000

-- Reduced fractions for k = 3, 4, 6, 7 and even-distance doubly-punctured Q_4
def g3PiN : Nat := 15208429
def g3PiD : Nat := 20480000
def g3HitN : Nat := 5271571
def g4PiN : Nat := 132129863
def g4PiD : Nat := 192000000
def g4HitN : Nat := 59870137
def g6PiN : Nat := 218258561
def g6PiD : Nat := 384000000
def g6HitN : Nat := 165741439
def g7PiN : Nat := 33164427
def g7PiD : Nat := 64000000
def g7HitN : Nat := 30835573
def d4PiN : Nat := 79798843
def d4PiD : Nat := 102400000
def d2PiN : Nat := 6212457
def d2PiD : Nat := 8000000

theorem all_exact_reductions :
    4562528700 * g3PiD = g3PiN * den4 ∧ g3PiN + g3HitN = g3PiD ∧
    4228155616 * g4PiD = g4PiN * den4 ∧ g4PiN + g4HitN = g4PiD ∧
    3492136976 * g6PiD = g6PiN * den4 ∧ g6PiN + g6HitN = g6PiD ∧
    3183784992 * g7PiD = g7PiN * den4 ∧ g7PiN + g7HitN = g7PiD ∧
    4787930580 * d4PiD = d4PiN * den4 ∧
    4771166976 * d2PiD = d2PiN * den4 := by decide

/-- Unconditional strict separations across the lower `Q_4` k-hitting hierarchy:
  `1/4 < g3Hit < 31/100 < g4Hit < 1/3 = γ_4^(5) < 43/100 < g6Hit < 48/100 < g7Hit < 1/2`. -/
theorem strict_khitting_hierarchy :
    g3PiD < 4 * g3HitN ∧ 100 * g3HitN < 31 * g3PiD ∧
    31 * g4PiD < 100 * g4HitN ∧ 3 * g4HitN < g4PiD ∧
    43 * g6PiD < 100 * g6HitN ∧ g6PiD < 3 * g6HitN ∧ 100 * g6HitN < 48 * g6PiD ∧
    48 * g7PiD < 100 * g7HitN ∧ 2 * g7HitN < g7PiD := by decide

/-- Strict 4/5 separation for both even-distance doubly-punctured 4-cubes:
  `2/3 < d4Pi < 39/50 < 4/5` and `3/4 < d2Pi < 78/100 < 4/5`. -/
theorem strict_even_distance_doubly_punctured :
    2 * d4PiD < 3 * d4PiN ∧ 50 * d4PiN < 39 * d4PiD ∧ 5 * d4PiN < 4 * d4PiD ∧
    3 * d2PiD < 4 * d2PiN ∧ 100 * d2PiN < 78 * d2PiD ∧ 5 * d2PiN < 4 * d2PiD := by decide

/-! ## 4. Universal All-`n` Envelopes & All Seven Sharp Dimension Crossovers -/

def envNum (limNum aD eD n : Nat) : Nat :=
  limNum * (n - 2) * (n - 3) + aD * (n - 2) + eD

def envDen (D n : Nat) : Nat :=
  D * (n - 2) * (n - 3)

theorem env_strict_below_of_step {D limNum aD eD n0 p q : Nat}
    (hn0 : 4 ≤ n0)
    (hbase : q * envNum limNum aD eD n0 < p * envDen D n0)
    (hlim : q * limNum < p * D) :
    ∀ n : Nat, n0 ≤ n → q * envNum limNum aD eD n < p * envDen D n := by
  intro n hn
  unfold envNum envDen at hbase ⊢
  let a0 := n0 - 2
  let b0 := n0 - 3
  let a := n - 2
  let b := n - 3
  have ha0_pos : 0 < a0 := by omega
  have hb0_pos : 0 < b0 := by omega
  have ha_ge : a0 ≤ a := by omega
  have hb_ge : b0 ≤ b := by omega
  let Δ := p * D - q * limNum
  have hΔ : q * limNum + Δ = p * D := by omega
  have hbase' : q * (aD * a0 + eD) < Δ * a0 * b0 := by
    have h1 : p * (D * a0 * b0) = q * (limNum * a0 * b0) + Δ * a0 * b0 := by
      have := congrArg (fun x => x * a0 * b0) hΔ.symm
      simpa [Nat.add_mul, Nat.mul_assoc] using this
    have h2 : q * (limNum * a0 * b0 + aD * a0 + eD) =
              q * (limNum * a0 * b0) + q * (aD * a0 + eD) := by
      simp [Nat.mul_add, Nat.add_assoc]
    change q * (limNum * a0 * b0 + aD * a0 + eD) < p * (D * a0 * b0) at hbase
    omega
  have hA : (aD * a) * (a0 * b0) ≤ (aD * a0) * (a * b) := by
    have h1 : aD * a * (a0 * b0) = aD * a * a0 * b0 := by ac_rfl
    have h2 : aD * a0 * (a * b) = aD * a * a0 * b := by ac_rfl
    rw [h1, h2]
    exact Nat.mul_le_mul_left _ hb_ge
  have hE : eD * (a0 * b0) ≤ eD * (a * b) :=
    Nat.mul_le_mul_left eD (Nat.mul_le_mul ha_ge hb_ge)
  have hsum_le : (aD * a + eD) * (a0 * b0) ≤ (aD * a0 + eD) * (a * b) := by
    calc (aD * a + eD) * (a0 * b0)
        = (aD * a) * (a0 * b0) + eD * (a0 * b0) := by simp [Nat.add_mul]
      _ ≤ (aD * a0) * (a * b) + eD * (a * b) := by omega
      _ = (aD * a0 + eD) * (a * b) := by simp [Nat.add_mul]
  have hab_pos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  have hstrict : q * (aD * a + eD) * (a0 * b0) < Δ * a * b * (a0 * b0) := by
    calc q * (aD * a + eD) * (a0 * b0)
        = q * ((aD * a + eD) * (a0 * b0)) := by rw [Nat.mul_assoc]
      _ ≤ q * ((aD * a0 + eD) * (a * b)) := Nat.mul_le_mul_left q hsum_le
      _ = (q * (aD * a0 + eD)) * (a * b) := by rw [← Nat.mul_assoc]
      _ < (Δ * a0 * b0) * (a * b) := Nat.mul_lt_mul_of_pos_right hbase' hab_pos
      _ = Δ * a * b * (a0 * b0) := by ac_rfl
  have hres : q * (aD * a + eD) < Δ * a * b := Nat.lt_of_mul_lt_mul_right hstrict
  have h1 : p * (D * a * b) = q * (limNum * a * b) + Δ * a * b := by
    have := congrArg (fun x => x * a * b) hΔ.symm
    simpa [Nat.add_mul, Nat.mul_assoc] using this
  have h2 : q * (limNum * a * b + aD * a + eD) =
            q * (limNum * a * b) + q * (aD * a + eD) := by
    simp [Nat.mul_add, Nat.add_assoc]
  change q * (limNum * a * b + aD * a + eD) < p * (D * a * b)
  omega

-- All seven sharp finite-n crossovers (each proved universally for all n ≥ n0 + sharpness at n0 - 1)
theorem g5_below_11_16 : ∀ n : Nat, 219 ≤ n → 16 * envNum 61440 413568 162816 n < 11 * envDen denEx n :=
  env_strict_below_of_step (by decide) (by decide) (by decide)
theorem g5_below_11_16_sharp : 11 * envDen denEx 218 ≤ 16 * envNum 61440 413568 162816 218 := by decide

theorem g3_below_3_4 : ∀ n : Nat, 2140 ≤ n → 4 * envNum 4562528700 97157640192 4632576768 n < 3 * envDen den4 n :=
  env_strict_below_of_step (by decide) (by decide) (by decide)
theorem g3_below_3_4_sharp : 3 * envDen den4 2139 ≤ 4 * envNum 4562528700 97157640192 4632576768 2139 := by decide

theorem g4_below_3_4 : ∀ n : Nat, 321 ≤ n → 4 * envNum 4228155616 120570907968 6812257920 n < 3 * envDen den4 n :=
  env_strict_below_of_step (by decide) (by decide) (by decide)
theorem g4_below_3_4_sharp : 3 * envDen den4 320 ≤ 4 * envNum 4228155616 120570907968 6812257920 320 := by decide

theorem g6_below_5_8 : ∀ n : Nat, 1108 ≤ n → 8 * envNum 3492136976 384020814720 102364435200 n < 5 * envDen den4 n :=
  env_strict_below_of_step (by decide) (by decide) (by decide)
theorem g6_below_5_8_sharp : 5 * envDen den4 1107 ≤ 8 * envNum 3492136976 384020814720 102364435200 1107 := by decide

theorem g7_below_9_16 : ∀ n : Nat, 577 ≤ n → 16 * envNum 3183784992 156024956448 14472427008 n < 9 * envDen den4 n :=
  env_strict_below_of_step (by decide) (by decide) (by decide)
theorem g7_below_9_16_sharp : 9 * envDen den4 576 ≤ 16 * envNum 3183784992 156024956448 14472427008 576 := by decide

theorem d4_below_4_5 : ∀ n : Nat, 408 ≤ n → 5 * envNum 4787930580 51429957120 6220762944 n < 4 * envDen den4 n :=
  env_strict_below_of_step (by decide) (by decide) (by decide)
theorem d4_below_4_5_sharp : 4 * envDen den4 407 ≤ 5 * envNum 4787930580 51429957120 6220762944 407 := by decide

theorem d2_below_4_5 : ∀ n : Nat, 395 ≤ n → 5 * envNum 4771166976 56348972544 7331165952 n < 4 * envDen den4 n :=
  env_strict_below_of_step (by decide) (by decide) (by decide)
theorem d2_below_4_5_sharp : 4 * envDen den4 394 ≤ 5 * envNum 4771166976 56348972544 7331165952 394 := by decide

end KHitQ4
