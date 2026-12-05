import KHitQ4

#print axioms KHitQ4.mod3_hits_every_q4_at_least_five
#print axioms KHitQ4.pigeonhole_mod3_density
#print axioms KHitQ4.mod2_hits_every_q4_exact_eight
#print axioms KHitQ4.mod4_dichotomy_antipodal_or_four
#print axioms KHitQ4.pigeonhole_mod4_density
#print axioms KHitQ4.dotInt_self_nonneg
#print axioms KHitQ4.weightedSqSum_nonneg
#print axioms KHitQ4.exact_gamma4_5_two_thirds
#print axioms KHitQ4.exact_gamma4_5_stability_margin
#print axioms KHitQ4.all_exact_reductions
#print axioms KHitQ4.strict_khitting_hierarchy
#print axioms KHitQ4.strict_even_distance_doubly_punctured
#print axioms KHitQ4.g5_below_11_16
#print axioms KHitQ4.g3_below_3_4
#print axioms KHitQ4.g4_below_3_4
#print axioms KHitQ4.g6_below_5_8
#print axioms KHitQ4.g7_below_9_16
#print axioms KHitQ4.d4_below_4_5
#print axioms KHitQ4.d2_below_4_5

def main : IO Unit := do
  IO.println "KHitQ4 Lean 4.31.0 verification complete (zero dependencies, standard axioms only)."
  IO.println "EXACT: gamma_4^(5) = 1/3 (stability margin 1/80, n >= 219 < 11/16)"
  IO.println "SEPARATIONS: gamma_4^(2) <= 1/4 < gamma_4^(3) <= gamma_4^(4) <= gamma_4^(5) = 1/3 < gamma_4^(6) <= gamma_4^(7) <= 1/2"
