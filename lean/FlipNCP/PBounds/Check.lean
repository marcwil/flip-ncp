import FlipNCP.PBounds

/-! Axiom audit for the bounds on `Pr[P]`: each theorem should depend only on `propext`,
`Classical.choice`, `Quot.sound`. The rank lemma enters `prob_P_le`, `prob_P_le_geom` and
`prob_P_tendsto_zero` as the hypothesis `RankLemma a`, not as an axiom. -/

-- Deterministic
#print axioms FlipNCP.P.mono
#print axioms FlipNCP.Improving.two_mul_length_succ_le
#print axioms FlipNCP.not_P_of_two_pow_le
#print axioms FlipNCP.cutWeight_sub_le
#print axioms FlipNCP.length_mul_le
#print axioms FlipNCP.not_P_of_grid
#print axioms FlipNCP.P.of_close
-- Upper bounds
#print axioms FlipNCP.prob_P_le_prob_Q
#print axioms FlipNCP.prob_P_le
#print axioms FlipNCP.prob_P_le_geom
#print axioms FlipNCP.prob_P_tendsto_zero
#print axioms FlipNCP.threshold_tolerance
-- Lower bounds
#print axioms FlipNCP.improving_of_indep
#print axioms FlipNCP.P_of_indep
#print axioms FlipNCP.ae_P_of_indep
#print axioms FlipNCP.prob_P_of_indep_eq_one
#print axioms FlipNCP.ae_P_one
#print axioms FlipNCP.Hardness.counter_P
#print axioms FlipNCP.Hardness.counter_P_of_close
#print axioms FlipNCP.Hardness.ae_counter_P
