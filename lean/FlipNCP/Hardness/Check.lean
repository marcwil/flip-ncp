import FlipNCP.Hardness

/-! Axiom audit for the hardness results: each theorem should depend only on `propext`,
`Classical.choice`, `Quot.sound`. `theoremC_gap` and `theoremD_gap` use the concrete counter
`D(N',1)` and have no hypotheses beyond the input instance and `Ω`. -/

-- 1. Disjoint unions, Lemma M
#print axioms FlipNCP.Hardness.lam_sum
#print axioms FlipNCP.Hardness.lamFrom_sum
#print axioms FlipNCP.Hardness.Field.lam_sum
#print axioms FlipNCP.Hardness.Field.lemmaM
-- 2. Max-Cut → LONG
#print axioms FlipNCP.Hardness.MGraph.lam_longGraph
-- 3. Partition star
#print axioms FlipNCP.Hardness.exists_centre_gain_iff
-- 4. Amplifier, Theorem A
#print axioms FlipNCP.Hardness.Amp.switchFlips_add_one_le
#print axioms FlipNCP.Hardness.Amp.u3Count_add_one_le
#print axioms FlipNCP.Hardness.Amp.theoremA_rules
#print axioms FlipNCP.Hardness.Amp.ampField_sys
#print axioms FlipNCP.Hardness.Amp.theoremA_field
-- 5. Lock, Theorems B, C, D
#print axioms FlipNCP.Hardness.lamFrom_lt_two_pow
#print axioms FlipNCP.Hardness.Lock.lockB_noflip_two_pow
#print axioms FlipNCP.Hardness.Lock.lockB_flip
#print axioms FlipNCP.Hardness.Lock.lockD_noIS
#print axioms FlipNCP.Hardness.Lock.lockD_IS
#print axioms FlipNCP.Hardness.Lock.lockD_ast_pos
-- Counter D(N',1), Lemma 8, Theorem B.3
#print axioms FlipNCP.Hardness.Counter.ext_lower
#print axioms FlipNCP.Hardness.Counter.ext_upper
#print axioms FlipNCP.Hardness.card_CV
#print axioms FlipNCP.Hardness.counter_wf
#print axioms FlipNCP.Hardness.counter_lower
#print axioms FlipNCP.Hardness.counter_upper
#print axioms FlipNCP.Hardness.counter_lamD
#print axioms FlipNCP.Hardness.lemmaEightLower
#print axioms FlipNCP.Hardness.lemmaEightUpper
#print axioms FlipNCP.Hardness.Lock.lock_lam_le
#print axioms FlipNCP.Hardness.lockAnyBound_B
#print axioms FlipNCP.Hardness.lockAnyBound_D
-- Theorems C and D
#print axioms FlipNCP.Hardness.gap_arith
#print axioms FlipNCP.Hardness.theoremC_gap_of
#print axioms FlipNCP.Hardness.theoremC_gap
#print axioms FlipNCP.Hardness.theoremD_gap_of
#print axioms FlipNCP.Hardness.theoremD_gap
-- Bridge to `FlipNCP.P`
#print axioms FlipNCP.Hardness.abs_cutWeights_le
#print axioms FlipNCP.Hardness.cutWeight_flip
#print axioms FlipNCP.Hardness.improving_iff_isRun
#print axioms FlipNCP.Hardness.bridge
#print axioms FlipNCP.Hardness.bridge_equiv
#print axioms FlipNCP.Hardness.theoremC_P
#print axioms FlipNCP.Hardness.theoremD_P
-- Gauge change (general start q₀)
#print axioms FlipNCP.Hardness.gauge_wf
#print axioms FlipNCP.Hardness.isRun_gauge_t0
#print axioms FlipNCP.Hardness.lam_gauge
#print axioms FlipNCP.Hardness.lamFrom_gauge
#print axioms FlipNCP.Hardness.theoremC_gauge
#print axioms FlipNCP.Hardness.theoremC_P_gauge
-- Size bounds
#print axioms FlipNCP.Hardness.RR_counter
#print axioms FlipNCP.Hardness.counter_wb_succ
#print axioms FlipNCP.Hardness.counter_lamD_le
#print axioms FlipNCP.Hardness.Lock.lock_wb
#print axioms FlipNCP.Hardness.Amp.amp_wb
#print axioms FlipNCP.Hardness.toCut_wb
#print axioms FlipNCP.Hardness.omegaStar_le
#print axioms FlipNCP.Hardness.final_wb
#print axioms FlipNCP.Hardness.card_finalC
#print axioms FlipNCP.Hardness.card_finalD
#print axioms FlipNCP.Hardness.finalC_wb_exact
#print axioms FlipNCP.Hardness.finalC_wb
#print axioms FlipNCP.Hardness.finalD_wb_exact
#print axioms FlipNCP.Hardness.finalD_wb
#print axioms FlipNCP.Hardness.theoremC_sized
#print axioms FlipNCP.Hardness.theoremD_sized
