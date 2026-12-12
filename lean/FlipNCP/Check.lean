import FlipNCP.AntiConcentration

/-! Axiom audit: each main theorem should depend only on `propext`, `Classical.choice`,
`Quot.sound`. The rank lemma is a hypothesis (`RankLemma a`) visible in the statements,
not an axiom; `AntiConcentration` is proved (`antiConcentration`). -/

#print axioms FlipNCP.completeness
#print axioms FlipNCP.arcVec_congr
#print axioms FlipNCP.arcCoeff_mem
#print axioms FlipNCP.prob_Q_le
#print axioms FlipNCP.soundness
#print axioms FlipNCP.antiConcentration
#print axioms FlipNCP.soundness_of_rankLemma
