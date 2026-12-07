import FrozenCGMT.BEN.SrcW2
open MeasureTheory WithLp
local notation "EB" => EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)
#synth MeasurableSpace (WithLp 2 (ℝ × EB))
#synth BorelSpace (WithLp 2 (ℝ × EB))
#synth InnerProductSpace ℝ (WithLp 2 (ℝ × EB))
#synth SecondCountableTopology (WithLp 2 (ℝ × EB))
#check @WithLp.measurable_ofLp
#check @WithLp.prod_continuous_ofLp
#check @PiLp.norm_apply_le
#check @WithLp.prod_norm_sq_eq_of_L2
example (x : WithLp 2 (ℝ × EB)) : |(ofLp x).1| ≤ ‖x‖ := by exact?
