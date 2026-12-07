/-
**`lem:gfstab` without assuming the flows.** `gfstab` takes the two gradient flows `w₀`, `w_{ε,δ}` as data. When `∇Φ₀` is
`C¹` and globally Lipschitz (the setting of `thm:convex`: `ℓ'' ≤ A`, `r'' ≤ M_r`), both flows exist on all of `ℝ`
(`BENP.flow_exists`), and `gfstab_exists` states the lemma for them.
-/
import FrozenCGMT.GFStab
import FrozenCGMT.BEN.Flow

open Real Set

set_option linter.deprecated false
open scoped InnerProductSpace RealInnerProductSpace NNReal

namespace FrozenCGMT

variable {E Fn : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Fn] [InnerProductSpace ℝ Fn] [CompleteSpace Fn]

/-- **`lem:gfstab` with existence.** If `G₀ = ∇Φ₀` is `C¹` and `K`-Lipschitz, the gradient flows of `Φ₀` and of
`Φ_{ε,δ} = Φ₀ + (ε/2)‖w‖² + (δ/2)‖Xw − c‖²` from `0` exist on `ℝ`, and they satisfy the three bounds of `gfstab`. -/
theorem gfstab_exists {Φ0 : E → ℝ} {G0 : E → E} (hc : ConvexOn ℝ univ Φ0)
    (hG : ∀ w, HasFDerivAt Φ0 (innerSL ℝ (G0 w)) w) (hGc : ContDiff ℝ 1 G0) {K : ℝ≥0} (hK : LipschitzWith K G0)
    (X : E →L[ℝ] Fn) (c : Fn) {ε δ T : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ∃ w0 w1 : ℝ → E, w0 0 = 0 ∧ w1 0 = 0 ∧ (∀ t, HasDerivAt w0 (-G0 (w0 t)) t) ∧
      (∀ t, HasDerivAt w1 (-(G0 (w1 t) + ε • w1 t + δ • (ContinuousLinearMap.adjoint X) (X (w1 t) - c))) t) ∧
      (∀ t ∈ Icc 0 T, ‖w1 t - w0 t‖ ≤ ∫ s in (0:ℝ)..t, (ε * ‖w1 s‖ + δ * ‖X‖ * ‖X (w1 s) - c‖)) ∧
      (∀ t ∈ Icc 0 T, ‖w1 t‖ ≤ t * (‖G0 0‖ + δ * ‖X‖ * ‖c‖)) ∧
      (δ ≤ 1 → ∀ t ∈ Icc 0 T, ‖w1 t - w0 t‖ ≤
        T * (T * (1 + ‖X‖) * (1 + ‖X‖ ^ 2) + ‖X‖) * (ε + δ) * (‖G0 0‖ + ‖c‖)) := by
  set Xa := ContinuousLinearMap.adjoint X
  -- the field of `w₀`
  have hK0 : LipschitzWith K fun w => -G0 w := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_neg_neg]; exact hK.dist_le_mul x y
  obtain ⟨w0, h00, hd0⟩ := BENP.flow_exists hK0 hGc.neg 0
  -- the field of `w_{ε,δ}`: `G₀` plus an affine map
  set A : E →L[ℝ] E := ε • ContinuousLinearMap.id ℝ E + δ • (Xa.comp X)
  set v1 : E → E := fun w => -(G0 w + ε • w + δ • Xa (X w - c))
  have hv1 : v1 = fun w => -(G0 w + A w - δ • Xa c) := funext fun w => by
    simp only [v1, A, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_sub, smul_sub]
    abel
  have hv1c : ContDiff ℝ 1 v1 := by
    rw [hv1]; exact ((hGc.add A.contDiff).sub contDiff_const).neg
  have hv1L : LipschitzWith (K + ‖A‖₊) v1 := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [hv1, dist_neg_neg, dist_eq_norm]
    have e : G0 x + A x - δ • Xa c - (G0 y + A y - δ • Xa c) = (G0 x - G0 y) + A (x - y) := by
      rw [map_sub]; abel
    rw [e, NNReal.coe_add, add_mul, dist_eq_norm]
    have h1 := hK.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 := A.le_opNorm (x - y)
    calc ‖G0 x - G0 y + A (x - y)‖ ≤ ‖G0 x - G0 y‖ + ‖A (x - y)‖ := norm_add_le _ _
      _ ≤ K * ‖x - y‖ + ‖A‖ * ‖x - y‖ := add_le_add h1 h2
      _ = _ := by rw [coe_nnnorm]
  obtain ⟨w1, h10, hd1⟩ := BENP.flow_exists hv1L hv1c 0
  have hc0 : Continuous w0 := continuous_iff_continuousAt.2 fun t => (hd0 t).continuousAt
  have hc1 : Continuous w1 := continuous_iff_continuousAt.2 fun t => (hd1 t).continuousAt
  obtain ⟨g1, g2, g3⟩ := gfstab hc hG X c (T := T) hε hδ hc0 hc1 h00 h10
    (fun t _ => (hd0 t).hasDerivWithinAt) (fun t _ => (hd1 t).hasDerivWithinAt)
  exact ⟨w0, w1, h00, h10, hd0, hd1, g1, g2, g3⟩

end FrozenCGMT
