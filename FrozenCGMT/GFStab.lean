/-
**`lem:gfstab`: uniform stability of gradient flow** (deterministic).

* `grad_monotone`: the gradient of a convex differentiable `Φ` on a real inner-product space is monotone,
  `⟨∇Φ(x) − ∇Φ(y), x − y⟩ ≥ 0` (restriction to the line through `x`, `y` and `ConvexOn.monotoneOn_deriv`).
* `flow_compare`: if `F` is monotone and `a' = −F(a) + p`, `b' = −F(b) + q` (right derivatives on `[0,T)`), then
  `‖a(t) − b(t)‖ ≤ ‖a(0) − b(0)‖ + ∫₀ᵗ m` for any continuous `m ≥ ‖p − q‖`.
* `gfstab`: for `Φ_{ε,δ} = Φ₀ + (ε/2)|w|² + (δ/2)|Xw − c|²` with `Φ₀` convex, and the gradient flows `w₀`, `w_{ε,δ}`
  from `0`:
  (i) `|w_{ε,δ}(t) − w₀(t)| ≤ ∫₀ᵗ (ε|w_{ε,δ}| + δ‖X‖|Xw_{ε,δ} − c|)`;
  (ii) `|w_{ε,δ}(t)| ≤ t|∇Φ_{ε,δ}(0)| ≤ t(|∇Φ₀(0)| + δ‖X‖|c|)`;
  (iii) for `t ≤ T`, `δ ≤ 1`: `|w_{ε,δ}(t) − w₀(t)| ≤ C(T,‖X‖)(ε + δ)(|∇Φ₀(0)| + |c|)` with
  `C = T(T(1 + ‖X‖)(1 + ‖X‖²) + ‖X‖)`.
The flows are continuous curves with the stated right derivatives on `[0, ∞)`.
-/
import Mathlib

open Real Set MeasureTheory intervalIntegral
open scoped InnerProductSpace RealInnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The gradient of a convex differentiable function is monotone. -/
theorem grad_monotone {Φ : E → ℝ} {G : E → E} (hc : ConvexOn ℝ univ Φ)
    (hG : ∀ w, HasFDerivAt Φ (innerSL ℝ (G w)) w) (x y : E) : 0 ≤ ⟪G x - G y, x - y⟫ := by
  set L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap y x
  have hL : ∀ s : ℝ, L s = y + s • (x - y) := fun s => by
    simp [L, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have hgc : ConvexOn ℝ univ (Φ ∘ L) := by
    simpa using hc.comp_affineMap L
  have hd : ∀ s, HasDerivAt (Φ ∘ L) ⟪G (L s), x - y⟫ s := fun s => by
    have hγ : HasDerivAt (fun s : ℝ => L s) (x - y) s := by
      simp_rw [hL]; simpa using ((hasDerivAt_id s).smul_const (x - y)).const_add y
    have := (hG (L s)).comp_hasDerivAt s hγ
    simpa [Function.comp_def] using this
  have hm := hgc.monotoneOn_deriv (fun s _ => (hd s).differentiableAt) (mem_univ 0) (mem_univ 1) zero_le_one
  rw [(hd 0).deriv, (hd 1).deriv, hL, hL] at hm
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hm
  rw [inner_sub_left]; linarith

/-- **Comparison of two perturbed monotone flows.** -/
theorem flow_compare {F : E → E} (hF : ∀ x y, 0 ≤ ⟪F x - F y, x - y⟫) {a b p q : ℝ → E} {m : ℝ → ℝ}
    {T : ℝ} (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (ha' : ∀ t ∈ Ico 0 T, HasDerivWithinAt a (-F (a t) + p t) (Ici t) t)
    (hb' : ∀ t ∈ Ico 0 T, HasDerivWithinAt b (-F (b t) + q t) (Ici t) t)
    (hm : Continuous m) (hpq : ∀ t ∈ Ico 0 T, ‖p t - q t‖ ≤ m t) :
    ∀ t ∈ Icc 0 T, ‖a t - b t‖ ≤ ‖a 0 - b 0‖ + ∫ s in (0:ℝ)..t, m s := by
  intro t ht
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := ε ^ 2
  have hη : 0 < η := by positivity
  set Δ : ℝ → E := fun s => a s - b s
  set f : ℝ → ℝ := fun s => √(⟪Δ s, Δ s⟫ + η)
  have hpos : ∀ s, 0 < ⟪Δ s, Δ s⟫ + η := fun s => by
    have := real_inner_self_nonneg (x := Δ s); linarith
  have hΔc : ContinuousOn Δ (Icc 0 T) := ha.sub hb
  have hfc : ContinuousOn f (Icc 0 T) :=
    ((hΔc.inner hΔc).add continuousOn_const).sqrt
  set Δ' : ℝ → E := fun s => -(F (a s) - F (b s)) + (p s - q s)
  have hΔ' : ∀ s ∈ Ico 0 T, HasDerivWithinAt Δ (Δ' s) (Ici s) s := fun s hs => by
    have := (ha' s hs).sub (hb' s hs)
    convert this using 1; simp only [Δ']; abel
  set f' : ℝ → ℝ := fun s => (⟪Δ s, Δ' s⟫ + ⟪Δ' s, Δ s⟫) / (2 * √(⟪Δ s, Δ s⟫ + η))
  have hf' : ∀ s ∈ Ico 0 T, HasDerivWithinAt f (f' s) (Ici s) s := fun s hs => by
    have h1 := ((hΔ' s hs).inner ℝ (hΔ' s hs)).add_const η
    exact h1.sqrt (hpos s).ne'
  set B : ℝ → ℝ := fun s => √(⟪Δ 0, Δ 0⟫ + η) + ∫ r in (0:ℝ)..s, m r
  have hB : ContinuousOn B (Icc 0 T) :=
    (continuous_const.add (continuous_primitive (hm.intervalIntegrable) 0)).continuousOn
  have hB' : ∀ s ∈ Ico 0 T, HasDerivWithinAt B (m s) (Ici s) s := fun s _ =>
    ((integral_hasDerivAt_right (hm.intervalIntegrable 0 s) hm.aestronglyMeasurable.stronglyMeasurableAtFilter
      hm.continuousAt).const_add _).hasDerivWithinAt
  have hbound : ∀ s ∈ Ico 0 T, f' s ≤ m s := fun s hs => by
    have hsq := Real.sqrt_pos.2 (hpos s)
    have e1 : ⟪Δ s, Δ' s⟫ + ⟪Δ' s, Δ s⟫ = 2 * ⟪Δ s, Δ' s⟫ := by rw [real_inner_comm (Δ' s)]; ring
    have e2 : ⟪Δ s, Δ' s⟫ = -⟪Δ s, F (a s) - F (b s)⟫ + ⟪Δ s, p s - q s⟫ := by
      simp only [Δ', inner_add_right, inner_neg_right]
    have hmono : 0 ≤ ⟪Δ s, F (a s) - F (b s)⟫ := by rw [real_inner_comm]; exact hF _ _
    have hcs : ⟪Δ s, p s - q s⟫ ≤ ‖Δ s‖ * m s :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hpq s hs) (norm_nonneg _))
    have hm0 : 0 ≤ m s := (norm_nonneg _).trans (hpq s hs)
    have hn : ‖Δ s‖ ≤ √(⟪Δ s, Δ s⟫ + η) := by
      rw [real_inner_self_eq_norm_sq]
      exact Real.le_sqrt_of_sq_le (by linarith)
    simp only [f']
    rw [e1, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn hm0]
  have hle := image_le_of_deriv_right_le_deriv_boundary hfc hf' (show f 0 ≤ B 0 by simp [f, B]) hB hB' hbound ht
  simp only [f, B] at hle
  have h1 : ‖Δ t‖ ≤ √(⟪Δ t, Δ t⟫ + η) := by
    rw [real_inner_self_eq_norm_sq]; exact Real.le_sqrt_of_sq_le (by linarith)
  have h2 : √(⟪Δ 0, Δ 0⟫ + η) ≤ ‖Δ 0‖ + ε := by
    rw [real_inner_self_eq_norm_sq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg (Δ 0)]
  show ‖Δ t‖ ≤ ‖Δ 0‖ + (∫ s in (0:ℝ)..t, m s) + ε
  linarith

variable {Fn : Type*} [NormedAddCommGroup Fn] [InnerProductSpace ℝ Fn] [CompleteSpace E] [CompleteSpace Fn]

/-- **`lem:gfstab`.** -/
theorem gfstab {Φ0 : E → ℝ} {G0 : E → E} (hc : ConvexOn ℝ univ Φ0)
    (hG : ∀ w, HasFDerivAt Φ0 (innerSL ℝ (G0 w)) w) (X : E →L[ℝ] Fn) (c : Fn) {ε δ T : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {w0 w1 : ℝ → E} (hc0 : Continuous w0) (hc1 : Continuous w1)
    (h00 : w0 0 = 0) (h10 : w1 0 = 0)
    (hd0 : ∀ t, 0 ≤ t → HasDerivWithinAt w0 (-G0 (w0 t)) (Ici t) t)
    (hd1 : ∀ t, 0 ≤ t → HasDerivWithinAt w1
      (-(G0 (w1 t) + ε • w1 t + δ • (ContinuousLinearMap.adjoint X) (X (w1 t) - c))) (Ici t) t) :
    (∀ t ∈ Icc 0 T, ‖w1 t - w0 t‖ ≤ ∫ s in (0:ℝ)..t, (ε * ‖w1 s‖ + δ * ‖X‖ * ‖X (w1 s) - c‖)) ∧
    (∀ t ∈ Icc 0 T, ‖w1 t‖ ≤ t * (‖G0 0‖ + δ * ‖X‖ * ‖c‖)) ∧
    (δ ≤ 1 → ∀ t ∈ Icc 0 T, ‖w1 t - w0 t‖ ≤
      T * (T * (1 + ‖X‖) * (1 + ‖X‖ ^ 2) + ‖X‖) * (ε + δ) * (‖G0 0‖ + ‖c‖)) := by
  set Xa := ContinuousLinearMap.adjoint X
  have hXa : ‖Xa‖ = ‖X‖ := LinearIsometryEquiv.norm_map _ _
  have hmono0 := grad_monotone hc hG
  set G1 : E → E := fun w => G0 w + ε • w + δ • Xa (X w - c)
  have hmono1 : ∀ x y, 0 ≤ ⟪G1 x - G1 y, x - y⟫ := fun x y => by
    have e : G1 x - G1 y = (G0 x - G0 y) + ε • (x - y) + δ • Xa (X (x - y)) := by
      simp only [G1, map_sub, smul_sub]; abel
    rw [e, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have := hmono0 x y
    positivity
  set pert : ℝ → E := fun s => ε • w1 s + δ • Xa (X (w1 s) - c)
  set m : ℝ → ℝ := fun s => ε * ‖w1 s‖ + δ * ‖X‖ * ‖X (w1 s) - c‖
  have hmc : Continuous m := by
    simp only [m]
    exact (continuous_const.mul hc1.norm).add (continuous_const.mul ((X.continuous.comp hc1).sub
      continuous_const).norm)
  have hpm : ∀ s, ‖-pert s - 0‖ ≤ m s := fun s => by
    rw [sub_zero, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hε, Real.norm_of_nonneg hδ]
    have := Xa.le_opNorm (X (w1 s) - c)
    rw [hXa] at this
    nlinarith [norm_nonneg (X (w1 s) - c), norm_nonneg X]
  -- (i)
  have part1 : ∀ t ∈ Icc 0 T, ‖w1 t - w0 t‖ ≤ ∫ s in (0:ℝ)..t, m s := by
    intro t ht
    have := flow_compare hmono0 hc1.continuousOn hc0.continuousOn
      (p := fun s => -pert s) (q := fun _ => 0)
      (fun s hs => by
        convert hd1 s hs.1 using 1; simp only [pert]; abel)
      (fun s hs => by simpa using hd0 s hs.1) hmc (fun s _ => hpm s) t ht
    simpa [h00, h10] using this
  -- (ii): compare `w1` with the constant curve `0`
  have part2 : ∀ t ∈ Icc 0 T, ‖w1 t‖ ≤ t * (‖G0 0‖ + δ * ‖X‖ * ‖c‖) := by
    intro t ht
    have hG10 : G1 0 = G0 0 - δ • Xa c := by simp [G1, sub_eq_add_neg]
    have hq : ‖G1 0‖ ≤ ‖G0 0‖ + δ * ‖X‖ * ‖c‖ := by
      rw [hG10]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hδ]
      have := Xa.le_opNorm c; rw [hXa] at this
      nlinarith [norm_nonneg c, norm_nonneg X]
    have := flow_compare hmono1 hc1.continuousOn (continuousOn_const (c := (0:E)))
      (p := fun _ => 0) (q := fun _ => G1 0) (m := fun _ => ‖G1 0‖)
      (fun s hs => by simpa [G1] using hd1 s hs.1)
      (fun s hs => by simpa using (hasDerivWithinAt_const s (Ici s) (0:E)))
      continuous_const (fun s _ => by simp) t ht
    simp only [h10, sub_zero, sub_self, norm_zero, zero_add, intervalIntegral.integral_const,
      smul_eq_mul] at this
    calc ‖w1 t‖ ≤ t * ‖G1 0‖ := this
      _ ≤ t * (‖G0 0‖ + δ * ‖X‖ * ‖c‖) := mul_le_mul_of_nonneg_left hq ht.1
  refine ⟨part1, part2, fun hδ1 t ht => ?_⟩
  -- (iii)
  set K := ‖G0 0‖ + ‖c‖
  have hK : 0 ≤ K := by positivity
  set nX := ‖X‖
  have hnX : 0 ≤ nX := norm_nonneg _
  have hmb : ∀ s ∈ Icc 0 t, m s ≤ (T * (1 + nX) * (1 + nX ^ 2) + nX) * (ε + δ) * K := by
    intro s hs
    have hsT : s ≤ T := hs.2.trans ht.2
    have hw : ‖w1 s‖ ≤ T * (1 + nX) * K := by
      have := part2 s ⟨hs.1, hsT⟩
      have h1 : ‖G0 0‖ + δ * nX * ‖c‖ ≤ (1 + nX) * K := by
        simp only [K]
        nlinarith [mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hnX (norm_nonneg c)),
          mul_nonneg hnX (norm_nonneg (G0 0)), norm_nonneg c]
      calc ‖w1 s‖ ≤ s * (‖G0 0‖ + δ * nX * ‖c‖) := this
        _ ≤ T * ((1 + nX) * K) := mul_le_mul hsT h1 (by positivity) (hs.1.trans hsT)
        _ = T * (1 + nX) * K := by ring
    have hXw : ‖X (w1 s) - c‖ ≤ nX * (T * (1 + nX) * K) + K := by
      refine (norm_sub_le _ _).trans (add_le_add ((X.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hw hnX)) ?_)
      simp only [K]; linarith [norm_nonneg (G0 0)]
    simp only [m]
    have a1 : ε * ‖w1 s‖ ≤ ε * (T * (1 + nX) * K) := mul_le_mul_of_nonneg_left hw hε
    have a2 : δ * nX * ‖X (w1 s) - c‖ ≤ δ * nX * (nX * (T * (1 + nX) * K) + K) :=
      mul_le_mul_of_nonneg_left hXw (by positivity)
    have hT : 0 ≤ T := ht.1.trans ht.2
    nlinarith [mul_nonneg hε (mul_nonneg (mul_nonneg hT (by positivity : (0:ℝ) ≤ 1 + nX)) hK),
      mul_nonneg hδ (mul_nonneg (mul_nonneg hT (by positivity : (0:ℝ) ≤ 1 + nX)) hK),
      mul_nonneg hε (mul_nonneg hnX hK), mul_nonneg hδ (mul_nonneg hnX hK),
      mul_nonneg (mul_nonneg hε hT) (mul_nonneg (by positivity : (0:ℝ) ≤ 1 + nX) (mul_nonneg (sq_nonneg nX) hK)),
      mul_nonneg (mul_nonneg hδ hT) (mul_nonneg (by positivity : (0:ℝ) ≤ 1 + nX) (mul_nonneg (sq_nonneg nX) hK))]
  have hint : ∫ s in (0:ℝ)..t, m s ≤ ∫ s in (0:ℝ)..t, (T * (1 + nX) * (1 + nX ^ 2) + nX) * (ε + δ) * K :=
    intervalIntegral.integral_mono_on ht.1 (hmc.intervalIntegrable 0 t) intervalIntegrable_const hmb
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  calc ‖w1 t - w0 t‖ ≤ ∫ s in (0:ℝ)..t, m s := part1 t ht
    _ ≤ t * ((T * (1 + nX) * (1 + nX ^ 2) + nX) * (ε + δ) * K) := hint
    _ ≤ T * ((T * (1 + nX) * (1 + nX ^ 2) + nX) * (ε + δ) * K) :=
        mul_le_mul_of_nonneg_right ht.2 (by have := ht.1.trans ht.2; positivity)
    _ = _ := by ring

/-- **`lem:gfstab`, the dual variables**: with `v = ℓ_δ'(Xw) = ℓ'(Xw) + δ(Xw − c)` and `ℓ'` `A`-Lipschitz,
`|v_{ε,δ} − v₀| ≤ A‖X‖|w_{ε,δ} − w₀| + δ|Xw_{ε,δ} − c|`. -/
theorem gfstab_dual (X : E →L[ℝ] Fn) (c : Fn) {δ A : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A) (dl : Fn → Fn)
    (hdl : ∀ z z', ‖dl z - dl z'‖ ≤ A * ‖z - z'‖) (w0 w1 : E) :
    ‖(dl (X w1) + δ • (X w1 - c)) - dl (X w0)‖ ≤ A * ‖X‖ * ‖w1 - w0‖ + δ * ‖X w1 - c‖ := by
  have e : (dl (X w1) + δ • (X w1 - c)) - dl (X w0) = (dl (X w1) - dl (X w0)) + δ • (X w1 - c) := by abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (hdl _ _).trans ?_
    rw [← map_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (X.le_opNorm _) hA
  · rw [norm_smul, Real.norm_of_nonneg hδ]

end FrozenCGMT
