/-
**Deterministic bounds for the continuous-time limit**, on the event `‖X‖ ≤ s`, `n⁻¹Σξ_i² ≤ m`.

* `opB_fro`, `gf_exists'`: every matrix is bounded, so the gradient flow always exists.
* `gradF0_le`: `‖∇Φ(0)‖² ≤ B₀ p`; `gf_sq_le`, `gf_v_sq_le`: `|w(t)|² ≤ T²B₀ p` and `|v(t)|² ≤ B₁ p` on `[0, T]`.
* `rdW`, `rdV`, `rdT`: the paths `w`, `v₂` and the endpoint `w(T)`, as linear functions of the Galerkin rows.
-/
import FrozenCGMT.BEN.Readout

open MeasureTheory RealInnerProductSpace Set FrozenCGMT.BENP Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.BENRow

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Every matrix is bounded. -/
lemma opB_fro (X : ι → κ → ℝ) : OpB X (√(∑ i, ∑ j, X i j ^ 2)) := by
  intro u x
  rw [Real.sq_sqrt (by positivity)]
  have h1 : bil X u x ^ 2 ≤ (∑ i, u i ^ 2) * ∑ i, (∑ j, X i j * x j) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 : ∑ i, (∑ j, X i j * x j) ^ 2 ≤ (∑ i, ∑ j, X i j ^ 2) * ∑ j, x j ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc _ ≤ _ := h1
    _ ≤ (∑ i, u i ^ 2) * ((∑ i, ∑ j, X i j ^ 2) * ∑ j, x j ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

section Bounds

variable {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L : ℝ} {ψ lp r' : ℝ → ℝ} (H : PsiHyp ψ A κ' B₃ B₄)
  (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (ξ : ι → ℝ)

include H hlp in
/-- **The gradient flow exists for every `X`.** -/
theorem gf_exists' (hL : 0 ≤ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r') : ∃ γ, IsGF X lp r' ξ γ :=
  gf_exists H hlp ξ (Real.sqrt_nonneg _) (opB_fro X) hL hr hr1

variable {α m : ℝ} (hs : 0 ≤ s) (hX : OpB X s) (hα : 0 ≤ α) (hnp : (Fintype.card ι : ℝ) = α * Fintype.card κ)
  (hξ : ∑ i, ξ i ^ 2 ≤ m * Fintype.card ι)

/-- The constant of `‖v(0)‖²/p`. -/
def V0c (α m A l0 : ℝ) : ℝ := 2 * α * (l0 ^ 2 + A ^ 2 * m)
/-- The constant of `‖∇Φ(0)‖²/p`. -/
def B0c (α m A l0 s r0 : ℝ) : ℝ := 2 * s ^ 2 * V0c α m A l0 + 2 * r0 ^ 2

include H hlp hnp hξ in
lemma dual0_le : ‖dualV X lp ξ 0‖ ^ 2 ≤ V0c α m A (lp 0) * Fintype.card κ := by
  rw [nsq]
  have h : ∀ i, dualV X lp ξ 0 i ^ 2 ≤ 2 * lp 0 ^ 2 + 2 * A ^ 2 * ξ i ^ 2 := fun i => by
    have e : dualV X lp ξ 0 i = lp (-ξ i) := by simp [dualV]
    have h1 := H.lp_lip hlp (-ξ i) 0
    rw [sub_zero, abs_neg] at h1
    have h2 : (lp (-ξ i) - lp 0) ^ 2 ≤ A ^ 2 * ξ i ^ 2 := by
      rw [← sq_abs, ← sq_abs (ξ i), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [e]
    nlinarith [sq_nonneg (lp (-ξ i) - 2 * lp 0)]
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left hξ (by positivity : 0 ≤ 2 * A ^ 2)
  rw [hnp] at this ⊢
  unfold V0c
  linarith

include H hlp hnp hξ hs hX in
/-- **`‖∇Φ(0)‖² ≤ B₀ p`.** -/
theorem gradF0_le : ‖gradF X lp r' ξ 0‖ ^ 2 ≤ B0c α m A (lp 0) s (r' 0) * Fintype.card κ := by
  set D := gradF X lp r' ξ 0
  set v := dualV X lp ξ 0
  have hv := dual0_le (X := X) H hlp ξ hnp hξ
  set R : EuclideanSpace ℝ κ := WithLp.toLp 2 fun _ => r' 0
  have e : ‖D‖ ^ 2 = bil X (fun i => v i) (fun j => D j) + ⟪R, D⟫ := by
    rw [nsq, inner_sum, bil, BENP.swap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : D j = ∑ i, X i j * v i + r' 0 := by simp [D, gradF, v]
    show D j ^ 2 = D j * ∑ i, X i j * v i + r' 0 * D j
    rw [sq]; nth_rewrite 1 [this]; ring
  have h1 : bil X (fun i => v i) (fun j => D j) ≤ s * ‖v‖ * ‖D‖ := (le_abs_self _).trans (bil_le hs hX v D)
  have h2 : ⟪R, D⟫ ≤ ‖R‖ * ‖D‖ := real_inner_le_norm _ _
  have hD : ‖D‖ ≤ s * ‖v‖ + ‖R‖ := by
    rcases (norm_nonneg D).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : ‖D‖ * ‖D‖ ≤ (s * ‖v‖ + ‖R‖) * ‖D‖ := by nlinarith
      exact le_of_mul_le_mul_right this h0
  have hR : ‖R‖ ^ 2 = r' 0 ^ 2 * Fintype.card κ := by
    rw [nsq]; simp [R, mul_comm]
  have h3 := pow_le_pow_left₀ (norm_nonneg D) hD 2
  have h4 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * s ^ 2)
  unfold B0c
  nlinarith [sq_nonneg (s * ‖v‖ - ‖R‖)]

variable (hμ : 0 ≤ μ) (hr : ML r' μ L) {γ : ℝ → EuclideanSpace ℝ κ} (hγ : IsGF X lp r' ξ γ)

include H hlp hμ hr hγ in
/-- `|w(t)| ≤ T‖∇Φ(0)‖`. -/
lemma gf_norm_le {T t : ℝ} (ht : t ∈ Icc 0 T) : ‖γ t‖ ≤ T * ‖gradF X lp r' ξ 0‖ := by
  have hsp : ∀ u ∈ Ico (0:ℝ) t, ‖-gradF X lp r' ξ (γ u)‖ ≤ ‖gradF X lp r' ξ 0‖ := fun u hu => by
    have := gf_speed (gradF_mono (X := X) ξ hμ (H.lp_mono hlp) hr) (IsGF.cont ξ hγ).continuousOn
      (fun t _ => (hγ.flow t).hasDerivWithinAt) hu.1
    rwa [hγ.zero, ← norm_neg (gradF X lp r' ξ (γ u))] at this
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u _ => (hγ.flow u).hasDerivWithinAt) hsp t (right_mem_Icc.2 ht.1)
  rw [hγ.zero, sub_zero, sub_zero, mul_comm] at this
  exact this.trans (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))

include H hlp hμ hr hγ hs hX hnp hξ in
/-- **`|w(t)|² ≤ T²B₀ p`.** -/
theorem gf_sq_le {T t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ j, γ t j ^ 2 ≤ T ^ 2 * B0c α m A (lp 0) s (r' 0) * Fintype.card κ := by
  rw [← nsq]
  have h := pow_le_pow_left₀ (norm_nonneg _) (gf_norm_le H hlp ξ hμ hr hγ ht) 2
  rw [mul_pow] at h
  have := mul_le_mul_of_nonneg_left (gradF0_le (r' := r') H hlp ξ hs hX hnp hξ) (sq_nonneg T)
  linarith

/-- The constant of `|v(t)|²/p`. -/
def B1c (α m A l0 s r0 T : ℝ) : ℝ := 2 * V0c α m A l0 + 2 * (A * s) ^ 2 * (T ^ 2 * B0c α m A l0 s r0)

include H hlp hμ hr hγ hs hX hnp hξ in
/-- **`|v(t)|² ≤ B₁ p`.** -/
theorem gf_v_sq_le {T t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ i, dualV X lp ξ (γ t) i ^ 2 ≤ B1c α m A (lp 0) s (r' 0) T * Fintype.card κ := by
  have hw := gf_sq_le H hlp ξ hs hX hnp hξ hμ hr hγ ht
  rw [← nsq] at hw ⊢
  have h0 := dual0_le (X := X) H hlp ξ hnp hξ
  have h1 := dualV_lip ξ hs hX H.hA.le (H.lp_lip hlp) (γ t) 0
  rw [sub_zero] at h1
  set v := dualV X lp ξ (γ t)
  set v0 := dualV X lp ξ 0
  have h2 : ‖v‖ ≤ A * s * ‖γ t‖ + ‖v0‖ := (norm_le_norm_sub_add v v0).trans (by linarith)
  have h3 := pow_le_pow_left₀ (norm_nonneg v) h2 2
  have h4 := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 * (A * s) ^ 2)
  unfold B1c
  nlinarith [sq_nonneg (A * s * ‖γ t‖ - ‖v0‖)]

end Bounds

/-! ### Readouts -/

section Read

variable {Kg : ℕ} {T : ℝ} (hT : 0 < T)
include hT

omit hT in
lemma ser_smul (T c : ℝ) (d : Fin Kg → ℝ) (t : ℝ) : ser T (c • d) t = c * ser T d t := by
  simp only [ser, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

omit hT in
lemma wpath_smul (T c : ℝ) (d : Fin Kg → ℝ) (t : ℝ) : wpath T (c • d) t = c * wpath T d t := by
  simp only [wpath, ser_smul]; exact intervalIntegral.integral_const_mul _ _

omit hT in
lemma Ac_smul (T c : ℝ) (y : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)) : Ac T (c • y) = c • Ac T y := by
  rw [Ac, Ac, ← mulVec_smul]; rfl

/-- `L²(0, T)`. -/
noncomputable abbrev L2T (T : ℝ) := Lp ℝ 2 (μT T)

lemma memW (y : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)) : MemLp (wpath T (Ac T y)) 2 (μT T) :=
  memLp_cont hT (continuous_wpath hT _).continuousOn

lemma memV (y : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)) : MemLp (ser T (Rc y)) 2 (μT T) :=
  memLp_cont hT (continuous_ser _ _).continuousOn

/-- **The path `w ∈ L²(0, T)` of an `R`-row.** -/
noncomputable def rdW : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) →ₗ[ℝ] L2T T where
  toFun y := (memW hT y).toLp _
  map_add' y y' := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun t => ?_)
    show wpath T (Ac T (y + y')) t = wpath T (Ac T y) t + wpath T (Ac T y') t
    rw [Ac_add, wpath_add]
  map_smul' c y := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun t => ?_)
    show wpath T (Ac T (c • y)) t = c * wpath T (Ac T y) t
    rw [Ac_smul, wpath_smul]

/-- **The path `v₂ ∈ L²(0, T)` of an `L`-row.** -/
noncomputable def rdV : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) →ₗ[ℝ] L2T T where
  toFun y := (memV hT y).toLp _
  map_add' y y' := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun t => ser_add T (Rc y) (Rc y') t)
  map_smul' c y := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun t => ser_smul T c (Rc y) t)

omit hT in
/-- **The endpoint `w(T)` of an `R`-row.** -/
noncomputable def rdT (T : ℝ) : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) →ₗ[ℝ] ℝ where
  toFun y := wpath T (Ac T y) T
  map_add' y y' := by rw [Ac_add, wpath_add]
  map_smul' c y := by rw [Ac_smul, wpath_smul]; rfl

/-- `‖f − g‖² = ∫₀ᵀ (f − g)²`. -/
lemma norm_sub_toLp {f g : ℝ → ℝ} (hf : MemLp f 2 (μT T)) (hg : MemLp g 2 (μT T)) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ t in (0:ℝ)..T, (f t - g t) ^ 2 := by
  rw [← MemLp.toLp_sub, norm_sq_toLp, intervalIntegral.integral_of_le hT.le]
  rfl

lemma norm_toLp {f : ℝ → ℝ} (hf : MemLp f 2 (μT T)) :
    ‖hf.toLp f‖ ^ 2 = ∫ t in (0:ℝ)..T, f t ^ 2 := by
  rw [norm_sq_toLp, intervalIntegral.integral_of_le hT.le]

/-- Integrating a pointwise bound on a sum of squares. -/
lemma sum_int_le {τ : Type*} [Fintype τ] (f : τ → ℝ → ℝ) (hf : ∀ j, Continuous (f j)) {B : ℝ}
    (h : ∀ t ∈ Icc 0 T, ∑ j, f j t ^ 2 ≤ B) : ∑ j, ∫ t in (0:ℝ)..T, f j t ^ 2 ≤ T * B := by
  rw [← intervalIntegral.integral_finsetSum (f := fun j t => f j t ^ 2)
    fun j _ => ((hf j).pow 2).intervalIntegrable _ _]
  refine (intervalIntegral.integral_mono_on hT.le
    ((continuous_finsetSum _ fun j _ => (hf j).pow 2).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) h).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- The components of `∫|e|²`. -/
lemma int_sq_parts {z : Path ι κ} (hw : ∀ j, Continuous (z.w j)) (h2 : ∀ i, Continuous (z.v2 i))
    (h1 : ∀ i, Continuous (z.v1 i)) (hρ : ∀ j, Continuous (z.ρ j)) :
    ∑ j, ∫ t in (0:ℝ)..T, z.w j t ^ 2 ≤ ∫ t in (0:ℝ)..T, z.sq t ∧
      ∑ i, ∫ t in (0:ℝ)..T, z.v2 i t ^ 2 ≤ ∫ t in (0:ℝ)..T, z.sq t := by
  have cw := continuous_finsetSum Finset.univ fun j _ => (hw j).pow 2
  have c2 := continuous_finsetSum Finset.univ fun i _ => (h2 i).pow 2
  have c1 := continuous_finsetSum Finset.univ fun i _ => (h1 i).pow 2
  have cρ := continuous_finsetSum Finset.univ fun j _ => (hρ j).pow 2
  have cs : Continuous z.sq := ((cw.add c2).add c1).add cρ
  have p1 : ∀ t, 0 ≤ ∑ j, z.w j t ^ 2 := fun t => by positivity
  have p2 : ∀ t, 0 ≤ ∑ i, z.v2 i t ^ 2 := fun t => by positivity
  have p3 : ∀ t, 0 ≤ ∑ i, z.v1 i t ^ 2 := fun t => by positivity
  have p4 : ∀ t, 0 ≤ ∑ j, z.ρ j t ^ 2 := fun t => by positivity
  constructor
  · rw [← intervalIntegral.integral_finsetSum (f := fun j t => z.w j t ^ 2) fun j _ => ((hw j).pow 2).intervalIntegrable _ _]
    refine intervalIntegral.integral_mono_on hT.le (cw.intervalIntegrable _ _) (cs.intervalIntegrable _ _)
      fun t _ => ?_
    have := p2 t; have := p3 t; have := p4 t
    simp only [Path.sq]; linarith
  · rw [← intervalIntegral.integral_finsetSum (f := fun i t => z.v2 i t ^ 2) fun j _ => ((h2 j).pow 2).intervalIntegrable _ _]
    refine intervalIntegral.integral_mono_on hT.le (c2.intervalIntegrable _ _) (cs.intervalIntegrable _ _)
      fun t _ => ?_
    have := p1 t; have := p3 t; have := p4 t
    simp only [Path.sq]; linarith

end Read

end FrozenCGMT.BENRow
