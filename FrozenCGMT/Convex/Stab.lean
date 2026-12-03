/-
**Uniform stability of the gradient flow, in the normalised norm** (`lem:gfstab` on the event `‖X‖ ≤ s`,
`n⁻¹Σξ_i² ≤ m`, as it is used in the proof of `thm:convex`).

`γ₀` is the gradient flow of `Σ_i l((Xw)_i − ξ_i) + Σ_j r(w_j)` for merely convex `l`, `r`, and `γ` the one of the
regularised problem (`l_δ`, `r_ε`), `0 < ε, δ ≤ 1`.
* `gf0_exists`: the flow of the merely convex problem exists.
* `reg_bounds`: `|γ(t)|² ≤ C_w² p` and `|v(t)|² ≤ B₁ p` on `[0, T]`, uniformly in `ε, δ`.
* `stab_w`, `stab_v`: `|γ(t) − γ₀(t)|² ≤ D_w² (ε+δ)² p` and `|v(t) − v₀(t)|² ≤ D_v² (ε+δ)² p`.
The constants do not depend on `n`, `ε`, `δ`.
-/
import FrozenCGMT.Convex.Conj
import FrozenCGMT.GFStab

open MeasureTheory RealInnerProductSpace Set FrozenCGMT.BENP

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.BENRow

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "Ew" => EuclideanSpace ℝ κ
local notation "Ev" => EuclideanSpace ℝ ι

/-- `(Xᵀu)_j`. -/
noncomputable def XTv (X : ι → κ → ℝ) (u : Ev) : Ew := WithLp.toLp 2 fun j => ∑ i, X i j * u i

/-- `Xw − ξ`. -/
noncomputable def resid (X : ι → κ → ℝ) (ξ : ι → ℝ) (w : Ew) : Ev := WithLp.toLp 2 fun i => ∑ j, X i j * w j - ξ i

section Basic

variable {X : ι → κ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hX : OpB X s)
include hs hX

lemma XTv_le (u : Ev) : ‖XTv X u‖ ≤ s * ‖u‖ := by
  set D := XTv X u
  have e : ‖D‖ ^ 2 = bil X (fun i => u i) (fun j => D j) := by
    rw [nsq, bil, BENP.swap]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq]
    rfl
  have h1 := (le_abs_self _).trans (bil_le hs hX u D)
  rw [← e] at h1
  rcases (norm_nonneg D).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h1) h0

lemma resid_le (ξ : ι → ℝ) (w : Ew) : ‖resid X ξ w‖ ≤ s * ‖w‖ + ‖(WithLp.toLp 2 ξ : Ev)‖ := by
  set u : Ev := WithLp.toLp 2 fun i => ∑ j, X i j * w j
  have hu : ‖u‖ ≤ s * ‖w‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [nsq]; exact Xw_le hs hX w
  have e : resid X ξ w = u - WithLp.toLp 2 ξ := rfl
  rw [e]
  exact (norm_sub_le _ _).trans (by linarith)

end Basic

section Stab

variable {X : ι → κ → ℝ} {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
include Hl Hr

/-- **The gradient flow of the merely convex problem exists.** -/
theorem gf0_exists (X : ι → κ → ℝ) (ξ : ι → ℝ) : ∃ γ, IsGF X (iteratedDeriv 1 l) (iteratedDeriv 1 r) ξ γ := by
  have hA := Hl.hA
  have hL := Hr.hA
  set s := √(∑ i, ∑ j, X i j ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hlip : LipschitzWith (A * s ^ 2 + L).toNNReal
      fun w => -gradF X (iteratedDeriv 1 l) (iteratedDeriv 1 r) ξ w := by
    refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, neg_sub_neg, norm_sub_rev]
    exact gradF_lip ξ hs (opB_fro X) hA hL Hl.ml.lip Hr.ml w w'
  obtain ⟨γ, h0, h⟩ := flow_exists hlip (gradF_contDiff ξ Hl.cd1 Hr.cd1).neg 0
  exact ⟨γ, h0, h⟩

/-- The gradient of the regularised problem. -/
lemma gradF_reg (ξ : ι → ℝ) (ε δ : ℝ) (w : Ew) :
    gradF X (iteratedDeriv 1 (regl l δ)) (iteratedDeriv 1 (regl r ε)) ξ w =
      gradF X (iteratedDeriv 1 l) (iteratedDeriv 1 r) ξ w + (ε • w + δ • XTv X (resid X ξ w)) := by
  ext j
  simp only [gradF, dualV, XTv, resid, Hl.reg1, Hr.reg1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  have e : ∀ i, X i j * (δ * (∑ j, X i j * w j - ξ i)) = δ * (X i j * (∑ j, X i j * w j - ξ i)) := fun i => by ring
  simp only [← Finset.mul_sum, e]
  ring

lemma dualV_reg (ξ : ι → ℝ) (δ : ℝ) (w : Ew) :
    dualV X (iteratedDeriv 1 (regl l δ)) ξ w = dualV X (iteratedDeriv 1 l) ξ w + δ • resid X ξ w := by
  ext i
  simp only [dualV, resid, Hl.reg1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

variable {s α m ε δ T : ℝ} (hs : 0 ≤ s) (hX : OpB X s) (hα : 0 ≤ α) (hm : 0 ≤ m)
  (hnp : (Fintype.card ι : ℝ) = α * Fintype.card κ) {ξ : ι → ℝ} (hξ : ∑ i, ξ i ^ 2 ≤ m * Fintype.card ι)
  (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 0 < T)

omit Hl Hr in
/-- The constant of `|w(t)|²/p`. -/
def Cw2 (α m A l0 s r0 T : ℝ) : ℝ := T ^ 2 * B0c α m (A + 1) l0 s r0

omit Hl Hr in
/-- The constant of `|v(t)|²/p`. -/
def Cv2 (α m A l0 s r0 T : ℝ) : ℝ := B1c α m (A + 1) l0 s r0 T

omit Hl Hr [Fintype ι] [Fintype κ] in
lemma consts_mono {α m A l0 s r0 T δ : ℝ} (hα : 0 ≤ α) (hm : 0 ≤ m) (hA : 0 ≤ A) (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) : 0 ≤ Cw2 α m A l0 s r0 T ∧ 0 ≤ Cv2 α m A l0 s r0 T ∧
      T ^ 2 * B0c α m (A + δ) l0 s r0 ≤ Cw2 α m A l0 s r0 T ∧ B1c α m (A + δ) l0 s r0 T ≤ Cv2 α m A l0 s r0 T := by
  have h1 : A + δ ≤ A + 1 := by linarith
  have h0 : 0 ≤ A + δ := by linarith
  have h2 : 0 ≤ A + 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Cw2 B0c V0c; positivity
  · unfold Cv2 B1c B0c V0c; positivity
  · unfold Cw2 B0c V0c; gcongr
  · unfold Cv2 B1c B0c V0c; gcongr

variable {γ γ₀ : ℝ → EuclideanSpace ℝ κ}

include hs hX hα hm hnp hξ hε hδ hδ1 in
/-- **Bounds for the regularised flows, uniform in `ε, δ`.** -/
theorem reg_bounds (h : IsGF X (iteratedDeriv 1 (regl l δ)) (iteratedDeriv 1 (regl r ε)) ξ γ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖γ t‖ ^ 2 ≤ Cw2 α m A (iteratedDeriv 1 l 0) s (iteratedDeriv 1 r 0) T * Fintype.card κ ∧
    ‖dualV X (iteratedDeriv 1 (regl l δ)) ξ (γ t)‖ ^ 2 ≤
      Cv2 α m A (iteratedDeriv 1 l 0) s (iteratedDeriv 1 r 0) T * Fintype.card κ := by
  obtain ⟨ψ, Hψ, hinv, -⟩ := conj_psiHyp (Hl.reg hδ)
  have hr := (Hr.reg hε).ml
  have hμ : 0 ≤ 1 / (1 / ε) := by positivity
  have e1 : iteratedDeriv 1 (regl l δ) 0 = iteratedDeriv 1 l 0 := by rw [Hl.reg1]; simp
  have e2 : iteratedDeriv 1 (regl r ε) 0 = iteratedDeriv 1 r 0 := by rw [Hr.reg1]; simp
  obtain ⟨-, -, c1, c2⟩ := consts_mono (l0 := iteratedDeriv 1 l 0) (r0 := iteratedDeriv 1 r 0) (T := T)
    hα hm Hl.hA hs hδ.le hδ1
  have b1 := gf_sq_le Hψ hinv ξ hs hX hnp hξ hμ hr h ht
  have b2 := gf_v_sq_le Hψ hinv ξ hs hX hnp hξ hμ hr h ht
  rw [e1, e2] at b1 b2
  rw [nsq, nsq]
  exact ⟨b1.trans (mul_le_mul_of_nonneg_right c1 (Nat.cast_nonneg _)),
    b2.trans (mul_le_mul_of_nonneg_right c2 (Nat.cast_nonneg _))⟩

omit Hl Hr in
/-- The constants of the stability bounds. -/
noncomputable def Cp (α m cw s : ℝ) : ℝ := √cw + s * (s * √cw + √(m * α))

omit Hl Hr in
/-- The constant of `|w − w₀|`. -/
noncomputable def Dw (α m cw s T : ℝ) : ℝ := T * Cp α m cw s

omit Hl Hr in
/-- The constant of `|v − v₀|`. -/
noncomputable def Dv (α m cw s T A : ℝ) : ℝ := A * s * Dw α m cw s T + (s * √cw + √(m * α))

include hs hX hα hm hnp hξ hε hδ hδ1 hT in
/-- **Stability of the flow and of the dual variable.** -/
theorem stab (h₀ : IsGF X (iteratedDeriv 1 l) (iteratedDeriv 1 r) ξ γ₀)
    (h : IsGF X (iteratedDeriv 1 (regl l δ)) (iteratedDeriv 1 (regl r ε)) ξ γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖γ t - γ₀ t‖ ^ 2 ≤ (Dw α m (Cw2 α m A (iteratedDeriv 1 l 0) s (iteratedDeriv 1 r 0) T) s T) ^ 2 *
      (ε + δ) ^ 2 * Fintype.card κ ∧
    ‖dualV X (iteratedDeriv 1 (regl l δ)) ξ (γ t) - dualV X (iteratedDeriv 1 l) ξ (γ₀ t)‖ ^ 2 ≤
      (Dv α m (Cw2 α m A (iteratedDeriv 1 l 0) s (iteratedDeriv 1 r 0) T) s T A) ^ 2 *
      (ε + δ) ^ 2 * Fintype.card κ := by
  have hA := Hl.hA
  set cw := Cw2 α m A (iteratedDeriv 1 l 0) s (iteratedDeriv 1 r 0) T
  have hcw : 0 ≤ cw := (consts_mono hα hm hA hs hδ.le hδ1).1
  set p : ℝ := (Fintype.card κ : ℝ)
  have hp : 0 ≤ p := Nat.cast_nonneg _
  set a := √p
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = p := Real.sq_sqrt hp
  set cx := √(m * α)
  have hcx : 0 ≤ cx := Real.sqrt_nonneg _
  have hcs : 0 ≤ √cw := Real.sqrt_nonneg _
  have hξn : ‖(WithLp.toLp 2 ξ : Ev)‖ ≤ cx * a := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [nsq, mul_pow, Real.sq_sqrt (by positivity), ha2]
    refine hξ.trans (le_of_eq ?_)
    rw [hnp]; ring
  have hw : ∀ u ∈ Icc (0:ℝ) T, ‖γ u‖ ≤ √cw * a := fun u hu => by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hcw, ha2]
    exact (reg_bounds Hl Hr hs hX hα hm hnp hξ hε hδ hδ1 h hu).1
  have hres : ∀ u ∈ Icc (0:ℝ) T, ‖resid X ξ (γ u)‖ ≤ (s * √cw + cx) * a := fun u hu => by
    have := mul_le_mul_of_nonneg_left (hw u hu) hs
    have := resid_le hs hX ξ (γ u)
    nlinarith
  set q : ℝ → Ew := fun u => -(ε • γ u + δ • XTv X (resid X ξ (γ u)))
  have hq : ∀ u ∈ Icc (0:ℝ) T, ‖q u‖ ≤ (ε + δ) * (Cp α m cw s * a) := fun u hu => by
    have h1 := hw u hu
    have h2 : ‖XTv X (resid X ξ (γ u))‖ ≤ s * ((s * √cw + cx) * a) :=
      (XTv_le hs hX _).trans (mul_le_mul_of_nonneg_left (hres u hu) hs)
    simp only [q, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hε.le, Real.norm_of_nonneg hδ.le]
    have h3 := mul_le_mul_of_nonneg_left h1 hε.le
    have h4 := mul_le_mul_of_nonneg_left h2 hδ.le
    have p1 : 0 ≤ ε * (s * ((s * √cw + cx) * a)) := by positivity
    have p2 : 0 ≤ δ * (√cw * a) := by positivity
    have e : (ε + δ) * (Cp α m cw s * a) = ε * (√cw * a) + δ * (√cw * a) +
      ε * (s * ((s * √cw + cx) * a)) + δ * (s * ((s * √cw + cx) * a)) := by unfold Cp; ring
    rw [e]; linarith
  have hm0 : ∀ a b, 0 ≤ (iteratedDeriv 1 l a - iteratedDeriv 1 l b) * (a - b) := fun a b => by
    have := Hl.ml.mono a b
    rwa [zero_mul] at this
  have hmono := gradF_mono (X := X) (lp := iteratedDeriv 1 l) ξ le_rfl hm0 Hr.ml
  have hcmp := flow_compare (T := T) (a := γ) (b := γ₀) (p := q) (q := fun _ => 0)
    (m := fun _ => (ε + δ) * (Cp α m cw s * a)) hmono
    (IsGF.cont ξ h).continuousOn (IsGF.cont ξ h₀).continuousOn
    (fun u _ => by
      refine (h.flow u).hasDerivWithinAt.congr_deriv ?_
      rw [gradF_reg Hl Hr]; simp only [q]; abel)
    (fun u _ => by simpa using (h₀.flow u).hasDerivWithinAt)
    continuous_const (fun u hu => by rw [sub_zero]; exact hq u (Ico_subset_Icc_self hu)) t ht
  rw [h.zero, h₀.zero, sub_zero, norm_zero, zero_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hcmp
  have hC : 0 ≤ Cp α m cw s := by unfold Cp; positivity
  have hΔ : ‖γ t - γ₀ t‖ ≤ Dw α m cw s T * (ε + δ) * a := by
    refine hcmp.trans ((mul_le_mul_of_nonneg_right ht.2 (by positivity)).trans (le_of_eq ?_))
    unfold Dw; ring
  have hD : 0 ≤ Dw α m cw s T := by unfold Dw; positivity
  refine ⟨?_, ?_⟩
  · refine (pow_le_pow_left₀ (norm_nonneg _) hΔ 2).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, ha2]
  · have hv : ‖dualV X (iteratedDeriv 1 (regl l δ)) ξ (γ t) - dualV X (iteratedDeriv 1 l) ξ (γ₀ t)‖ ≤
        Dv α m cw s T A * (ε + δ) * a := by
      rw [dualV_reg Hl Hr, show ∀ x y z : Ev, x + y - z = (x - z) + y from fun x y z => by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      have h1 := (dualV_lip ξ hs hX hA Hl.ml.lip (γ t) (γ₀ t)).trans
        (mul_le_mul_of_nonneg_left hΔ (by positivity))
      have h2 := mul_le_mul_of_nonneg_left (hres t ht) hδ.le
      have p1 : 0 ≤ ε * ((s * √cw + cx) * a) := by positivity
      have e : Dv α m cw s T A * (ε + δ) * a = A * s * (Dw α m cw s T * (ε + δ) * a) +
        ε * ((s * √cw + cx) * a) + δ * ((s * √cw + cx) * a) := by unfold Dv; ring
      rw [e]; linarith
    refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, ha2]

end Stab

end FrozenCGMT.BENRow
