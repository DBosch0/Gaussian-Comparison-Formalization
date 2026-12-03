/-
**Two-term Galerkin row functionals** `f(y) = T(∫₀¹ ψ(⟪Φa, y⟫) − ∫₀¹ ψ(⟪Φb, y⟫))` for smooth paths `Φa, Φb`:
gradient, first three derivatives, their bounds, the gradient is `C³`, and the Hessian form. `BEN/RowL` is the case
`Φa = Φ₂, Φb = Φ₁`; the regularised `R`-rows (`thm:reg`) use `Φa = Ψ` (the path of `w`), `Φb = −Φ_ρ`.
-/
import FrozenCGMT.BEN.RowL

open MeasureTheory intervalIntegral RealInnerProductSpace

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace FrozenCGMT.BENRow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `T (G(ψ^{(k+1)}, Φa, Aa) − G(ψ^{(k+1)}, Φb, Ab))`. -/
noncomputable def P2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (ψ : ℝ → ℝ) (T : ℝ)
    (Φa Φb : ℝ → E) (k : ℕ) (Aa Ab : ℝ → F) (y : E) : F :=
  T • (G (iteratedDeriv (k + 1) ψ) Φa Aa y - G (iteratedDeriv (k + 1) ψ) Φb Ab y)

/-- `T (∫ ψ(⟪Φa,·⟫) − ∫ ψ(⟪Φb,·⟫))`. -/
noncomputable def f2 (ψ : ℝ → ℝ) (T : ℝ) (Φa Φb : ℝ → E) (y : E) : ℝ :=
  T * (G ψ Φa (fun _ => (1:ℝ)) y - G ψ Φb (fun _ => (1:ℝ)) y)

variable {ψ : ℝ → ℝ} {A κ B₃ B₄ : ℝ} (H : PsiHyp ψ A κ B₃ B₄) (T : ℝ) {Φa Φb : ℝ → E}

namespace PsiHyp

include H

lemma hasFDerivAt_P2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (k : ℕ)
    (hk : k + 1 < 4) {B : ℝ} (hB : ∀ u, |iteratedDeriv (k + 2) ψ u| ≤ B) (hΦa : Continuous Φa)
    (hΦb : Continuous Φb) {Aa Ab : ℝ → F} (hAa : Continuous Aa) (hAb : Continuous Ab) (y : E) :
    HasFDerivAt (P2 ψ T Φa Φb k Aa Ab) (P2 ψ T Φa Φb (k + 1) (up Φa Aa) (up Φb Ab) y) y := by
  have h1 := hasFDerivAt_G (H.hd (k + 1) hk) (H.cont (k + 2) (by omega)) hB hΦa hAa y
  have h2 := hasFDerivAt_G (H.hd (k + 1) hk) (H.cont (k + 2) (by omega)) hB hΦb hAb y
  exact (h1.sub h2).const_smul T

lemma fderiv_P2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (k : ℕ)
    (hk : k + 1 < 4) {B : ℝ} (hB : ∀ u, |iteratedDeriv (k + 2) ψ u| ≤ B) (hΦa : Continuous Φa)
    (hΦb : Continuous Φb) {Aa Ab : ℝ → F} (hAa : Continuous Aa) (hAb : Continuous Ab) :
    fderiv ℝ (P2 ψ T Φa Φb k Aa Ab) = P2 ψ T Φa Φb (k + 1) (up Φa Aa) (up Φb Ab) :=
  funext fun y => (H.hasFDerivAt_P2 T k hk hB hΦa hΦb hAa hAb y).fderiv

lemma norm_P2_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (k : ℕ)
    (hk : k + 1 ≤ 4) (hT : 0 ≤ T) {B : ℝ} (hB : ∀ u, |iteratedDeriv (k + 1) ψ u| ≤ B) (hΦa : Continuous Φa)
    (hΦb : Continuous Φb) {Aa Ab : ℝ → F} (hAa : Continuous Aa) (hAb : Continuous Ab) (y : E) :
    ‖P2 ψ T Φa Φb k Aa Ab y‖ ≤ T * (B * (∫ t in (0:ℝ)..1, ‖Aa t‖) + B * ∫ t in (0:ℝ)..1, ‖Ab t‖) := by
  rw [P2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hT]
  have a1 := norm_G_le (H.cont _ hk) hB hΦa hAa y
  have a2 := norm_G_le (H.cont _ hk) hB hΦb hAb y
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add a1 a2)) hT

lemma contDiff_G1' {Φ : ℝ → E} (hΦ : ContDiff ℝ ⊤ Φ) : ContDiff ℝ 3 (G (iteratedDeriv 1 ψ) Φ Φ) := by
  have h4 : ContDiff ℝ 3 Φ := hΦ.of_le le_top
  have hf : ContDiff ℝ 3 (fun p : E × ℝ => iteratedDeriv 1 ψ ⟪Φ p.2, p.1⟫ • Φ p.2) :=
    (H.cd1.comp ((h4.comp contDiff_snd).inner ℝ contDiff_fst)).smul (h4.comp contDiff_snd)
  exact hf.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)

lemma contDiff_P2 (ha : ContDiff ℝ ⊤ Φa) (hb : ContDiff ℝ ⊤ Φb) : ContDiff ℝ 3 (P2 ψ T Φa Φb 0 Φa Φb) :=
  ((H.contDiff_G1' ha).sub (H.contDiff_G1' hb)).const_smul T

lemma inner_P2 (hΦa : Continuous Φa) (hΦb : Continuous Φb) (y v w : E) :
    ⟪P2 ψ T Φa Φb 1 (up Φa Φa) (up Φb Φb) y v, w⟫ =
      T * ((∫ t in (0:ℝ)..1, iteratedDeriv 2 ψ ⟪Φa t, y⟫ * (⟪Φa t, v⟫ * ⟪Φa t, w⟫)) -
        ∫ t in (0:ℝ)..1, iteratedDeriv 2 ψ ⟪Φb t, y⟫ * (⟪Φb t, v⟫ * ⟪Φb t, w⟫)) := by
  rw [P2, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, real_inner_smul_left, inner_sub_left,
    inner_G_up (H.cont 2 (by norm_num)) hΦa, inner_G_up (H.cont 2 (by norm_num)) hΦb]

lemma inner_P2_symm (hΦa : Continuous Φa) (hΦb : Continuous Φb) (y v w : E) :
    ⟪P2 ψ T Φa Φb 1 (up Φa Φa) (up Φb Φb) y v, w⟫ = ⟪v, P2 ψ T Φa Φb 1 (up Φa Φa) (up Φb Φb) y w⟫ := by
  rw [real_inner_comm _ v, H.inner_P2 T hΦa hΦb, H.inner_P2 T hΦa hΦb]
  congr 2 <;> exact integral_congr fun t _ => by ring

lemma hasFDerivAt_f2 (hΦa : Continuous Φa) (hΦb : Continuous Φb) (y : E) :
    HasFDerivAt (f2 ψ T Φa Φb) (innerSL ℝ (P2 ψ T Φa Φb 0 Φa Φb y)) y := by
  have h1 := hasFDerivAt_G_scalar H.hd0 (H.cont 1 (by norm_num)) hΦa y
  have h2 := hasFDerivAt_G_scalar H.hd0 (H.cont 1 (by norm_num)) hΦb y
  have := (h1.sub h2).const_mul T
  convert this using 1
  · funext v; rfl
  · ext v
    simp [P2, inner_sub_left, real_inner_smul_left]

lemma G_growth' {Φ : ℝ → E} (hΦ : Continuous Φ) :
    ∃ C, ∀ y : E, |G ψ Φ (fun _ => (1:ℝ)) y| ≤ C * (1 + ‖y‖) ^ 2 := by
  obtain ⟨M0, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hΦ.continuousOn (s := Set.Icc (0:ℝ) 1))
  set M := max M0 0
  have hM0 : 0 ≤ M := le_max_right _ _
  set C₀ := |ψ 0| + |iteratedDeriv 1 ψ 0| * M + κ * M ^ 2
  refine ⟨C₀, fun y => ?_⟩
  have hy := norm_nonneg y
  have hpt : ∀ s ∈ Set.uIoc (0:ℝ) 1, ‖ψ ⟪Φ s, y⟫ • (1:ℝ)‖ ≤ C₀ * (1 + ‖y‖) ^ 2 := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hb : |⟪Φ s, y⟫| ≤ M * ‖y‖ := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((hM s (Set.Ioc_subset_Icc_self hs)).trans (le_max_left _ _)) hy)
    rw [smul_eq_mul, mul_one, Real.norm_eq_abs]
    refine (H.growth _).trans ?_
    have hsq : ⟪Φ s, y⟫ ^ 2 ≤ (M * ‖y‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have k0 := H.κ_pos.le
    have a1 : |iteratedDeriv 1 ψ 0| * |⟪Φ s, y⟫| ≤ |iteratedDeriv 1 ψ 0| * M * (1 + ‖y‖) ^ 2 := by
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left (hb.trans ?_) (abs_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ hM0; nlinarith
    have a2 : κ * ⟪Φ s, y⟫ ^ 2 ≤ κ * M ^ 2 * (1 + ‖y‖) ^ 2 := by
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left (hsq.trans ?_) k0
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    have a0 : |ψ 0| ≤ |ψ 0| * (1 + ‖y‖) ^ 2 := le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
    simp only [C₀, add_mul]; linarith
  have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simpa [G] using this

lemma f2_growth (hΦa : Continuous Φa) (hΦb : Continuous Φb) :
    ∃ C, ∀ y : E, |f2 ψ T Φa Φb y| ≤ C * (1 + ‖y‖) ^ 2 := by
  obtain ⟨C1, h1⟩ := H.G_growth' hΦa
  obtain ⟨C2, h2⟩ := H.G_growth' hΦb
  refine ⟨|T| * (C1 + C2), fun y => ?_⟩
  rw [f2, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  have := add_le_add (h1 y) (h2 y); linarith

lemma continuous_f2 (hΦa : Continuous Φa) (hΦb : Continuous Φb) : Continuous (f2 ψ T Φa Φb) :=
  continuous_iff_continuousAt.2 fun y => (H.hasFDerivAt_f2 T hΦa hΦb y).continuousAt

end PsiHyp

end FrozenCGMT.BENRow
