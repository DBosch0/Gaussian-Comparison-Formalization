/-
**Probabilistic restatement of `lem:galerkin` with `C¹` sources (and normalized `H¹`-seminorm constants).**

* `Gs0_sq_le_lp`, `Gs0_sq_le`: normalized bounds on `‖G(0, 0)‖²` on `OpB X s`, both in terms of `∑ (ℓ'(-ξ_i))²`
  (matching the paper's `lem:galerkin` display) and in terms of `n⁻¹ ∑ ξ_i² ≤ m`.
* `Uh1_sq_le`, `C1src_le`: dimension-free normalized bounds `C1src ≤ C1norm · p` for `C¹` sources whose normalized
  `H¹` norms `p⁻¹ ‖h^L(0)‖²`, `p⁻¹ ‖h^R(0)‖²`, `p⁻¹ ∫₀ᵀ ‖h^L'(t)‖² dt`, `p⁻¹ ∫₀ᵀ ‖h^R'(t)‖² dt` are bounded.
* `galerkin_rate_h1_norm`, `galerkin_rate_h1_sqrt`: deterministic `O(1/K²)` (squared) and `O(1/K)` (root) normalized
  `lem:galerkin` bounds with `C¹` sources on `OpB X s`, uniformly in `n, p, K ≥ 1`.
* `opB_exp`: exponential operator-norm tail on `Pc (Fin (N n)) (Fin (M n)) PL`:
  `∃ c > 0, ∀ᶠ n, P(¬ OpB (Xm ω) (√α + 2)) ≤ 3 exp(-c · M n)`.
* `galerkin_src_exp`: **probabilistic `lem:galerkin` with `C¹` sources and exponential probability** `≥ 1 - 3 exp(-c p)`,
  with the explicit `1 + |ℓ'(-y)| / √n` factor from the paper (and no moment assumption on `PL`).
* `galerkin_src_prob`: **probabilistic `lem:galerkin` with `C¹` sources on `GalFam.good`** (probability `→ 1` under
  `E‖ξ‖⁴ < ∞`), with completely dimension-free `O(1/K)` constants independent of `n` and `K`.
-/
import FrozenCGMT.BEN.GradFlowH1
import FrozenCGMT.BEN.ContinuousT
import FrozenCGMT.Gaussian.OpNormExp

open MeasureTheory intervalIntegral RealInnerProductSpace Set Filter Topology FrozenCGMT.BENP
open FrozenCGMT.Gauss

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.BENRow

/-! ### Normalized deterministic bounds on `‖G(0, 0)‖²`, `Uh1²`, and `C1src` -/

section DetNorm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Cauchy–Schwarz on `[0, T]`: `(∫₀ᵀ f)² ≤ T · ∫₀ᵀ f²` for continuous `f`. -/
lemma int_sq_le_T_mul_int_sq {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0:ℝ)..T, f t) ^ 2 ≤ T * ∫ t in (0:ℝ)..T, f t ^ 2 := by
  have h1 : ∀ a : ℝ, 0 ≤ ∫ t in (0:ℝ)..T, (f t - a) ^ 2 := fun a =>
    intervalIntegral.integral_nonneg hT fun t _ => sq_nonneg _
  have h2 : ∀ a : ℝ, ∫ t in (0:ℝ)..T, (f t - a) ^ 2 =
      (∫ t in (0:ℝ)..T, f t ^ 2) - 2 * a * (∫ t in (0:ℝ)..T, f t) + a ^ 2 * T := fun a => by
    have e : ∀ t, (f t - a) ^ 2 = f t ^ 2 - 2 * a * f t + a ^ 2 := fun t => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (f := fun t => f t ^ 2 - 2 * a * f t) (g := fun _ => a ^ 2)
          (((hf.pow 2).sub (continuous_const.mul hf)).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_sub (f := fun t => f t ^ 2) (g := fun t => 2 * a * f t)
          ((hf.pow 2).intervalIntegrable _ _) ((continuous_const.mul hf).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  rcases hT.eq_or_lt with rfl | hTpos
  · simp
  · have h := h1 ((∫ t in (0:ℝ)..T, f t) / T)
    rw [h2] at h
    have hmul : 0 ≤ T * ((∫ t in (0:ℝ)..T, f t ^ 2) -
        2 * ((∫ t in (0:ℝ)..T, f t) / T) * (∫ t in (0:ℝ)..T, f t) +
        ((∫ t in (0:ℝ)..T, f t) / T) ^ 2 * T) := mul_nonneg hTpos.le h
    have heq : T * ((∫ t in (0:ℝ)..T, f t ^ 2) -
        2 * ((∫ t in (0:ℝ)..T, f t) / T) * (∫ t in (0:ℝ)..T, f t) +
        ((∫ t in (0:ℝ)..T, f t) / T) ^ 2 * T) =
        T * (∫ t in (0:ℝ)..T, f t ^ 2) - (∫ t in (0:ℝ)..T, f t) ^ 2 := by
      field_simp [hTpos.ne']; ring
    linarith

/-- Pointwise bound `mfun(t)² ≤ 2 A² s² ‖h^L'(t)‖² + 2 ‖h^R'(t)‖²`. -/
lemma mfun_sq_le {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ} {A s : ℝ} (t : ℝ) :
    mfun hsL hsR A s t ^ 2 ≤
      2 * A ^ 2 * s ^ 2 * ‖svec (fun i => deriv (hsL i)) t‖ ^ 2 +
        2 * ‖svec (fun j => deriv (hsR j)) t‖ ^ 2 := by
  unfold mfun
  nlinarith [sq_nonneg (A * s * ‖svec (fun i => deriv (hsL i)) t‖ - ‖svec (fun j => deriv (hsR j)) t‖)]

/-- Bound on `‖Gs 0 0‖²` directly in terms of `∑ (lp (-ξ i))²`, `∑ (hsL i 0)²`, `∑ (hsR j 0)²`. -/
lemma Gs0_sq_le_lp {X : ι → κ → ℝ} {s A κ' B₃ B₄ : ℝ} {ψ lp r' : ℝ → ℝ}
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u)
    (ξ : ι → ℝ) (hsL : ι → ℝ → ℝ) (hsR : κ → ℝ → ℝ) (hs : 0 ≤ s) (hX : OpB X s) :
    ‖Gs X lp r' ξ hsL hsR 0 0‖ ^ 2 ≤
      2 * s ^ 2 * (2 * ∑ i, lp (-ξ i) ^ 2 + 2 * A ^ 2 * ∑ i, hsL i 0 ^ 2) +
        2 * (2 * r' 0 ^ 2 * (Fintype.card κ : ℝ) + 2 * ∑ j, hsR j 0 ^ 2) := by
  have hA := H.hA.le
  set D := Gs X lp r' ξ hsL hsR 0 0
  set v := dualV X lp (xiT ξ hsL 0) 0
  set R : EuclideanSpace ℝ κ := WithLp.toLp 2 fun j => r' 0 + hsR j 0
  have hv : ‖v‖ ^ 2 ≤ 2 * ∑ i, lp (-ξ i) ^ 2 + 2 * A ^ 2 * ∑ i, hsL i 0 ^ 2 := by
    rw [nsq]
    have hi : ∀ i : ι, v i ^ 2 ≤ 2 * lp (-ξ i) ^ 2 + 2 * A ^ 2 * hsL i 0 ^ 2 := fun i => by
      have ev : v i = lp (hsL i 0 - ξ i) := by
        simp only [v, dualV, xiT, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub]
        congr 1; ring
      have hlip := H.lp_lip hlp (hsL i 0 - ξ i) (-ξ i)
      have hsub : (hsL i 0 - ξ i) - (-ξ i) = hsL i 0 := by ring
      rw [hsub] at hlip
      have hsq : (lp (hsL i 0 - ξ i) - lp (-ξ i)) ^ 2 ≤ A ^ 2 * hsL i 0 ^ 2 := by
        rw [← sq_abs, ← sq_abs (hsL i 0), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
      rw [ev]
      nlinarith [sq_nonneg (lp (hsL i 0 - ξ i) - 2 * lp (-ξ i))]
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hR : ‖R‖ ^ 2 ≤ 2 * r' 0 ^ 2 * (Fintype.card κ : ℝ) + 2 * ∑ j, hsR j 0 ^ 2 := by
    rw [nsq]
    have hj : ∀ j : κ, R j ^ 2 ≤ 2 * r' 0 ^ 2 + 2 * hsR j 0 ^ 2 := fun j => by
      show (r' 0 + hsR j 0) ^ 2 ≤ _
      nlinarith [sq_nonneg (r' 0 - hsR j 0)]
    refine (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have e : ‖D‖ ^ 2 = BENP.bil X (fun i => v i) (fun j => D j) + ⟪R, D⟫ := by
    rw [nsq, inner_sum, BENP.bil, BENP.swap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hDj : D j = (∑ i, X i j * v i) + (r' 0 + hsR j 0) := by
      simp only [D, Gs, gradF, svec, v, PiLp.add_apply, PiLp.zero_apply]
      ring
    show D j ^ 2 = D j * ∑ i, X i j * v i + (r' 0 + hsR j 0) * D j
    rw [sq]; nth_rewrite 1 [hDj]; ring
  have h1 : BENP.bil X (fun i => v i) (fun j => D j) ≤ s * ‖v‖ * ‖D‖ := (le_abs_self _).trans (bil_le hs hX v D)
  have h2 : ⟪R, D⟫ ≤ ‖R‖ * ‖D‖ := real_inner_le_norm _ _
  have hD : ‖D‖ ≤ s * ‖v‖ + ‖R‖ := by
    rcases (norm_nonneg D).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right (by nlinarith : ‖D‖ * ‖D‖ ≤ (s * ‖v‖ + ‖R‖) * ‖D‖) h0
  have h3 := pow_le_pow_left₀ (norm_nonneg D) hD 2
  have h4 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * s ^ 2)
  nlinarith [sq_nonneg (s * ‖v‖ - ‖R‖)]

/-- Normalized constant for `‖G(0, 0)‖² / p` when `∑ ξ_i² ≤ m n`, `∑ h^L_i(0)² ≤ hL0 p`, `∑ h^R_j(0)² ≤ hR0 p`. -/
def B0src (α m hL0 hR0 A l0 s r0 : ℝ) : ℝ :=
  2 * s ^ 2 * (2 * V0c α m A l0 + 2 * A ^ 2 * hL0) + 2 * (2 * r0 ^ 2 + 2 * hR0)

lemma B0src_nonneg {α m hL0 hR0 A l0 s r0 : ℝ} (hα : 0 ≤ α) (hm : 0 ≤ m) (hL : 0 ≤ hL0) (hR : 0 ≤ hR0) :
    0 ≤ B0src α m hL0 hR0 A l0 s r0 := by
  unfold B0src V0c; positivity

/-- Normalized bound `‖G(0, 0)‖² ≤ B0src · p` on `OpB X s`. -/
lemma Gs0_sq_le {X : ι → κ → ℝ} {s A κ' B₃ B₄ α m hL0 hR0 : ℝ} {ψ lp r' : ℝ → ℝ}
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u)
    (ξ : ι → ℝ) (hsL : ι → ℝ → ℝ) (hsR : κ → ℝ → ℝ) (hs : 0 ≤ s) (hX : OpB X s)
    (hnp : (Fintype.card ι : ℝ) = α * Fintype.card κ)
    (hξ : ∑ i, ξ i ^ 2 ≤ m * Fintype.card ι)
    (h0L : ∑ i, hsL i 0 ^ 2 ≤ hL0 * Fintype.card κ)
    (h0R : ∑ j, hsR j 0 ^ 2 ≤ hR0 * Fintype.card κ) :
    ‖Gs X lp r' ξ hsL hsR 0 0‖ ^ 2 ≤ B0src α m hL0 hR0 A (lp 0) s (r' 0) * Fintype.card κ := by
  have hlp_sum : ∑ i, lp (-ξ i) ^ 2 ≤ V0c α m A (lp 0) * Fintype.card κ := by
    have hv := dual0_le (X := X) H hlp ξ hnp hξ
    rw [nsq] at hv
    have e : ∀ i, dualV X lp ξ 0 i = lp (-ξ i) := fun i => by simp [dualV]
    simp_rw [e] at hv
    exact hv
  have h0 := Gs0_sq_le_lp (r' := r') H hlp ξ hsL hsR hs hX
  have h1 := mul_le_mul_of_nonneg_left hlp_sum (by positivity : (0 : ℝ) ≤ 4 * s ^ 2)
  have h2 := mul_le_mul_of_nonneg_left h0L (by positivity : (0 : ℝ) ≤ 4 * s ^ 2 * A ^ 2)
  have h3 := mul_le_mul_of_nonneg_left h0R (by norm_num : (0 : ℝ) ≤ 4)
  unfold B0src
  linarith

/-- Normalized constant for `Uh1² / p` given an upper bound `G0` on `‖G(0, 0)‖² / p` and `H¹` seminorms `dL, dR`. -/
def U1src (G0 dL dR A s T : ℝ) : ℝ :=
  2 * G0 + 4 * T * (A ^ 2 * s ^ 2 * dL + dR)

/-- Normalized constant for `C1src / p`. -/
def C1norm (G0 dL dR A s L T : ℝ) : ℝ :=
  let U2 := U1src G0 dL dR A s T
  T ^ 2 * (4 * (A ^ 2 * s ^ 2 * dL + dR) + 2 * T * (A * s ^ 2 + L) ^ 2 * U2) +
    2 * (2 * A ^ 2 * dL + 2 * T * (A * s) ^ 2 * U2) + T * U2

lemma U1src_nonneg {G0 dL dR A s T : ℝ} (hG : 0 ≤ G0) (hdL : 0 ≤ dL) (hdR : 0 ≤ dR) (hT : 0 ≤ T) :
    0 ≤ U1src G0 dL dR A s T := by
  unfold U1src; positivity

lemma C1norm_nonneg {G0 dL dR A s L T : ℝ} (hG : 0 ≤ G0) (hdL : 0 ≤ dL) (hdR : 0 ≤ dR) (hT : 0 ≤ T) :
    0 ≤ C1norm G0 dL dR A s L T := by
  unfold C1norm
  have hU := U1src_nonneg (A := A) (s := s) hG hdL hdR hT
  positivity

/-- Normalized bound `C1src ≤ C1norm · p` for any `C¹` sources with `H¹` seminorm bounds `dL, dR` and `‖G(0, 0)‖² ≤ G0 · p`. -/
lemma C1src_le {X : ι → κ → ℝ} {A s L T G0 dL dR : ℝ} {lp r' : ℝ → ℝ}
    (ξ : ι → ℝ) {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ}
    (cL : ∀ i, ContDiff ℝ 1 (hsL i)) (cR : ∀ j, ContDiff ℝ 1 (hsR j)) (hT : 0 ≤ T)
    (hG0 : ‖Gs X lp r' ξ hsL hsR 0 0‖ ^ 2 ≤ G0 * Fintype.card κ)
    (hdL : ∫ t in (0:ℝ)..T, ‖svec (fun i => deriv (hsL i)) t‖ ^ 2 ≤ dL * Fintype.card κ)
    (hdR : ∫ t in (0:ℝ)..T, ‖svec (fun j => deriv (hsR j)) t‖ ^ 2 ≤ dR * Fintype.card κ) :
    C1src X lp r' ξ hsL hsR A s L T ≤ C1norm G0 dL dR A s L T * Fintype.card κ := by
  have hmc : Continuous (mfun hsL hsR A s) := mfun_continuous cL cR
  have cdL : Continuous fun t => ‖svec (fun i => deriv (hsL i)) t‖ :=
    (svec_continuous fun i => (cL i).continuous_deriv (by norm_num)).norm
  have cdR : Continuous fun t => ‖svec (fun j => deriv (hsR j)) t‖ :=
    (svec_continuous fun j => (cR j).continuous_deriv (by norm_num)).norm
  -- Bound `∫₀ᵀ mfun(t)² dt`
  have hcL2 : Continuous fun t => 2 * A ^ 2 * s ^ 2 * ‖svec (fun i => deriv (hsL i)) t‖ ^ 2 :=
    continuous_const.mul (cdL.pow 2)
  have hcR2 : Continuous fun t => 2 * ‖svec (fun j => deriv (hsR j)) t‖ ^ 2 :=
    continuous_const.mul (cdR.pow 2)
  have hm2 : ∫ t in (0:ℝ)..T, mfun hsL hsR A s t ^ 2 ≤
      2 * (A ^ 2 * s ^ 2 * dL + dR) * Fintype.card κ := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hT ((hmc.pow 2).intervalIntegrable 0 T)
      ((hcL2.add hcR2).intervalIntegrable 0 T)
      fun t _ => mfun_sq_le (hsL := hsL) (hsR := hsR) (A := A) (s := s) t
    simp only [Pi.add_apply, Pi.pow_apply] at h1
    rw [intervalIntegral.integral_add (hcL2.intervalIntegrable 0 T) (hcR2.intervalIntegrable 0 T),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hdL (by positivity : (0 : ℝ) ≤ 2 * A ^ 2 * s ^ 2)
    have h3 := mul_le_mul_of_nonneg_left hdR (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  -- Bound `Uh1² ≤ U1src · p`
  have hU2 : Uh1 X lp r' ξ hsL hsR A s T ^ 2 ≤ U1src G0 dL dR A s T * Fintype.card κ := by
    unfold Uh1 U1src
    have hcs := int_sq_le_T_mul_int_sq hT hmc
    have h2 : (∫ t in (0:ℝ)..T, mfun hsL hsR A s t) ^ 2 ≤
        2 * T * (A ^ 2 * s ^ 2 * dL + dR) * Fintype.card κ := by
      have := mul_le_mul_of_nonneg_left hm2 hT
      linarith
    nlinarith [sq_nonneg (‖Gs X lp r' ξ hsL hsR 0 0‖ - ∫ t in (0:ℝ)..T, mfun hsL hsR A s t)]
  -- Bound the two integrals in `C1src`
  set U := Uh1 X lp r' ξ hsL hsR A s T
  have hi1 : ∫ t in (0:ℝ)..T, (2 * mfun hsL hsR A s t ^ 2 + 2 * ((A * s ^ 2 + L) * U) ^ 2) ≤
      (4 * (A ^ 2 * s ^ 2 * dL + dR) + 2 * T * (A * s ^ 2 + L) ^ 2 * U1src G0 dL dR A s T) *
        Fintype.card κ := by
    rw [intervalIntegral.integral_add (f := fun t => 2 * mfun hsL hsR A s t ^ 2)
          (g := fun _ => 2 * ((A * s ^ 2 + L) * U) ^ 2)
          ((continuous_const.mul (hmc.pow 2)).intervalIntegrable 0 T)
          (continuous_const.intervalIntegrable 0 T),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have h1 := mul_le_mul_of_nonneg_left hm2 (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_left hU2 (by positivity : (0 : ℝ) ≤ 2 * T * (A * s ^ 2 + L) ^ 2)
    have h3 : T * (2 * ((A * s ^ 2 + L) * U) ^ 2) = 2 * T * (A * s ^ 2 + L) ^ 2 * U ^ 2 := by ring
    linarith
  have hi2 : ∫ t in (0:ℝ)..T, (2 * A ^ 2 * ‖svec (fun i => deriv (hsL i)) t‖ ^ 2 + 2 * (A * s * U) ^ 2) ≤
      (2 * A ^ 2 * dL + 2 * T * (A * s) ^ 2 * U1src G0 dL dR A s T) * Fintype.card κ := by
    rw [intervalIntegral.integral_add (f := fun t => 2 * A ^ 2 * ‖svec (fun i => deriv (hsL i)) t‖ ^ 2)
          (g := fun _ => 2 * (A * s * U) ^ 2)
          ((continuous_const.mul (cdL.pow 2)).intervalIntegrable 0 T)
          (continuous_const.intervalIntegrable 0 T),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have h1 := mul_le_mul_of_nonneg_left hdL (by positivity : (0 : ℝ) ≤ 2 * A ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hU2 (by positivity : (0 : ℝ) ≤ 2 * T * (A * s) ^ 2)
    have h3 : T * (2 * (A * s * U) ^ 2) = 2 * T * (A * s) ^ 2 * U ^ 2 := by ring
    linarith
  unfold C1src C1norm
  have ha := mul_le_mul_of_nonneg_left hi1 (sq_nonneg T)
  have hb := mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ 2)
  have hc := mul_le_mul_of_nonneg_left hU2 hT
  linarith

/-- For `K ≥ 1`, `((2K - 1)(2K + 1))⁻¹ ≤ (K²)⁻¹`. -/
lemma inv_legendre_den_le {Kg : ℕ} (hK : 1 ≤ Kg) :
    (((2 * Kg - 1) * (2 * Kg + 1) : ℝ))⁻¹ ≤ ((Kg : ℝ) ^ 2)⁻¹ := by
  have hk : (1 : ℝ) ≤ Kg := by exact_mod_cast hK
  have h1 : (0 : ℝ) < (Kg : ℝ) ^ 2 := by positivity
  have h2 : (Kg : ℝ) ^ 2 ≤ (2 * Kg - 1) * (2 * Kg + 1) := by nlinarith
  exact inv_anti₀ h1 h2

/-- **Normalized deterministic `lem:galerkin` with `C¹` sources**: dividing by `n = α p`, both the squared
`L²(0, T)` error and the terminal `w(T)` error are `≤ C / ((2K - 1)(2K + 1))` and their square roots are `≤ √C / K`,
with `C` independent of `n, p, K`. -/
theorem galerkin_rate_h1_norm {Kg : ℕ} {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L T α G0 dL dR : ℝ} {ψ lp r' : ℝ → ℝ}
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s)
    (hX : OpB X s) (hμ : 0 < μ) (hL : 0 < L) (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L)
    (hr1 : ContDiff ℝ 1 r') {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ} (cL : ∀ i, ContDiff ℝ 1 (hsL i))
    (cR : ∀ j, ContDiff ℝ 1 (hsR j)) (hT : 0 < T) (hK : 1 ≤ Kg) (hα : 0 < α)
    (hnp : (Fintype.card ι : ℝ) = α * Fintype.card κ) (hp : 0 < Fintype.card κ)
    (hG0_nn : 0 ≤ G0) (hdL_nn : 0 ≤ dL) (hdR_nn : 0 ≤ dR)
    (hG0 : ‖Gs X lp r' ξ hsL hsR 0 0‖ ^ 2 ≤ G0 * Fintype.card κ)
    (hdL : ∫ t in (0:ℝ)..T, ‖svec (fun i => deriv (hsL i)) t‖ ^ 2 ≤ dL * Fintype.card κ)
    (hdR : ∫ t in (0:ℝ)..T, ‖svec (fun j => deriv (hsR j)) t‖ ^ 2 ≤ dR * Fintype.card κ)
    {gR : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)}
    (hR : RPair T gR r') {yL : ι → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)} {yR : κ → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)}
    (hcL : ∀ i, (∑ j, X i j • yR j) + gL ψ T (ξ i) (yL i) + bLs T (hsL i) ((cL i).continuous) = 0)
    (hcR : ∀ j, (∑ i, X i j • yL i) + gR (yR j) + bRs hT (hsR j) ((cR j).continuous) = 0)
    {γ : ℝ → EuclideanSpace ℝ κ} (h0 : γ 0 = 0) (hγ : ∀ t, HasDerivAt γ (-Gs X lp r' ξ hsL hsR t (γ t)) t) :
    let Cp := α⁻¹ * ((2 * ((L + s) ^ 2 / μ ^ 2) + 2) * (T ^ 2 * C1norm G0 dL dR A s L T))
    let Ce := α⁻¹ * ((L + s) ^ 2 / (2 * μ) * (T ^ 2 * C1norm G0 dL dR A s L T))
    (Fintype.card ι : ℝ)⁻¹ * (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPath X lp r' ξ hsL hsR γ)).sq t) ≤
        Cp / ((2 * Kg - 1) * (2 * Kg + 1)) ∧
      (Fintype.card ι : ℝ)⁻¹ * (∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2) ≤
        Ce / ((2 * Kg - 1) * (2 * Kg + 1)) ∧
      Real.sqrt ((Fintype.card ι : ℝ)⁻¹ *
          (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPath X lp r' ξ hsL hsR γ)).sq t)) ≤
        Real.sqrt Cp / Kg ∧
      Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * (∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2)) ≤
        Real.sqrt Ce / Kg := by
  intro Cp Ce
  have hp_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 hp
  have hn_pos : (0 : ℝ) < Fintype.card ι := by rw [hnp]; positivity
  have hk_pos : (0 : ℝ) < Kg := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hden_pos : (0 : ℝ) < (2 * Kg - 1) * (2 * Kg + 1) := by
    have hk1 : (1 : ℝ) ≤ Kg := by exact_mod_cast hK
    nlinarith
  obtain ⟨_, g1, g2⟩ := galerkin_rate_h1 H hlp ξ hs hX hμ hL hψ hr hr1 cL cR hT hK hR hcL hcR h0 hγ
  have hC1 := C1src_le (A := A) (s := s) (L := L) ξ cL cR hT.le hG0 hdL hdR
  have hC1_nn : 0 ≤ C1norm G0 dL dR A s L T := C1norm_nonneg hG0_nn hdL_nn hdR_nn hT.le
  have hCp_nn : 0 ≤ Cp := by positivity
  have hCe_nn : 0 ≤ Ce := by positivity
  have hdiv : ∀ c : ℝ, 0 ≤ c →
      (Fintype.card ι : ℝ)⁻¹ * (c * (T ^ 2 * C1src X lp r' ξ hsL hsR A s L T / ((2 * Kg - 1) * (2 * Kg + 1)))) ≤
        (α⁻¹ * (c * (T ^ 2 * C1norm G0 dL dR A s L T))) / ((2 * Kg - 1) * (2 * Kg + 1)) := fun c hc => by
    have hstep : T ^ 2 * C1src X lp r' ξ hsL hsR A s L T / ((2 * Kg - 1) * (2 * Kg + 1)) ≤
        (T ^ 2 * (C1norm G0 dL dR A s L T * Fintype.card κ)) / ((2 * Kg - 1) * (2 * Kg + 1)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC1 (sq_nonneg T)) hden_pos.le
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep hc) (inv_nonneg.2 hn_pos.le)).trans
      (le_of_eq ?_)
    rw [hnp]; field_simp [hα.ne', hp_pos.ne']
  have hb1 : (Fintype.card ι : ℝ)⁻¹ * (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPath X lp r' ξ hsL hsR γ)).sq t) ≤
      Cp / ((2 * Kg - 1) * (2 * Kg + 1)) :=
    (mul_le_mul_of_nonneg_left g1 (inv_nonneg.2 hn_pos.le)).trans (hdiv _ (by positivity))
  have hb2 : (Fintype.card ι : ℝ)⁻¹ * (∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2) ≤
      Ce / ((2 * Kg - 1) * (2 * Kg + 1)) :=
    (mul_le_mul_of_nonneg_left g2 (inv_nonneg.2 hn_pos.le)).trans (hdiv _ (by positivity))
  have hsqrt : ∀ x c : ℝ, 0 ≤ c → x ≤ c / ((2 * Kg - 1) * (2 * Kg + 1)) →
      Real.sqrt x ≤ Real.sqrt c / Kg := fun x c hc hx => by
    have hle : x ≤ c / (Kg : ℝ) ^ 2 := by
      refine hx.trans ?_
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_legendre_den_le hK) hc
    calc Real.sqrt x ≤ Real.sqrt (c / (Kg : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt c / Real.sqrt ((Kg : ℝ) ^ 2) := Real.sqrt_div hc _
      _ = Real.sqrt c / Kg := by rw [Real.sqrt_sq hk_pos.le]
  exact ⟨hb1, hb2, hsqrt _ _ hCp_nn hb1, hsqrt _ _ hCe_nn hb2⟩

end DetNorm

/-! ### Exponential operator-norm bound on `Pc` -/

/-- **Exponential operator-norm tail on `Pc`**: for `N n = α · M n` and `M n → ∞`,
`∃ c > 0`, eventually `(Pc (Fin (N n)) (Fin (M n)) PL).real {ω | ¬ OpB (Xm ω) (√α + 2)} ≤ 3 exp(-c · M n)`. -/
theorem opB_exp {α : ℝ} (hα : 0 < α) (N M : ℕ → ℕ) (hNM : ∀ n, (N n : ℝ) = α * M n)
    (hM : Tendsto M atTop atTop) (PL : Measure ℝ) [IsProbabilityMeasure PL] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (Pc (Fin (N n)) (Fin (M n)) PL).real {ω | ¬ OpB (Xm ω) (Real.sqrt α + 2)} ≤
        3 * Real.exp (-c * M n) := by
  set f : ℕ → ℕ := fun p => ⌊α * p⌋₊
  have hf : ∀ n, f (M n) = N n := fun n => by simp only [f]; rw [← hNM]; exact Nat.floor_natCast _
  have hr : Tendsto (fun p : ℕ => (f p : ℝ) / p) atTop (𝓝 α) :=
    (tendsto_nat_floor_mul_div_atTop hα.le).comp tendsto_natCast_atTop_atTop
  obtain ⟨c, hc, hev⟩ := opnorm_le_sqrt_add_two_exp f hα hr
  refine ⟨c, hc, (hM.eventually hev).mono fun n hn => ?_⟩
  rw [hf n] at hn
  set p := M n
  set m := N n
  set bad : Set (Fin m × Fin p → ℝ) :=
    {G | ∃ v ∈ Sph p, (Real.sqrt α + 2) * √p < enrm (fun i => ∑ j, G (i, j) * v j)}
  have hbad : IsOpen bad := by
    have : bad = ⋃ v ∈ Sph p, {G | (Real.sqrt α + 2) * √p < enrm (fun i => ∑ j, G (i, j) * v j)} := by
      ext G; simp [bad]
    rw [this]
    refine isOpen_biUnion fun v _ => isOpen_lt continuous_const ?_
    unfold enrm
    fun_prop
  have hinj : Function.Injective fun ij : Fin m × Fin p => iG ij.1 ij.2 := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [iG, Fin.castSucc_inj, Fin.castAdd_inj, EmbeddingLike.apply_eq_iff_eq] at h
    exact h
  have hmp := mp_comp hinj
  have hsub : {ω : Ωc (Fin m) (Fin p) | ¬ OpB (Xm ω) (Real.sqrt α + 2)} ⊆ Set.univ ×ˢ bad := by
    intro ω hω
    refine ⟨Set.mem_univ _, ?_⟩
    by_contra hb
    refine hω (opB_of_unit _ (by positivity) fun v hv => ?_)
    have h1 : enrm (fun i => ∑ j, ω.2 (i, j) * v j) ≤ (Real.sqrt α + 2) * √p := by
      by_contra hc'
      exact hb ⟨v, hv, not_le.1 hc'⟩
    have e : (fun i => ∑ j, Xm ω i j * v j) = fun i => (√(p:ℝ))⁻¹ * ∑ j, ω.2 (i, j) * v j := by
      funext i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [Xm, Fintype.card_fin]; ring
    have e2 : enrm (fun i => (√(p:ℝ))⁻¹ * ∑ j, ω.2 (i, j) * v j) =
        (√(p:ℝ))⁻¹ * enrm (fun i => ∑ j, ω.2 (i, j) * v j) := by
      have hi : 0 ≤ (√(p:ℝ))⁻¹ := by positivity
      unfold enrm
      simp_rw [mul_pow]
      rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hi]
    rw [e, e2]
    rcases (Real.sqrt_nonneg (p:ℝ)).eq_or_lt with h0 | h0
    · rw [← h0, inv_zero, zero_mul]; positivity
    · rw [inv_mul_le_iff₀ h0]; linarith
  have hle : (Pc (Fin m) (Fin p) PL).real {ω | ¬ OpB (Xm ω) (Real.sqrt α + 2)} ≤
      (gaussPi (m * p + p + m + 1)).real {x | ∃ v ∈ Sph p, (Real.sqrt α + 2) * √p < enrm (Gv x v)} := by
    refine (measureReal_mono hsub).trans (le_of_eq ?_)
    rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul,
      ← hmp.measure_preimage hbad.measurableSet.nullMeasurableSet]
    rfl
  exact hle.trans hn

/-! ### Probabilistic restatements of `lem:galerkin` with `C¹` sources -/

/-- Normalized `H¹` bounds for a family of `C¹` sources `(hsL n, hsR n)` on `[0, T]`. -/
structure SrcH1Bounds {N M : ℕ → ℕ} (hsL : ∀ n, Fin (N n) → ℝ → ℝ) (hsR : ∀ n, Fin (M n) → ℝ → ℝ)
    (T hL0 hR0 dL dR : ℝ) : Prop where
  hhL0 : 0 ≤ hL0
  hhR0 : 0 ≤ hR0
  hdL0 : 0 ≤ dL
  hdR0 : 0 ≤ dR
  cL : ∀ n i, ContDiff ℝ 1 (hsL n i)
  cR : ∀ n j, ContDiff ℝ 1 (hsR n j)
  b0L : ∀ n, ∑ i, hsL n i 0 ^ 2 ≤ hL0 * M n
  b0R : ∀ n, ∑ j, hsR n j 0 ^ 2 ≤ hR0 * M n
  bdL : ∀ n, ∫ t in (0:ℝ)..T, ‖svec (fun i => deriv (hsL n i)) t‖ ^ 2 ≤ dL * M n
  bdR : ∀ n, ∫ t in (0:ℝ)..T, ‖svec (fun j => deriv (hsR n j)) t‖ ^ 2 ≤ dR * M n

/-- **Probabilistic `lem:galerkin` with `C¹` sources (exponential event, explicit `1 + |ℓ'(-y)|/√n` factor)**:
on the event `E_n = {ω | OpB (Xm ω) (√α + 2)}` — which holds with probability `≥ 1 - 3 exp(-c · M n)` eventually
(for any probability measure `PL` on the labels, with no moment assumption) — for every `n` with `M n > 0` and
every `K ≥ 1`, every solution `γ` of the flow with `C¹` sources from `0` and every Galerkin saddle `(yL, yR)`
with those sources satisfy
```
  √(n⁻¹ ∫₀ᵀ ‖z_K - z_∞‖²) ≤ C · (1 + √(n⁻¹ ∑ (ℓ'(-ξ_i))²)) / K,
  √(n⁻¹ ‖w_K(T) - w(T)‖²) ≤ C' · (1 + √(n⁻¹ ∑ (ℓ'(-ξ_i))²)) / K,
```
with dimension-free constants `C, C'` depending only on `(α, A, μ, L, T, r'(0), hL0, hR0, dL, dR)`. -/
theorem galerkin_src_exp {α A κ' B₃ B₄ μ L T hL0 hR0 dL dR : ℝ} {ψ lp r' : ℝ → ℝ}
    {N M : ℕ → ℕ} (PL : Measure ℝ) [IsProbabilityMeasure PL]
    (hα : 0 < α) (hNM : ∀ n, (N n : ℝ) = α * M n) (hM : Tendsto M atTop atTop)
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u)
    (hμ : 0 < μ) (hL : 0 < L) (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L)
    (hr1 : ContDiff ℝ 1 r') (hT : 0 < T)
    {hsL : ∀ n, Fin (N n) → ℝ → ℝ} {hsR : ∀ n, Fin (M n) → ℝ → ℝ}
    (hSrc : SrcH1Bounds hsL hsR T hL0 hR0 dL dR) :
    ∃ (c Cp Ce : ℝ), 0 < c ∧ 0 ≤ Cp ∧ 0 ≤ Ce ∧
      (∀ᶠ n : ℕ in atTop,
        (Pc (Fin (N n)) (Fin (M n)) PL).real {ω | ¬ OpB (Xm ω) (Real.sqrt α + 2)} ≤
          3 * Real.exp (-c * M n)) ∧
      ∀ (n : ℕ) (_ : 0 < M n) (ω : Ωc (Fin (N n)) (Fin (M n))),
        OpB (Xm ω) (Real.sqrt α + 2) →
        ∀ (Kg : ℕ) (_ : 1 ≤ Kg)
          (gR : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg))
          (_ : RPair T gR r')
          (yL : Fin (N n) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg))
          (yR : Fin (M n) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)),
          (∀ i, (∑ j, Xm ω i j • yR j) + gL ψ T (ω.1 i) (yL i) +
              bLs T (hsL n i) ((hSrc.cL n i).continuous) = 0) →
          (∀ j, (∑ i, Xm ω i j • yL i) + gR (yR j) +
              bRs hT (hsR n j) ((hSrc.cR n j).continuous) = 0) →
          ∀ (γ : ℝ → EuclideanSpace ℝ (Fin (M n))),
            γ 0 = 0 → (∀ t, HasDerivAt γ (-Gs (Xm ω) lp r' ω.1 (hsL n) (hsR n) t (γ t)) t) →
            Real.sqrt ((N n : ℝ)⁻¹ *
                ∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPath (Xm ω) lp r' ω.1 (hsL n) (hsR n) γ)).sq t) ≤
              Cp * (1 + Real.sqrt ((N n : ℝ)⁻¹ * ∑ i, lp (-ω.1 i) ^ 2)) / Kg ∧
            Real.sqrt ((N n : ℝ)⁻¹ * ∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2) ≤
              Ce * (1 + Real.sqrt ((N n : ℝ)⁻¹ * ∑ i, lp (-ω.1 i) ^ 2)) / Kg := by
  obtain ⟨c, hc, hexp⟩ := opB_exp hα N M hNM hM PL
  set s := Real.sqrt α + 2
  have hs : 0 ≤ s := by positivity
  -- Separate the constant part `G0c` and the `ℓ'(-ξ)` part `4 s² α · (n⁻¹ ∑ ℓ'(-ξ_i)²)` of `‖G(0,0)‖² / p`
  set G0c := 4 * s ^ 2 * A ^ 2 * hL0 + 4 * r' 0 ^ 2 + 4 * hR0
  have hG0c : 0 ≤ G0c := by have := hSrc.hhL0; have := hSrc.hhR0; positivity
  set G0base := G0c + 4 * s ^ 2 * α
  have hG0base : 0 ≤ G0base := by positivity
  set C1b := C1norm G0base dL dR A s L T
  have hC1b : 0 ≤ C1b := C1norm_nonneg hG0base hSrc.hdL0 hSrc.hdR0 hT.le
  set Cp := Real.sqrt (α⁻¹ * ((2 * ((L + s) ^ 2 / μ ^ 2) + 2) * (T ^ 2 * C1b)))
  set Ce := Real.sqrt (α⁻¹ * ((L + s) ^ 2 / (2 * μ) * (T ^ 2 * C1b)))
  refine ⟨c, Cp, Ce, hc, Real.sqrt_nonneg _, Real.sqrt_nonneg _, hexp, ?_⟩
  intro n hMn ω hOp Kg hK gR hR yL yR hcL hcR γ h0 hγ
  have hnp : (Fintype.card (Fin (N n)) : ℝ) = α * Fintype.card (Fin (M n)) := by
    simp only [Fintype.card_fin]; exact hNM n
  have hp_pos : 0 < Fintype.card (Fin (M n)) := by simp only [Fintype.card_fin]; exact hMn
  have hn_pos : (0 : ℝ) < N n := by rw [hNM n]; positivity
  set R := Real.sqrt ((N n : ℝ)⁻¹ * ∑ i, lp (-ω.1 i) ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (N n : ℝ)⁻¹ * ∑ i, lp (-ω.1 i) ^ 2 :=
    Real.sq_sqrt (mul_nonneg (inv_nonneg.2 hn_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h1R : 1 ≤ (1 + R) ^ 2 := by nlinarith
  have hR2 : R ^ 2 ≤ (1 + R) ^ 2 := by nlinarith
  -- Show `‖G(0,0)‖² ≤ (G0base * (1 + R)²) * M n`
  have hG0 : ‖Gs (Xm ω) lp r' ω.1 (hsL n) (hsR n) 0 0‖ ^ 2 ≤
      (G0base * (1 + R) ^ 2) * Fintype.card (Fin (M n)) := by
    have hbase := Gs0_sq_le_lp (r' := r') H hlp ω.1 (hsL n) (hsR n) hs hOp
    have hsum_lp : ∑ i, lp (-ω.1 i) ^ 2 = α * R ^ 2 * (M n : ℝ) := by
      have : (N n : ℝ) * R ^ 2 = ∑ i, lp (-ω.1 i) ^ 2 := by
        rw [hR_sq, mul_inv_cancel_left₀ hn_pos.ne']
      rw [← this, hNM n]; ring
    have h0L := hSrc.b0L n
    have h0R := hSrc.b0R n
    simp only [Fintype.card_fin] at hbase ⊢
    have h1 : ‖Gs (Xm ω) lp r' ω.1 (hsL n) (hsR n) 0 0‖ ^ 2 ≤
        (G0c + 4 * s ^ 2 * α * R ^ 2) * (M n : ℝ) := by
      have hbL := mul_le_mul_of_nonneg_left h0L (by positivity : (0 : ℝ) ≤ 4 * s ^ 2 * A ^ 2)
      have hbR := mul_le_mul_of_nonneg_left h0R (by norm_num : (0 : ℝ) ≤ 4)
      unfold G0c
      rw [hsum_lp] at hbase
      linarith
    have h2 : G0c + 4 * s ^ 2 * α * R ^ 2 ≤ G0base * (1 + R) ^ 2 := by
      unfold G0base
      nlinarith [mul_le_mul_of_nonneg_left h1R hG0c,
        mul_le_mul_of_nonneg_left hR2 (by positivity : (0 : ℝ) ≤ 4 * s ^ 2 * α)]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
  have hdL' : ∫ t in (0:ℝ)..T, ‖svec (fun i => deriv (hsL n i)) t‖ ^ 2 ≤
      (dL * (1 + R) ^ 2) * Fintype.card (Fin (M n)) := by
    simp only [Fintype.card_fin]
    exact (hSrc.bdL n).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hSrc.hdL0 h1R) (Nat.cast_nonneg _))
  have hdR' : ∫ t in (0:ℝ)..T, ‖svec (fun j => deriv (hsR n j)) t‖ ^ 2 ≤
      (dR * (1 + R) ^ 2) * Fintype.card (Fin (M n)) := by
    simp only [Fintype.card_fin]
    exact (hSrc.bdR n).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hSrc.hdR0 h1R) (Nat.cast_nonneg _))
  have hdL0 := hSrc.hdL0; have hdR0 := hSrc.hdR0
  have hnorm := galerkin_rate_h1_norm H hlp ω.1 hs hOp hμ hL hψ hr hr1 (hSrc.cL n) (hSrc.cR n) hT hK hα
    hnp hp_pos (by positivity) (by positivity) (by positivity) hG0 hdL' hdR' hR hcL hcR h0 hγ
  -- Homogeneity of `C1norm` in `(G0, dL, dR)`: `C1norm (t*G0) (t*dL) (t*dR) = t * C1norm G0 dL dR`
  have hC1_hom : C1norm (G0base * (1 + R) ^ 2) (dL * (1 + R) ^ 2) (dR * (1 + R) ^ 2) A s L T =
      C1b * (1 + R) ^ 2 := by
    unfold C1b C1norm U1src; ring
  have hsq_p : Real.sqrt (α⁻¹ * ((2 * ((L + s) ^ 2 / μ ^ 2) + 2) *
        (T ^ 2 * C1norm (G0base * (1 + R) ^ 2) (dL * (1 + R) ^ 2) (dR * (1 + R) ^ 2) A s L T))) =
      Cp * (1 + R) := by
    rw [hC1_hom]
    have e : α⁻¹ * ((2 * ((L + s) ^ 2 / μ ^ 2) + 2) * (T ^ 2 * (C1b * (1 + R) ^ 2))) =
        (α⁻¹ * ((2 * ((L + s) ^ 2 / μ ^ 2) + 2) * (T ^ 2 * C1b))) * (1 + R) ^ 2 := by ring
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  have hsq_e : Real.sqrt (α⁻¹ * ((L + s) ^ 2 / (2 * μ) *
        (T ^ 2 * C1norm (G0base * (1 + R) ^ 2) (dL * (1 + R) ^ 2) (dR * (1 + R) ^ 2) A s L T))) =
      Ce * (1 + R) := by
    rw [hC1_hom]
    have e : α⁻¹ * ((L + s) ^ 2 / (2 * μ) * (T ^ 2 * (C1b * (1 + R) ^ 2))) =
        (α⁻¹ * ((L + s) ^ 2 / (2 * μ) * (T ^ 2 * C1b))) * (1 + R) ^ 2 := by ring
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  have hp1 := hnorm.2.2.1
  have hp2 := hnorm.2.2.2
  simp only [Fintype.card_fin] at hp1 hp2
  rw [hsq_p] at hp1
  rw [hsq_e] at hp2
  exact ⟨hp1, hp2⟩

/-- **Probabilistic `lem:galerkin` with `C¹` sources on `GalFam.good`**: under `E‖ξ‖⁴ < ∞`, the good event
`GalFam.good α PL (N n) (M n)` has probability `→ 1`, and on it — uniformly for all `n` with `M n > 0` and all
`K ≥ 1` — every solution `γ` of the flow with `C¹` sources from `0` and every Galerkin saddle `(yL, yR)` with
those sources satisfy both `O(1/K²)` (squared) and `O(1/K)` (root) normalized bounds with completely dimension-free
constants independent of `n, K`. -/
theorem galerkin_src_prob {α A κ' B₃ B₄ μ L T hL0 hR0 dL dR : ℝ} {ψ lp r' : ℝ → ℝ}
    {N M : ℕ → ℕ} (PL : Measure ℝ) [IsProbabilityMeasure PL]
    (hα : 0 < α) (hNM : ∀ n, (N n : ℝ) = α * M n) (hM_pos : ∀ n, 0 < M n) (hM : Tendsto M atTop atTop)
    (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL)
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u)
    (hμ : 0 < μ) (hL : 0 < L) (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L)
    (hr1 : ContDiff ℝ 1 r') (hT : 0 < T)
    {hsL : ∀ n, Fin (N n) → ℝ → ℝ} {hsR : ∀ n, Fin (M n) → ℝ → ℝ}
    (hSrc : SrcH1Bounds hsL hsR T hL0 hR0 dL dR) :
    ∃ (Cp Ce : ℝ), 0 ≤ Cp ∧ 0 ≤ Ce ∧
      Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real (GalFam.good α PL (N n) (M n))ᶜ) atTop (𝓝 0) ∧
      ∀ (n : ℕ) (ω : Ωc (Fin (N n)) (Fin (M n))),
        ω ∈ GalFam.good α PL (N n) (M n) →
        ∀ (Kg : ℕ) (_ : 1 ≤ Kg)
          (gR : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg))
          (_ : RPair T gR r')
          (yL : Fin (N n) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg))
          (yR : Fin (M n) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)),
          (∀ i, (∑ j, Xm ω i j • yR j) + gL ψ T (ω.1 i) (yL i) +
              bLs T (hsL n i) ((hSrc.cL n i).continuous) = 0) →
          (∀ j, (∑ i, Xm ω i j • yL i) + gR (yR j) +
              bRs hT (hsR n j) ((hSrc.cR n j).continuous) = 0) →
          ∀ (γ : ℝ → EuclideanSpace ℝ (Fin (M n))),
            γ 0 = 0 → (∀ t, HasDerivAt γ (-Gs (Xm ω) lp r' ω.1 (hsL n) (hsR n) t (γ t)) t) →
            (N n : ℝ)⁻¹ * (∫ t in (0:ℝ)..T,
                ((cpath T yL yR).sub (gsPath (Xm ω) lp r' ω.1 (hsL n) (hsR n) γ)).sq t) ≤
              Cp / ((2 * Kg - 1) * (2 * Kg + 1)) ∧
            (N n : ℝ)⁻¹ * (∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2) ≤
              Ce / ((2 * Kg - 1) * (2 * Kg + 1)) ∧
            Real.sqrt ((N n : ℝ)⁻¹ * ∫ t in (0:ℝ)..T,
                ((cpath T yL yR).sub (gsPath (Xm ω) lp r' ω.1 (hsL n) (hsR n) γ)).sq t) ≤
              Real.sqrt Cp / Kg ∧
            Real.sqrt ((N n : ℝ)⁻¹ * ∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2) ≤
              Real.sqrt Ce / Kg := by
  set s := Real.sqrt α + 2
  have hs : 0 ≤ s := by positivity
  set m := (∫ ξ, ξ ^ 2 ∂PL) + 1
  have hm_nn : 0 ≤ m := add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  set G0 := B0src α m hL0 hR0 A (lp 0) s (r' 0)
  have hG0_nn : 0 ≤ G0 := B0src_nonneg hα.le hm_nn hSrc.hhL0 hSrc.hhR0
  set C1 := C1norm G0 dL dR A s L T
  have hC1_nn : 0 ≤ C1 := C1norm_nonneg hG0_nn hSrc.hdL0 hSrc.hdR0 hT.le
  set Cp := α⁻¹ * ((2 * ((L + s) ^ 2 / μ ^ 2) + 2) * (T ^ 2 * C1))
  set Ce := α⁻¹ * ((L + s) ^ 2 / (2 * μ) * (T ^ 2 * C1))
  have hN_pos : ∀ n, 0 < N n := fun n => by
    have : (0 : ℝ) < N n := by rw [hNM n]; exact mul_pos hα (Nat.cast_pos.2 (hM_pos n))
    exact_mod_cast this
  have hgood := good_tendsto_gen hα hNM hN_pos hM hm4
  refine ⟨Cp, Ce, by positivity, by positivity, hgood, ?_⟩
  intro n ω ⟨hOp, hξ⟩ Kg hK gR hR yL yR hcL hcR γ h0 hγ
  have hnp : (Fintype.card (Fin (N n)) : ℝ) = α * Fintype.card (Fin (M n)) := by
    simp only [Fintype.card_fin]; exact hNM n
  have hp_pos : 0 < Fintype.card (Fin (M n)) := by simp only [Fintype.card_fin]; exact hM_pos n
  have hG0 : ‖Gs (Xm ω) lp r' ω.1 (hsL n) (hsR n) 0 0‖ ^ 2 ≤ G0 * Fintype.card (Fin (M n)) := by
    refine Gs0_sq_le H hlp ω.1 (hsL n) (hsR n) hs hOp hnp ?_ ?_ ?_
    · simp only [Fintype.card_fin]; exact hξ
    · simp only [Fintype.card_fin]; exact hSrc.b0L n
    · simp only [Fintype.card_fin]; exact hSrc.b0R n
  have hdL : ∫ t in (0:ℝ)..T, ‖svec (fun i => deriv (hsL n i)) t‖ ^ 2 ≤ dL * Fintype.card (Fin (M n)) := by
    simp only [Fintype.card_fin]; exact hSrc.bdL n
  have hdR : ∫ t in (0:ℝ)..T, ‖svec (fun j => deriv (hsR n j)) t‖ ^ 2 ≤ dR * Fintype.card (Fin (M n)) := by
    simp only [Fintype.card_fin]; exact hSrc.bdR n
  have hnorm := galerkin_rate_h1_norm H hlp ω.1 hs hOp hμ hL hψ hr hr1 (hSrc.cL n) (hSrc.cR n) hT hK hα
    hnp hp_pos hG0_nn hSrc.hdL0 hSrc.hdR0 hG0 hdL hdR hR hcL hcR h0 hγ
  simpa only [Fintype.card_fin] using hnorm

end FrozenCGMT.BENRow
