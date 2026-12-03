/-
**`cor:obs-smooth`, variance over the row inputs and the Gaussian variables.**

* `evar_prod_le`: `Var Y(w, g) ≤ 2 E_w Var_g Y + 2 E_g Var_w Y` (in `[0,∞]`).
* `X_w_C1`, `dX_w`: the saddle point is `C¹` in the row inputs, with `H ∂_w x = −∂_w ∇f(x)`.
* `rowNormSq_dF`: `Σ_i‖∂_{ξ_i} ζ(x_w; w)‖² + Σ_j‖∂_{ς_j} ζ(x_w; w)‖² ≤ C V^{2q}/n`.
* `obs_smooth_var_ann`: `Var ζ(x_s; w) ≤ C/n` for every `s ∈ [0,1]`, and `obs_smooth_prob`:
  `P(|ζ(x_s) − E ζ(x_0)| ≥ (C + t)/√n) ≤ C'/t²`, the last display of the corollary. `E` includes the row inputs.
-/
import FrozenCGMT.Annealed.RowPoincare
import FrozenCGMT.Annealed.Smooth

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts fro)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Annealed

section EVar

variable {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]

/-- Jensen: `(∫f)² ≤ ∫f²`. -/
lemma sq_int_le (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    ‖∫ x, f x ∂P‖ₑ ^ 2 ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂P := by
  have h1 : ‖∫ x, f x ∂P‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∂P := eNorm_integral_le_lintegral_eNorm _
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hf.eNorm
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ, ENNReal.rpow_two] at h2
  refine (pow_le_pow_left' (h1.trans h2) 2).trans (le_of_eq ?_)
  rw [one_pow, ENNReal.one_rpow, mul_one, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

lemma sq_add_le' (a b : ℝ) : ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have e : ∀ x : ℝ, ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := fun x => by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [e, e, e, e2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a - b)])

/-- `Var F ≤ E|F(w') − F(w)|²`. -/
lemma evar_le_double (P : Measure Ω) [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Integrable F P) :
    evariance F P ≤ ∫⁻ w, (∫⁻ w', ‖F w' - F w‖ₑ ^ 2 ∂P) ∂P := by
  refine lintegral_mono fun w => ?_
  have e : F w - ∫ x, F x ∂P = -∫ w', (F w' - F w) ∂P := by
    rw [integral_sub hF (integrable_const _)]; simp
  rw [e, eNorm_neg]
  exact sq_int_le P (hF.sub (integrable_const _)).aestronglyMeasurable

/-- **Total variance**, as an inequality in `[0,∞]`. -/
theorem evar_prod_le (P : Measure Ω) (ν : Measure G) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {Y : Ω × G → ℝ} (hm : Measurable Y) (hY : Integrable Y (P.prod ν))
    (hs : ∀ w, Integrable (fun g => Y (w, g)) ν) :
    evariance Y (P.prod ν) ≤ 2 * ∫⁻ w, evariance (fun g => Y (w, g)) ν ∂P +
      2 * ∫⁻ g, evariance (fun w => Y (w, g)) P ∂ν := by
  set f : Ω → ℝ := fun w => ∫ g, Y (w, g) ∂ν with hf
  set h : G → ℝ := fun g => ∫ w, Y (w, g) ∂P with hh
  set m := ∫ p, Y p ∂(P.prod ν) with hmd
  have mf : Measurable f := (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have mh : Measurable h := (hm.stronglyMeasurable.integral_prod_left' (μ := P)).measurable
  have m1 : Measurable fun p : Ω × G => ‖Y p - f p.1‖ₑ ^ 2 :=
    (hm.sub (mf.comp measurable_fst)).eNorm.pow_const 2
  have m2 : Measurable fun p : Ω × G => ‖f p.1 - m‖ₑ ^ 2 :=
    ((mf.comp measurable_fst).sub_const _).eNorm.pow_const 2
  have m3 : Measurable fun p : Ω × G => ‖Y p - h p.2‖ₑ ^ 2 :=
    (hm.sub (mh.comp measurable_snd)).eNorm.pow_const 2
  have a1 : ∫⁻ p, ‖Y p - f p.1‖ₑ ^ 2 ∂(P.prod ν) = ∫⁻ w, evariance (fun g => Y (w, g)) ν ∂P := by
    rw [lintegral_prod _ m1.aemeasurable]; rfl
  have a2 : ∫⁻ p, ‖f p.1 - m‖ₑ ^ 2 ∂(P.prod ν) ≤ ∫⁻ g, evariance (fun w => Y (w, g)) P ∂ν := by
    rw [lintegral_prod _ m2.aemeasurable]
    calc ∫⁻ w, (∫⁻ g, ‖f w - m‖ₑ ^ 2 ∂ν) ∂P
        ≤ ∫⁻ w, (∫⁻ g, ‖Y (w, g) - h g‖ₑ ^ 2 ∂ν) ∂P := by
          refine lintegral_mono fun w => ?_
          simp only [lintegral_const, measure_univ, mul_one]
          have e : f w - m = ∫ g, (Y (w, g) - h g) ∂ν := by
            rw [integral_sub (hs w) hY.integral_prod_right, hmd, integral_prod_symm _ hY]
          rw [e]
          exact sq_int_le ν ((hs w).sub hY.integral_prod_right).aestronglyMeasurable
      _ = ∫⁻ g, (∫⁻ w, ‖Y (w, g) - h g‖ₑ ^ 2 ∂P) ∂ν :=
          lintegral_lintegral_swap (f := fun w g => ‖Y (w, g) - h g‖ₑ ^ 2) m3.aemeasurable
      _ = _ := rfl
  rw [← a1]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right a2 2))
  rw [← lintegral_const_mul _ m1, ← lintegral_const_mul _ m2, ← lintegral_add_left (m1.const_mul 2)]
  refine lintegral_mono fun p => ?_
  have e : Y p - m = (Y p - f p.1) + (f p.1 - m) := by ring
  show ‖Y p - m‖ₑ ^ 2 ≤ _
  rw [e]
  exact sq_add_le' _ _

end EVar

/-- Implicit differentiation of `Γ(w, x(w)) = 0`. -/
lemma implicit_deriv {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Γ : P × E → E} {x : P → E} {w : P} (hΓ : DifferentiableAt ℝ Γ (w, x w))
    {Dx : P →L[ℝ] E} (hx : HasFDerivAt x Dx w) (h0 : ∀ w, Γ (w, x w) = 0) {H : E →L[ℝ] E}
    (hH : HasFDerivAt (fun z => Γ (w, z)) H (x w)) {A : P →L[ℝ] E}
    (hA : HasFDerivAt (fun w' => Γ (w', x w)) A w) (η : P) : H (Dx η) = -A η := by
  set D := fderiv ℝ Γ (w, x w)
  have hD : HasFDerivAt Γ D (w, x w) := hΓ.hasFDerivAt
  have hcomp : HasFDerivAt (fun w' => Γ (w', x w')) (D ∘L (ContinuousLinearMap.id ℝ P).prod Dx) w :=
    HasFDerivAt.comp (g := Γ) w hD ((hasFDerivAt_id w).prodMk hx)
  simp only [h0] at hcomp
  have z : D (η, Dx η) = 0 := by
    have := congrArg (fun L : P →L[ℝ] E => L η) (hcomp.unique (hasFDerivAt_const (0 : E) w))
    simpa using this
  have e1 : H = D ∘L ContinuousLinearMap.inr ℝ P E :=
    hH.unique (HasFDerivAt.comp (g := Γ) (x w) hD (hasFDerivAt_prodMk_right w (x w)))
  have e2 : A = D ∘L ContinuousLinearMap.inl ℝ P E :=
    hA.unique (HasFDerivAt.comp (g := Γ) w hD (hasFDerivAt_prodMk_left w (x w)))
  rw [e1, e2, eq_neg_iff_add_eq_zero]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply]
  rw [← map_add]; simpa using z

/-- The chain rule for `Ψ(w, x(w))`. -/
lemma chain_deriv {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ψ : P × E → ℝ} {x : P → E} {w : P} (hΨ : DifferentiableAt ℝ Ψ (w, x w))
    {Dx : P →L[ℝ] E} (hx : HasFDerivAt x Dx w) {H : E →L[ℝ] ℝ}
    (hH : HasFDerivAt (fun z => Ψ (w, z)) H (x w)) (η : P) :
    fderiv ℝ (fun w' => Ψ (w', x w')) w η = fderiv ℝ (fun w' => Ψ (w', x w)) w η + H (Dx η) := by
  set D := fderiv ℝ Ψ (w, x w)
  have hD : HasFDerivAt Ψ D (w, x w) := hΨ.hasFDerivAt
  have h1 : HasFDerivAt (fun w' => Ψ (w', x w')) (D ∘L (ContinuousLinearMap.id ℝ P).prod Dx) w :=
    HasFDerivAt.comp (g := Ψ) w hD ((hasFDerivAt_id w).prodMk hx)
  have h2 : HasFDerivAt (fun w' => Ψ (w', x w)) (D ∘L ContinuousLinearMap.inl ℝ P E) w :=
    HasFDerivAt.comp (g := Ψ) w hD (hasFDerivAt_prodMk_left w (x w))
  have e1 : H = D ∘L ContinuousLinearMap.inr ℝ P E :=
    hH.unique (HasFDerivAt.comp (g := Ψ) (x w) hD (hasFDerivAt_prodMk_right w (x w)))
  rw [h1.fderiv, h2.fderiv, e1]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply]
  rw [← map_add]; simp

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [MeasurableSpace EL]
  [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [MeasurableSpace ER]
  [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER]
  {Q : Consts ι κ} {FL : RowSide EL K} {FR : RowSide ER K}

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "W" => (ι → EL) × (κ → ER)
local notation "θs" => Frozen.Core.thS

/-- The `∂_ξ` part of (A1): `∇_ℓ f` is `C¹` in `(ξ, ℓ)` with `‖∂_ξ ∇_ℓ f‖ ≤ C`. -/
structure RowC1 {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] (G : RowSide Ξ K) (C : ℝ) : Prop where
  hC1 : ContDiff ℝ 1 fun p : Ξ × EuclideanSpace ℝ K => G.g p.1 p.2
  hξ : ∀ ξ y, ‖fderiv ℝ (fun ξ => G.g ξ y) ξ‖ ≤ C

section Saddle

variable (F : IIDFam Q FL FR Λ N) {Cξ : ℝ} (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ)

include hL hR in
lemma contDiff_gfJ : ContDiff ℝ 1 fun p : W × Sp => (F.m p.1).gf p.2 := by
  have e : ∀ p : W × Sp, (F.m p.1).gf p.2 = ∑ r, embL r (rowG FL FR p.1 r (rowL r p.2)) := fun p => by
    rw [(F.R p.1).hgf p.2, F.gr_eq]
  simp_rw [e]
  refine ContDiff.sum fun r _ => ?_
  suffices h : ContDiff ℝ 1 fun p : W × Sp => rowG FL FR p.1 r (rowL r p.2) from
    contDiff_const.clm_apply h
  rcases r with i | j
  · have h : ContDiff ℝ 1 fun p : W × Sp => (p.1.1 i, rowL (ι := ι) (κ := κ) (K := K) (Sum.inl i) p.2) :=
      (by fun_prop : ContDiff ℝ 1 fun p : W × Sp => p.1.1 i).prodMk
        (contDiff_const.clm_apply contDiff_snd)
    exact hL.hC1.comp h
  · have h : ContDiff ℝ 1 fun p : W × Sp => (p.1.2 j, rowL (ι := ι) (κ := κ) (K := K) (Sum.inr j) p.2) :=
      (by fun_prop : ContDiff ℝ 1 fun p : W × Sp => p.1.2 j).prodMk
        (contDiff_const.clm_apply contDiff_snd)
    exact hR.hC1.comp h

include hL hR in
lemma contDiff_gradJ (θ : Frozen.Par N) : ContDiff ℝ 1 fun p : W × Sp => (F.m p.1).gradΩ θ p.2 := by
  simp only [F.lin.gradΩ_eq]
  have h := contDiff_gfJ F hL hR
  have h1 : ContDiff ℝ 1 fun p : W × Sp => ∑ c, (θ.1 * θ.2.2 c) • F.m₀.M c p.2 :=
    ContDiff.sum fun c _ => by
      have h2 : ContDiff ℝ 1 fun p : W × Sp => F.m₀.M c p.2 := contDiff_const.clm_apply contDiff_snd
      exact h2.const_smul _
  have h3 : ContDiff ℝ 1 fun p : W × Sp => θ.2.1 ^ 2 • F.m₀.S0 p.2 := by
    have h2 : ContDiff ℝ 1 fun p : W × Sp => F.m₀.S0 p.2 := contDiff_const.clm_apply contDiff_snd
    exact h2.const_smul _
  exact ((h1.add contDiff_const).add h).add h3

include hL hR in
/-- The saddle point is `C¹` in the row inputs. -/
theorem X_w_C1 (θ : Frozen.Par N) : ContDiff ℝ 1 fun w : W => (F.m w).X θ := by
  set G : W × Sp → Sp := fun p => F.m₀.J ((F.m p.1).gradΩ θ p.2) with hG
  have hGc : ContDiff ℝ 1 G := F.m₀.J.contDiff.comp (contDiff_gradJ F hL hR θ)
  refine (saddle_contDiff (μ := F.m₀.μ) (G := G) F.m₀.hμ hGc one_ne_zero (fun w z v => ?_)
    (x := fun w => (F.m w).X θ) (fun w => ?_)).1
  · have h1 := hasFDerivAt_slice (hGc.differentiable one_ne_zero) w z
    have h2 : HasFDerivAt (fun z => G (w, z)) (F.m₀.J ∘L (F.m w).Hop θ z) z :=
      F.m₀.J.hasFDerivAt.comp z ((F.m w).hasFDerivAt_gradΩ θ z)
    rw [h1.unique h2]
    have h3 := (F.m w).Hop_pos θ z v
    rw [F.lin.hμ w, F.lin.hJ w] at h3
    exact h3
  · simp only [hG, (F.m w).gradΩ_X θ, map_zero]

include hL hR in
/-- `H ∂_w x = −∂_w∇f(x)`. -/
lemma dX_w (θ : Frozen.Par N) (w η : W) :
    (F.m w).Hop θ ((F.m w).X θ) (fderiv ℝ (fun w : W => (F.m w).X θ) w η) =
      -fderiv ℝ (fun w' : W => (F.m w').gf ((F.m w).X θ)) w η := by
  have hgfd : DifferentiableAt ℝ (fun w' : W => (F.m w').gf ((F.m w).X θ)) w := by
    have h : ContDiff ℝ 1 fun w' : W => (F.m w').gf ((F.m w).X θ) :=
      (contDiff_gfJ F hL hR).comp (contDiff_id.prodMk contDiff_const)
    exact h.differentiable one_ne_zero w
  refine implicit_deriv (Γ := fun p : W × Sp => (F.m p.1).gradΩ θ p.2) (x := fun w : W => (F.m w).X θ)
    ((contDiff_gradJ F hL hR θ).differentiable one_ne_zero _)
    ((X_w_C1 F hL hR θ).differentiable one_ne_zero w).hasFDerivAt (fun w' => (F.m w').gradΩ_X θ)
    ((F.m w).hasFDerivAt_gradΩ θ _) ?_ η
  simp only [F.lin.gradΩ_eq]
  exact (hgfd.hasFDerivAt.const_add _).add_const _

include hL hR in
/-- `∂_w∇f` is row-block-diagonal. -/
lemma dgf_incL (w : W) (x : Sp) (i : ι) (e : EL) :
    fderiv ℝ (fun w' : W => (F.m w').gf x) w (incL κ ER i e) =
      embL (Sum.inl i) (fderiv ℝ (fun ξ => FL.g ξ (rowL (Sum.inl i) x)) (w.1 i) e) := by
  have hd : DifferentiableAt ℝ (fun w' : W => (F.m w').gf x) w := by
    have h : ContDiff ℝ 1 fun w' : W => (F.m w').gf x :=
      (contDiff_gfJ F hL hR).comp (contDiff_id.prodMk contDiff_const)
    exact h.differentiable one_ne_zero w
  refine eq_of_rows fun r => ?_
  have h1 : HasFDerivAt (fun w' : W => rowL r ((F.m w').gf x))
      (rowL r ∘L fderiv ℝ (fun w' : W => (F.m w').gf x) w) w := (rowL r).hasFDerivAt.comp w hd.hasFDerivAt
  have er : ∀ w' : W, rowL r ((F.m w').gf x) = rowG FL FR w' r (rowL r x) := fun w' => by
    rw [(F.R w').rowL_gf, F.gr_eq]
  simp only [er] at h1
  show (rowL r ∘L fderiv ℝ (fun w' : W => (F.m w').gf x) w) (incL κ ER i e) = _
  rcases r with i' | j
  · have hg : DifferentiableAt ℝ (fun ξ => FL.g ξ (rowL (Sum.inl i') x)) (w.1 i') := by
      have h : ContDiff ℝ 1 fun ξ => FL.g ξ (rowL (Sum.inl i') x) :=
        hL.hC1.comp (contDiff_id.prodMk contDiff_const)
      exact h.differentiable one_ne_zero _
    have h2 : HasFDerivAt (fun w' : W => FL.g (w'.1 i') (rowL (Sum.inl i') x))
        (fderiv ℝ (fun ξ => FL.g ξ (rowL (Sum.inl i') x)) (w.1 i') ∘L
          ((ContinuousLinearMap.proj i' : (ι → EL) →L[ℝ] EL) ∘L ContinuousLinearMap.fst ℝ (ι → EL) (κ → ER))) w :=
      HasFDerivAt.comp (g := fun ξ => FL.g ξ (rowL (Sum.inl i') x))
        (f := fun w' : W => w'.1 i') w hg.hasFDerivAt
        ((ContinuousLinearMap.proj i' : (ι → EL) →L[ℝ] EL) ∘L
          ContinuousLinearMap.fst ℝ (ι → EL) (κ → ER)).hasFDerivAt
    have h3 := h1.unique h2
    rw [h3]
    by_cases h : i' = i
    · subst h; rw [rowL_embL_self]; simp [incL]
    · rw [rowL_embL_ne (by simpa using h)]; simp [incL, h]
  · have h2 : HasFDerivAt (fun w' : W => FR.g (w'.2 j) (rowL (Sum.inr j) x))
        (fderiv ℝ (fun ξ => FR.g ξ (rowL (Sum.inr j) x)) (w.2 j) ∘L
          ((ContinuousLinearMap.proj j : (κ → ER) →L[ℝ] ER) ∘L ContinuousLinearMap.snd ℝ (ι → EL) (κ → ER))) w := by
      have hg : DifferentiableAt ℝ (fun ξ => FR.g ξ (rowL (Sum.inr j) x)) (w.2 j) := by
        have h : ContDiff ℝ 1 fun ξ => FR.g ξ (rowL (Sum.inr j) x) :=
          hR.hC1.comp (contDiff_id.prodMk contDiff_const)
        exact h.differentiable one_ne_zero _
      exact HasFDerivAt.comp (g := fun ξ => FR.g ξ (rowL (Sum.inr j) x))
        (f := fun w' : W => w'.2 j) w hg.hasFDerivAt
        ((ContinuousLinearMap.proj j : (κ → ER) →L[ℝ] ER) ∘L
          ContinuousLinearMap.snd ℝ (ι → EL) (κ → ER)).hasFDerivAt
    have h3 := h1.unique h2
    rw [h3, rowL_embL_ne (by simp)]; simp [incL]

include hL hR in
lemma dgf_incR (w : W) (x : Sp) (j : κ) (e : ER) :
    fderiv ℝ (fun w' : W => (F.m w').gf x) w (incR ι EL j e) =
      embL (Sum.inr j) (fderiv ℝ (fun ξ => FR.g ξ (rowL (Sum.inr j) x)) (w.2 j) e) := by
  have hd : DifferentiableAt ℝ (fun w' : W => (F.m w').gf x) w := by
    have h : ContDiff ℝ 1 fun w' : W => (F.m w').gf x :=
      (contDiff_gfJ F hL hR).comp (contDiff_id.prodMk contDiff_const)
    exact h.differentiable one_ne_zero w
  refine eq_of_rows fun r => ?_
  have h1 : HasFDerivAt (fun w' : W => rowL r ((F.m w').gf x))
      (rowL r ∘L fderiv ℝ (fun w' : W => (F.m w').gf x) w) w := (rowL r).hasFDerivAt.comp w hd.hasFDerivAt
  have er : ∀ w' : W, rowL r ((F.m w').gf x) = rowG FL FR w' r (rowL r x) := fun w' => by
    rw [(F.R w').rowL_gf, F.gr_eq]
  simp only [er] at h1
  show (rowL r ∘L fderiv ℝ (fun w' : W => (F.m w').gf x) w) (incR ι EL j e) = _
  rcases r with i | j'
  · have h2 : HasFDerivAt (fun w' : W => FL.g (w'.1 i) (rowL (Sum.inl i) x))
        (fderiv ℝ (fun ξ => FL.g ξ (rowL (Sum.inl i) x)) (w.1 i) ∘L
          ((ContinuousLinearMap.proj i : (ι → EL) →L[ℝ] EL) ∘L ContinuousLinearMap.fst ℝ (ι → EL) (κ → ER))) w := by
      have hg : DifferentiableAt ℝ (fun ξ => FL.g ξ (rowL (Sum.inl i) x)) (w.1 i) := by
        have h : ContDiff ℝ 1 fun ξ => FL.g ξ (rowL (Sum.inl i) x) :=
          hL.hC1.comp (contDiff_id.prodMk contDiff_const)
        exact h.differentiable one_ne_zero _
      exact HasFDerivAt.comp (g := fun ξ => FL.g ξ (rowL (Sum.inl i) x))
        (f := fun w' : W => w'.1 i) w hg.hasFDerivAt
        ((ContinuousLinearMap.proj i : (ι → EL) →L[ℝ] EL) ∘L
          ContinuousLinearMap.fst ℝ (ι → EL) (κ → ER)).hasFDerivAt
    have h3 := h1.unique h2
    rw [h3, rowL_embL_ne (by simp)]; simp [incR]
  · have hg : DifferentiableAt ℝ (fun ξ => FR.g ξ (rowL (Sum.inr j') x)) (w.2 j') := by
      have h : ContDiff ℝ 1 fun ξ => FR.g ξ (rowL (Sum.inr j') x) :=
        hR.hC1.comp (contDiff_id.prodMk contDiff_const)
      exact h.differentiable one_ne_zero _
    have h2 : HasFDerivAt (fun w' : W => FR.g (w'.2 j') (rowL (Sum.inr j') x))
        (fderiv ℝ (fun ξ => FR.g ξ (rowL (Sum.inr j') x)) (w.2 j') ∘L
          ((ContinuousLinearMap.proj j' : (κ → ER) →L[ℝ] ER) ∘L ContinuousLinearMap.snd ℝ (ι → EL) (κ → ER))) w :=
      HasFDerivAt.comp (g := fun ξ => FR.g ξ (rowL (Sum.inr j') x))
        (f := fun w' : W => w'.2 j') w hg.hasFDerivAt
        ((ContinuousLinearMap.proj j' : (κ → ER) →L[ℝ] ER) ∘L
          ContinuousLinearMap.snd ℝ (ι → EL) (κ → ER)).hasFDerivAt
    have h3 := h1.unique h2
    rw [h3]
    by_cases h : j' = j
    · subst h; rw [rowL_embL_self]; simp [incR]
    · rw [rowL_embL_ne (by simpa using h)]; simp [incR, h]

end Saddle

/-! ### The gradient in the row inputs -/

/-- `ζ(x; w)` is `C¹` jointly, with the gradient bound of `cor:obs-smooth` in the row inputs. -/
structure ObsW (o : (ι → EL) × (κ → ER) → Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K)))
    (Q : Consts ι κ) (aL : EL → ℝ) (aR : ER → ℝ) (cζ : ℝ) (q : ℕ) : Prop where
  hC1 : ContDiff ℝ 1 fun p : ((ι → EL) × (κ → ER)) × EuclideanSpace ℝ ((ι ⊕ κ) × K) => (o p.1).Φ p.2
  hw : ∀ w z, rowNormSq (fderiv ℝ (fun w' => (o w').Φ z) w) ≤ (cζ * Q.s⁻¹ * Vw Q aL aR w z ^ q) ^ 2

lemma sum_rowL_sq (u : Sp) : ∑ i, ‖rowL (Sum.inl i) u‖ ^ 2 + ∑ j, ‖rowL (Sum.inr j) u‖ ^ 2 = ‖u‖ ^ 2 := by
  have h := inner_rows u u
  simp only [real_inner_self_eq_norm_sq, Fintype.sum_sum_type] at h
  exact h.symm

section Grad

variable (F : IIDFam Q FL FR Λ N) {Cξ : ℝ} (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ)
  {o : (ι → EL) × (κ → ER) → Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))}
  (hC : ContDiff ℝ 1 fun p : ((ι → EL) × (κ → ER)) × EuclideanSpace ℝ ((ι ⊕ κ) × K) => (o p.1).Φ p.2)

include hL hR hC in
/-- `w ↦ ζ(x_w; w)` is `C¹`. -/
lemma contDiff_ζw (θ : Frozen.Par N) : ContDiff ℝ 1 fun w : W => (o w).Φ ((F.m w).X θ) :=
  hC.comp (contDiff_id.prodMk (X_w_C1 F hL hR θ))

include hL hR hC in
/-- `D_w ζ(x_w; w)η = ∂_wζ η − ⟨U, ∂_w∇f η⟩`, `U = H⁻¹∇ζ`. -/
lemma dζw (θ : Frozen.Par N) (w η : W) :
    fderiv ℝ (fun w : W => (o w).Φ ((F.m w).X θ)) w η =
      fderiv ℝ (fun w' : W => (o w').Φ ((F.m w).X θ)) w η -
        ⟪(F.m w).U (o w) θ, fderiv ℝ (fun w' : W => (F.m w').gf ((F.m w).X θ)) w η⟫ := by
  have h1 := chain_deriv (Ψ := fun p : W × Sp => (o p.1).Φ p.2) (x := fun w : W => (F.m w).X θ)
    (hC.differentiable one_ne_zero _)
    ((X_w_C1 F hL hR θ).differentiable one_ne_zero w).hasFDerivAt ((o w).hΦ _) η
  refine h1.trans ?_
  have hU : (F.m w).Hop θ ((F.m w).X θ) ((F.m w).U (o w) θ) = (o w).gΦ ((F.m w).X θ) :=
    (F.m w).Hop_HinvX θ _
  rw [innerSL_apply_apply, ← hU, (F.m w).Hop_sym, dX_w F hL hR, inner_neg_right, sub_eq_add_neg]

include hL hR hC in
/-- The squared gradient in the row inputs. -/
theorem rowNormSq_dF (θ : Frozen.Par N) (w : W) :
    rowNormSq (fderiv ℝ (fun w : W => (o w).Φ ((F.m w).X θ)) w) ≤
      2 * rowNormSq (fderiv ℝ (fun w' : W => (o w').Φ ((F.m w).X θ)) w) +
        2 * Cξ ^ 2 * ‖(F.m w).U (o w) θ‖ ^ 2 := by
  set D := fderiv ℝ (fun w : W => (o w).Φ ((F.m w).X θ)) w with hD
  set P := fderiv ℝ (fun w' : W => (o w').Φ ((F.m w).X θ)) w with hP
  set U := (F.m w).U (o w) θ with hU
  have hCL : ∀ ξ y e, ‖fderiv ℝ (fun ξ => FL.g ξ y) ξ e‖ ≤ Cξ * ‖e‖ := fun ξ y e =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hL.hξ ξ y) (norm_nonneg _))
  have hCR : ∀ ξ y e, ‖fderiv ℝ (fun ξ => FR.g ξ y) ξ e‖ ≤ Cξ * ‖e‖ := fun ξ y e =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hR.hξ ξ y) (norm_nonneg _))
  have hs2 : ∀ {x a b : ℝ}, 0 ≤ x → x ≤ a + b → x ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun {x a b} hx h => by
    have := pow_le_pow_left₀ hx h 2
    nlinarith [sq_nonneg (a - b)]
  have hl : ∀ i, ‖D ∘L incL κ ER i‖ ^ 2 ≤
      2 * ‖P ∘L incL κ ER i‖ ^ 2 + 2 * (Cξ * ‖rowL (Sum.inl i) U‖) ^ 2 := fun i => by
    have hC0 : 0 ≤ Cξ := (norm_nonneg _).trans (hL.hξ (w.1 i) 0)
    refine hs2 (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_)
    show ‖D (incL κ ER i e)‖ ≤ _
    rw [hD, dζw F hL hR hC, dgf_incL F hL hR, real_inner_comm, inner_embL, real_inner_comm]
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ((P ∘L incL κ ER i).le_opNorm e) ((norm_inner_le_norm _ _).trans ?_)
    calc _ ≤ ‖rowL (Sum.inl i) U‖ * (Cξ * ‖e‖) := mul_le_mul_of_nonneg_left (hCL _ _ _) (norm_nonneg _)
      _ = _ := by ring
  have hr : ∀ j, ‖D ∘L incR ι EL j‖ ^ 2 ≤
      2 * ‖P ∘L incR ι EL j‖ ^ 2 + 2 * (Cξ * ‖rowL (Sum.inr j) U‖) ^ 2 := fun j => by
    have hC0 : 0 ≤ Cξ := (norm_nonneg _).trans (hR.hξ (w.2 j) 0)
    refine hs2 (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_)
    show ‖D (incR ι EL j e)‖ ≤ _
    rw [hD, dζw F hL hR hC, dgf_incR F hL hR, real_inner_comm, inner_embL, real_inner_comm]
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ((P ∘L incR ι EL j).le_opNorm e) ((norm_inner_le_norm _ _).trans ?_)
    calc _ ≤ ‖rowL (Sum.inr j) U‖ * (Cξ * ‖e‖) := mul_le_mul_of_nonneg_left (hCR _ _ _) (norm_nonneg _)
      _ = _ := by ring
  refine (add_le_add (sum_le_sum fun i _ => hl i) (sum_le_sum fun j _ => hr j)).trans (le_of_eq ?_)
  rw [← sum_rowL_sq U, rowNormSq]
  simp only [sum_add_distrib, ← mul_sum, mul_pow]
  ring

end Grad

/-! ### The variance -/

variable (PL : Measure EL) (PR : Measure ER) [IsGaussian PL] [IsGaussian PR]

/-- The constant of the row-input part. -/
noncomputable def KVw (Q : Consts ι κ) (PL : Measure EL) (PR : Measure ER) (cζ Cξ : ℝ) : ℝ :=
  Real.pi ^ 2 / 4 * (rowVar PL + rowVar PR) * (2 * cζ ^ 2 + 2 * Cξ ^ 2 * (cζ * Q.μ⁻¹) ^ 2)

/-- The variance constant of `cor:obs-smooth`. -/
noncomputable def KSVA (F : IIDFam Q FL FR Λ N) (aL : EL → ℝ) (aR : ER → ℝ) (cζ Cξ : ℝ) (q : ℕ) : ℝ :=
  2 * (KVg F cζ * MV PL PR F aL aR (q + 1)) + 2 * (KVw Q PL PR cζ Cξ * MV PL PR F aL aR q)

lemma ofReal_int_V (F : IIDFam Q FL FR Λ N) {aL : EL → ℝ} {aR : ER → ℝ} (h : RowMom FL FR PL PR aL aR)
    (k : ℕ) {s c : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ c) :
    ∫⁻ p, ENNReal.ofReal (c * Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) ^ (2 * k)) ∂(PA ι κ PL PR N) ≤
      ENNReal.ofReal (c * MV PL PR F aL aR k) := by
  obtain ⟨i, e⟩ := V_ann PL PR F h k hs
  rw [← ofReal_integral_eq_lintegral_ofReal (i.const_mul c) (Filter.Eventually.of_forall fun p => by
    have := zero_le_one.trans (one_le_Vw (Q := Q) aL aR p.1 ((F.m p.1).X (θs s p.2)))
    positivity), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e hc)

lemma meas_V (F : IIDFam Q FL FR Λ N) {aL : EL → ℝ} {aR : ER → ℝ} (h : RowMom FL FR PL PR aL aR) (s : ℝ)
    (k : ℕ) (c : ℝ) : Measurable fun p : W × (Fin (N + 1) → ℝ) =>
      ENNReal.ofReal (c * Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) ^ (2 * k)) :=
  ((continuous_const.mul ((cont_VS F h.cL h.cR s).pow _)).measurable).ennreal_ofReal

lemma memLp_Φ_g (F : IIDFam Q FL FR Λ N) (o : W → Frozen.Obs Sp) (s : ℝ) (w : W) :
    MemLp (fun g : Fin (N + 1) → ℝ => (o w).Φ ((F.m w).X (θs s g))) 2 (gaussPi (N + 1)) := by
  have cΦ : Continuous (o w).Φ := continuous_iff_continuousAt.2 fun z => ((o w).hΦ z).continuousAt
  exact memLp_of_pg (cΦ.comp (continuous_X_s (m := F.m w) s))
    ((F.m w).pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) (o w).p0)

lemma KVg_nonneg (F : IIDFam Q FL FR Λ N) (cζ : ℝ) : 0 ≤ KVg F cζ := by
  have := Q.hα; have := G0_nonneg F.C₀
  unfold KVg; positivity

/-- The Gaussian part: `E_w Var_g ζ(x_s; w) ≤ C/n`. -/
theorem evar_g_ann (F : IIDFam Q FL FR Λ N) {aL : EL → ℝ} {aR : ER → ℝ} (h : RowMom FL FR PL PR aL aR)
    {o : W → Frozen.Obs Sp} {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ} (hN : ObsNormA o Q aL aR cζ q)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫⁻ w, evariance (fun g => (o w).Φ ((F.m w).X (θs s g))) (gaussPi (N + 1)) ∂(PW ι κ PL PR) ≤
      ENNReal.ofReal (KVg F cζ / nR * MV PL PR F aL aR (q + 1)) := by
  have hn := nR_pos Q
  have hc1 : 0 ≤ KVg F cζ / nR := div_nonneg (KVg_nonneg F cζ) hn.le
  refine le_trans ?_ (ofReal_int_V PL PR F h (q + 1) hs hc1)
  rw [lintegral_prod _ (meas_V PL PR F h s (q + 1) _).aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [(V_ann PL PR F h (q + 1) hs).1.prod_right_ae] with w hw
  rw [← ofReal_variance (memLp_Φ_g F o s w), ← ofReal_integral_eq_lintegral_ofReal (hw.const_mul _)
    (Filter.Eventually.of_forall fun g => mul_nonneg hc1 (pow_nonneg
      (zero_le_one.trans (one_le_Vw aL aR _ _)) _)), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [variance_eq_sub (memLp_Φ_g F o s w)]
  exact var_g F hcζ hN w hs hw

/-- The pointwise constant of the row-input gradient. -/
noncomputable def cW (Q : Consts ι κ) (cζ Cξ : ℝ) : ℝ :=
  (2 * cζ ^ 2 + 2 * Cξ ^ 2 * (cζ * Q.μ⁻¹) ^ 2) / (Fintype.card ι : ℝ)

lemma cW_nonneg (Q : Consts ι κ) (cζ Cξ : ℝ) : 0 ≤ cW Q cζ Cξ := by
  have := nR_pos Q
  unfold cW; positivity

lemma rowNormSq_V (F : IIDFam Q FL FR Λ N) {Cξ : ℝ} (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ)
    {aL : EL → ℝ} {aR : ER → ℝ} {o : W → Frozen.Obs Sp} {cζ : ℝ} {q : ℕ} (hN : ObsNormA o Q aL aR cζ q)
    (hW : ObsW o Q aL aR cζ q) (θ : Frozen.Par N) (w : W) :
    rowNormSq (fderiv ℝ (fun w : W => (o w).Φ ((F.m w).X θ)) w) ≤
      cW Q cζ Cξ * Vw Q aL aR w ((F.m w).X θ) ^ (2 * q) := by
  refine (rowNormSq_dF F hL hR hW.hC1 θ w).trans ?_
  have h1 := hW.hw w ((F.m w).X θ)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_U_V F hN w θ) 2
  generalize Vw Q aL aR w ((F.m w).X θ) = V at h1 h2 ⊢
  have e : cW Q cζ Cξ * V ^ (2 * q) = 2 * (cζ * Q.s⁻¹ * V ^ q) ^ 2 +
      2 * Cξ ^ 2 * (cζ * Q.s⁻¹ * V ^ q * Q.μ⁻¹) ^ 2 := by
    have hs0 := Q.s_pos
    rw [cW, ← Q.s_sq, show 2 * q = q * 2 by ring, pow_mul]; field_simp
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two)
    (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- The row-input part: `E_g Var_w ζ(x_s; w) ≤ C/n`. -/
theorem evar_w_ann (F : IIDFam Q FL FR Λ N) {Cξ : ℝ} (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ)
    {aL : EL → ℝ} {aR : ER → ℝ} (h : RowMom FL FR PL PR aL aR)
    {o : W → Frozen.Obs Sp} {cζ : ℝ} {q : ℕ} (hN : ObsNormA o Q aL aR cζ q)
    (hW : ObsW o Q aL aR cζ q) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hYi : Integrable (fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ ((F.m p.1).X (θs s p.2)))
      (PA ι κ PL PR N)) :
    ∫⁻ g, evariance (fun w : W => (o w).Φ ((F.m w).X (θs s g))) (PW ι κ PL PR) ∂(gaussPi (N + 1)) ≤
      ENNReal.ofReal (Real.pi ^ 2 / 4 * (rowVar PL + rowVar PR)) *
        ENNReal.ofReal (cW Q cζ Cξ * MV PL PR F aL aR q) := by
  refine le_trans ?_ (mul_le_mul_right (ofReal_int_V PL PR F h q hs (cW_nonneg Q cζ Cξ)) _)
  rw [lintegral_prod_symm _ (meas_V PL PR F h s q _).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hYi.prod_left_ae] with g hg
  exact (evar_le_double _ hg).trans
    (row_poincare PL PR (contDiff_ζw F hL hR hW.hC1 (θs s g)) (rowNormSq_V F hL hR hN hW (θs s g)))

/-- From `[0,∞]` to real variances. -/
lemma var_of_evar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y) {A B : ℝ≥0∞} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : A ≤ ENNReal.ofReal a) (hB : B ≤ ENNReal.ofReal b) (h : evariance Y P ≤ 2 * A + 2 * B)
    (hc : 2 * a + 2 * b = c) : MemLp Y 2 P ∧ variance Y P ≤ c := by
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have hfin : evariance Y P ≤ ENNReal.ofReal c := by
    refine h.trans ((add_le_add (mul_le_mul_right hA 2) (mul_le_mul_right hB 2)).trans (le_of_eq ?_))
    rw [e2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (by positivity) (by positivity), hc]
  have hLp : MemLp Y 2 P :=
    (evariance_lt_top_iff_memLp hY.aestronglyMeasurable).1 (hfin.trans_lt ENNReal.ofReal_lt_top)
  rw [← ofReal_variance hLp] at hfin
  exact ⟨hLp, (ENNReal.ofReal_le_ofReal_iff (by rw [← hc]; positivity)).1 hfin⟩

lemma MV_nonneg (F : IIDFam Q FL FR Λ N) {aL : EL → ℝ} {aR : ER → ℝ} (h : RowMom FL FR PL PR aL aR) (k : ℕ) :
    0 ≤ MV PL PR F aL aR k :=
  (integral_nonneg fun p => pow_nonneg (zero_le_one.trans (one_le_Vw aL aR _ _)) _).trans
    (V_ann PL PR F h k (s := 0) ⟨le_rfl, zero_le_one⟩).2

/-- **`cor:obs-smooth`, variance**, in the paper's form: over the row inputs, `X` and `ψ`, `Var ζ(x_s) ≤ C/n` for every
`s ∈ [0,1]` (with finite second moment). -/
theorem obs_smooth_var_ann (F : IIDFam Q FL FR Λ N) {Cξ : ℝ} (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ)
    {aL : EL → ℝ} {aR : ER → ℝ} (h : RowMom FL FR PL PR aL aR)
    {o : W → Frozen.Obs Sp} (ho : MeasObs o) {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ} (hN : ObsNormA o Q aL aR cζ q)
    (hW : ObsW o Q aL aR cζ q) (h0 : Integrable (fun w => (o w).Φ 0) (PW ι κ PL PR))
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    MemLp (fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ ((F.m p.1).X (θs s p.2))) 2 (PA ι κ PL PR N) ∧
      variance (fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ ((F.m p.1).X (θs s p.2))) (PA ι κ PL PR N) ≤
        KSVA PL PR F aL aR cζ Cξ q / nR := by
  have hn := nR_pos Q
  have sec : Measurable fun p : W × (Fin (N + 1) → ℝ) => (s, p) := measurable_prodMk_left
  have hYm : Measurable fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ ((F.m p.1).X (θs s p.2)) :=
    (meas_ΦJ ho F).comp sec
  have hYi := int_Φ_ann PL PR F h ho hcζ hN h0 hs
  have hv : 0 ≤ rowVar PL + rowVar PR := add_nonneg (rowVar_nonneg _) (rowVar_nonneg _)
  have hc3 : 0 ≤ Real.pi ^ 2 / 4 * (rowVar PL + rowVar PR) := mul_nonneg (by positivity) hv
  have A := evar_g_ann PL PR F h hcζ hN hs
  have B := evar_w_ann PL PR F hL hR h hN hW hs hYi
  rw [← ENNReal.ofReal_mul hc3] at B
  refine var_of_evar hYm (mul_nonneg (div_nonneg (KVg_nonneg F cζ) hn.le) (MV_nonneg PL PR F h _))
    (mul_nonneg hc3 (mul_nonneg (cW_nonneg Q cζ Cξ) (MV_nonneg PL PR F h _))) A B
    (evar_prod_le (PW ι κ PL PR) (gaussPi (N + 1)) hYm hYi
      fun w => (memLp_Φ_g F o s w).integrable (by norm_num)) ?_
  rw [KSVA, KVw, cW]; ring

/-- **`cor:obs-smooth`, last display**: `ζ(x_s) = E ζ(x_0) + O_P(n^{-1/2})`, with `E` over the row inputs, `X` and `ψ`.
Take `s = 1` for the original problem. -/
theorem obs_smooth_prob [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR) {Cξ : ℝ} (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ)
    {aL : EL → ℝ} {aR : ER → ℝ} (h : RowMom FL FR PL PR aL aR)
    {o : W → Frozen.Obs Sp} (ho : MeasObs o) {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ} (hN : ObsNormA o Q aL aR cζ q)
    (hW : ObsW o Q aL aR cζ q) (h0 : Integrable (fun w => (o w).Φ 0) (PW ι κ PL PR))
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) {t : ℝ} (ht : 0 < t) :
    (PA ι κ PL PR N) {p | (KSA PL PR F aL aR cζ q + t) / Q.s ≤ |(o p.1).Φ ((F.m p.1).X (θs s p.2)) -
        ∫ p, (o p.1).Φ ((F.m p.1).X (θs 0 p.2)) ∂(PA ι κ PL PR N)|} ≤
      ENNReal.ofReal (KSVA PL PR F aL aR cζ Cξ q / t ^ 2) := by
  have hs0 := Q.s_pos
  have hmean := obs_smooth_ann PL PR F fp h ho hcζ hN h0 hs
  obtain ⟨hLp, hvar⟩ := obs_smooth_var_ann PL PR F hL hR h ho hcζ hN hW h0 hs
  set Y : W × (Fin (N + 1) → ℝ) → ℝ := fun p => (o p.1).Φ ((F.m p.1).X (θs s p.2))
  set m0 := ∫ p, (o p.1).Φ ((F.m p.1).X (θs 0 p.2)) ∂(PA ι κ PL PR N)
  refine (measure_mono fun p hp => ?_).trans
    ((meas_ge_le_variance_div_sq hLp (div_pos ht hs0)).trans (ENNReal.ofReal_le_ofReal ?_))
  · show t / Q.s ≤ |Y p - ∫ p, Y p ∂(PA ι κ PL PR N)|
    have hp' : (KSA PL PR F aL aR cζ q + t) / Q.s ≤ |Y p - m0| := hp
    have h3 := abs_sub_le (Y p) (∫ p, Y p ∂(PA ι κ PL PR N)) m0
    rw [add_div] at hp'
    linarith
  · rw [div_pow, Q.s_sq]
    have hn := nR_pos Q
    refine (div_le_div_of_nonneg_right hvar (by positivity)).trans (le_of_eq ?_)
    field_simp

end FrozenCGMT.Annealed
