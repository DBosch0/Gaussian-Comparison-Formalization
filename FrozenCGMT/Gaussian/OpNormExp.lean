/-
**Exponential operator-norm tail (`lem:galerkin`) and strong law for i.i.d. squared labels**:

* `gauss_tail_exp`: for `Z ~ N(0, 1)` and `t ≥ 0`, `P(Z < -t) ≤ exp(-t² / 2)`.
* `chisq_tail_exp`: for `m` i.i.d. `N(0, 1)` variables and `δ > 0`,
  `P(∑ Z_j² > (1 + δ) m) ≤ exp(-m (δ - log (1 + δ)) / 2)`.
* `opnorm_tail_exp`: for `X = G / √p` with `n(p)/p → α > 0` and any `ε > 0`, there exists `c > 0`
  such that eventually `P(‖X‖ > √α + 1 + ε) ≤ 3 exp(-c p)`.
* `opnorm_le_sqrt_add_two_exp`: in particular, `∃ c > 0`, eventually `P(‖X‖ > √α + 2) ≤ 3 exp(-c p)`.
* `label_sq_ae_tendsto`: for i.i.d. labels `ξ_i` with `E[ξ_0²] < ∞`,
  `n⁻¹ ∑_{i < n} ξ_i² → E[ξ_0²]` almost surely (`ProbabilityTheory.strong_law_ae_real`).
-/
import FrozenCGMT.Gaussian.OpNorm
import Mathlib.Probability.StrongLaw

open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

/-! ### 1D Gaussian MGF and `χ²` MGF -/

lemma integral_exp_mul_gaussian (t : ℝ) :
    ∫ x : ℝ, rexp (t * x) ∂gaussianReal 0 1 = rexp (t ^ 2 / 2) := by
  have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) t
  simpa [ProbabilityTheory.mgf] using h

lemma integrable_exp_mul_sq_gaussian {lam : ℝ} (hlam : lam < 1 / 2) :
    Integrable (fun x : ℝ => rexp (lam * x ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun x => gaussianPDF_lt_top)]
  have hb : 0 < (1 - 2 * lam) / 2 := by linarith
  have heq : (fun x : ℝ => (gaussianPDF 0 1 x).toReal * rexp (lam * x ^ 2)) =
      fun x => (√(2 * π))⁻¹ * rexp (-((1 - 2 * lam) / 2) * x ^ 2) := by
    ext x
    rw [toReal_gaussianPDF, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, ← Real.exp_add, mul_assoc]
    congr 2
    ring
  have hint : Integrable (fun x : ℝ => (√(2 * π))⁻¹ * rexp (-((1 - 2 * lam) / 2) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  refine hint.congr (ae_of_all _ fun x => ?_)
  have := congrFun heq x
  simpa [mul_comm, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
    ENNReal.toReal_nonneg] using this.symm

lemma integral_exp_mul_sq_gaussian {lam : ℝ} (hlam : lam < 1 / 2) :
    ∫ x : ℝ, rexp (lam * x ^ 2) ∂gaussianReal 0 1 = (√(1 - 2 * lam))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (v := 1) one_ne_zero]
  have hb : 0 < (1 - 2 * lam) / 2 := by linarith
  have heq : (fun x : ℝ => gaussianPDFReal 0 1 x • rexp (lam * x ^ 2)) =
      fun x => (√(2 * π))⁻¹ * rexp (-((1 - 2 * lam) / 2) * x ^ 2) := by
    ext x
    rw [smul_eq_mul, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq, integral_const_mul, integral_gaussian ((1 - 2 * lam) / 2)]
  have h1 : π / ((1 - 2 * lam) / 2) = 2 * π / (1 - 2 * lam) := by field_simp [hb.ne']
  rw [h1, Real.sqrt_div (by positivity), ← mul_div_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne', one_div]

/-! ### Exponential tail bounds for 1D Gaussian and `χ²_m` -/

/-- For a standard normal coordinate of `gaussPi d`, `P(x k < -t) ≤ exp(-t² / 2)` for `t ≥ 0`. -/
lemma coord_tail_exp {d : ℕ} (k : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    (gaussPi d).real {x : Fin d → ℝ | x k < -t} ≤ rexp (-(t ^ 2) / 2) := by
  have hmp : MeasurePreserving (fun x : Fin d → ℝ => x k) (gaussPi d) (gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) k
  have hmeas : MeasurableSet {u : ℝ | u < -t} := measurableSet_lt measurable_id measurable_const
  have hpre : {x : Fin d → ℝ | x k < -t} = (fun x : Fin d → ℝ => x k) ⁻¹' {u : ℝ | u < -t} := rfl
  rw [Measure.real, hpre, hmp.measure_preimage hmeas.nullMeasurableSet]
  change (gaussianReal 0 1).real {u : ℝ | u < -t} ≤ rexp (-(t ^ 2) / 2)
  have hsub : {u : ℝ | u < -t} ⊆ {u : ℝ | rexp (t ^ 2) ≤ rexp (-t * u)} := fun u (hu : u < -t) => by
    apply Real.exp_le_exp.2
    nlinarith
  have hint : Integrable (fun u : ℝ => rexp (-t * u)) (gaussianReal 0 1) := by
    have := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-t)
    exact this
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1)
    (ae_of_all _ fun u => (Real.exp_pos _).le) hint (rexp (t ^ 2))
  have hle1 : (gaussianReal 0 1).real {u : ℝ | u < -t} ≤
      (gaussianReal 0 1).real {u : ℝ | rexp (t ^ 2) ≤ rexp (-t * u)} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hmgf : ∫ u : ℝ, rexp (-t * u) ∂gaussianReal 0 1 = rexp (t ^ 2 / 2) := by
    simpa [neg_sq] using integral_exp_mul_gaussian (-t)
  rw [hmgf] at hmarkov
  have hpos : 0 < rexp (t ^ 2) := Real.exp_pos _
  have hle2 : (gaussianReal 0 1).real {u : ℝ | rexp (t ^ 2) ≤ rexp (-t * u)} ≤
      rexp (t ^ 2 / 2) / rexp (t ^ 2) := by
    rw [le_div_iff₀ hpos, mul_comm]
    exact hmarkov
  have hexp : rexp (t ^ 2 / 2) / rexp (t ^ 2) = rexp (-(t ^ 2) / 2) := by
    rw [← Real.exp_sub]; congr 1; ring
  exact hle1.trans (hle2.trans_eq hexp)

/-- Product integral of `exp(lam * ∑_{j : Fin m} x_j²)` under `gaussPi m`. -/
lemma integral_exp_sum_sq_gaussPi (m : ℕ) {lam : ℝ} (hlam : lam < 1 / 2) :
    ∫ x : Fin m → ℝ, rexp (lam * ∑ j : Fin m, x j ^ 2) ∂gaussPi m =
      ((√(1 - 2 * lam))⁻¹) ^ m := by
  have heq : (fun x : Fin m → ℝ => rexp (lam * ∑ j : Fin m, x j ^ 2)) =
      fun x => ∏ j : Fin m, rexp (lam * x j ^ 2) := by
    ext x; rw [Finset.mul_sum, Real.exp_sum]
  rw [heq]
  have hprod := MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin m => gaussianReal 0 1)
    (f := fun _ u => rexp (lam * u ^ 2))
  simp only [gaussPi, hprod, integral_exp_mul_sq_gaussian hlam, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

lemma integrable_exp_sum_sq_gaussPi (m : ℕ) {lam : ℝ} (hlam : lam < 1 / 2) :
    Integrable (fun x : Fin m → ℝ => rexp (lam * ∑ j : Fin m, x j ^ 2)) (gaussPi m) := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero]
    exact integrable_const 1
  | succ m ih =>
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
        (gaussPi (m + 1)) ((gaussianReal 0 1).prod (gaussPi m)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) 0
    have hprod : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        rexp (lam * p.1 ^ 2) * rexp (lam * ∑ j : Fin m, p.2 j ^ 2))
        ((gaussianReal 0 1).prod (gaussPi m)) :=
      (integrable_exp_mul_sq_gaussian hlam).mul_prod ih
    have hcomp : Integrable ((fun p : ℝ × (Fin m → ℝ) =>
        rexp (lam * p.1 ^ 2) * rexp (lam * ∑ j : Fin m, p.2 j ^ 2)) ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0) (gaussPi (m + 1)) :=
      hmp.integrable_comp_of_integrable hprod
    refine hcomp.congr (ae_of_all _ fun x => ?_)
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
      Fin.sum_univ_succ, mul_add, Real.exp_add, Fin.removeNth, Fin.succAbove_zero]

/-- Elementary inequality: for `δ > 0`, `δ - log (1 + δ) > 0`. -/
lemma sub_log_one_add_pos {δ : ℝ} (hδ : 0 < δ) : 0 < δ - Real.log (1 + δ) := by
  have h := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + δ) (by linarith)
  linarith

/-- Exponential `χ²_m` upper tail bound: for `δ > 0`,
`P(∑_{j : Fin m} x_j² > (1 + δ) m) ≤ exp(-m (δ - log (1 + δ)) / 2)`. -/
lemma chisq_tail_exp (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (gaussPi m).real {x : Fin m → ℝ | (1 + δ) * m < ∑ j : Fin m, x j ^ 2} ≤
      rexp (-(m : ℝ) * (δ - Real.log (1 + δ)) / 2) := by
  set lam : ℝ := δ / (2 * (1 + δ))
  have h1δ : 0 < 1 + δ := by linarith
  have hlam_pos : 0 < lam := by positivity
  have hlam_lt : lam < 1 / 2 := by
    simp only [lam]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  have h12lam : 1 - 2 * lam = (1 + δ)⁻¹ := by
    simp only [lam]; field_simp [h1δ.ne']; ring
  have hsub : {x : Fin m → ℝ | (1 + δ) * m < ∑ j : Fin m, x j ^ 2} ⊆
      {x : Fin m → ℝ | rexp (lam * ((1 + δ) * m)) ≤ rexp (lam * ∑ j : Fin m, x j ^ 2)} := fun x hx =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt hx) hlam_pos.le)
  have hint := integrable_exp_sum_sq_gaussPi m hlam_lt
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := gaussPi m)
    (ae_of_all _ fun x => (Real.exp_pos _).le) hint (rexp (lam * ((1 + δ) * m)))
  rw [integral_exp_sum_sq_gaussPi m hlam_lt] at hmarkov
  have hle1 : (gaussPi m).real {x : Fin m → ℝ | (1 + δ) * m < ∑ j : Fin m, x j ^ 2} ≤
      (gaussPi m).real {x : Fin m → ℝ | rexp (lam * ((1 + δ) * m)) ≤ rexp (lam * ∑ j : Fin m, x j ^ 2)} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hpos : 0 < rexp (lam * ((1 + δ) * m)) := Real.exp_pos _
  have hle2 : (gaussPi m).real {x : Fin m → ℝ | rexp (lam * ((1 + δ) * m)) ≤ rexp (lam * ∑ j : Fin m, x j ^ 2)} ≤
      ((√(1 - 2 * lam))⁻¹) ^ m / rexp (lam * ((1 + δ) * m)) := by
    rw [le_div_iff₀ hpos, mul_comm]; exact hmarkov
  have hpow : ((√(1 - 2 * lam))⁻¹) ^ m = rexp ((m : ℝ) * Real.log (1 + δ) / 2) := by
    rw [h12lam, Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul h1δ.le, Real.rpow_def_of_pos h1δ]
    congr 1; ring
  have hlam_prod : lam * ((1 + δ) * m) = (m : ℝ) * δ / 2 := by
    simp only [lam]; field_simp [h1δ.ne']
  have hrhs : ((√(1 - 2 * lam))⁻¹) ^ m / rexp (lam * ((1 + δ) * m)) =
      rexp (-(m : ℝ) * (δ - Real.log (1 + δ)) / 2) := by
    rw [hpow, hlam_prod, ← Real.exp_sub]; congr 1; ring
  exact hle1.trans (hle2.trans_eq hrhs)

/-! ### Exponential operator-norm tail (`lem:galerkin`) -/

private lemma integrable_prod_gaussPi (D : ℕ) (f : Fin D → ℝ → ℝ)
    (hf : ∀ d, Integrable (f d) (gaussianReal 0 1)) :
    Integrable (fun x : Fin D → ℝ => ∏ d : Fin D, f d (x d)) (gaussPi D) := by
  induction D with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact integrable_const 1
  | succ D ih =>
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (D + 1) => ℝ) 0)
        (gaussPi (D + 1)) ((gaussianReal 0 1).prod (gaussPi D)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (D + 1) => gaussianReal 0 1) 0
    have hprod : Integrable (fun p : ℝ × (Fin D → ℝ) =>
        f 0 p.1 * ∏ j : Fin D, f j.succ (p.2 j))
        ((gaussianReal 0 1).prod (gaussPi D)) :=
      (hf 0).mul_prod (ih (fun j => f j.succ) (fun j => hf j.succ))
    have hcomp : Integrable ((fun p : ℝ × (Fin D → ℝ) =>
        f 0 p.1 * ∏ j : Fin D, f j.succ (p.2 j)) ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (D + 1) => ℝ) 0) (gaussPi (D + 1)) :=
      hmp.integrable_comp_of_integrable hprod
    refine hcomp.congr (ae_of_all _ fun x => ?_)
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
      Fin.prod_univ_succ, Fin.removeNth, Fin.succAbove_zero]

private lemma chisq_inj_tail_exp {k D : ℕ} (f : Fin k → Fin D) (hf : Function.Injective f)
    {δ : ℝ} (hδ : 0 < δ) :
    (gaussPi D).real {x : Fin D → ℝ | (1 + δ) * k < ∑ i : Fin k, x (f i) ^ 2} ≤
      rexp (-(k : ℝ) * (δ - Real.log (1 + δ)) / 2) := by
  set lam : ℝ := δ / (2 * (1 + δ))
  have h1δ : 0 < 1 + δ := by linarith
  have hlam_pos : 0 < lam := by positivity
  have hlam_lt : lam < 1 / 2 := by
    simp only [lam]; rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have h12lam : 1 - 2 * lam = (1 + δ)⁻¹ := by
    simp only [lam]; field_simp [h1δ.ne']; ring
  let S : Finset (Fin D) := Finset.univ.image f
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let g : Fin D → ℝ → ℝ := fun d u => if d ∈ S then rexp (lam * u ^ 2) else 1
  have hprod_eq : ∀ x : Fin D → ℝ, rexp (lam * ∑ i : Fin k, x (f i) ^ 2) = ∏ d : Fin D, g d (x d) := fun x => by
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_image (f := fun d => rexp (lam * x d ^ 2)) (fun _ _ _ _ h => hf h)]
    simp only [g, Finset.prod_ite, Finset.prod_const_one, mul_one, S]
    congr 1; ext d; simp
  have hint : Integrable (fun x : Fin D → ℝ => rexp (lam * ∑ i : Fin k, x (f i) ^ 2)) (gaussPi D) := by
    simp_rw [hprod_eq]
    refine integrable_prod_gaussPi D g fun d => ?_
    dsimp only [g]; split_ifs
    · exact integrable_exp_mul_sq_gaussian hlam_lt
    · exact integrable_const 1
  have hmgf : ∫ x : Fin D → ℝ, rexp (lam * ∑ i : Fin k, x (f i) ^ 2) ∂gaussPi D =
      ((√(1 - 2 * lam))⁻¹) ^ k := by
    simp_rw [hprod_eq]
    rw [gaussPi, MeasureTheory.integral_fintype_prod_eq_prod]
    have hterm : ∀ d : Fin D, (∫ u : ℝ, g d u ∂gaussianReal 0 1) =
        if d ∈ S then (√(1 - 2 * lam))⁻¹ else 1 := fun d => by
      dsimp only [g]; split_ifs
      · exact integral_exp_mul_sq_gaussian hlam_lt
      · rw [integral_const]; simp
    simp only [hterm, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hfilt : (Finset.univ.filter (· ∈ S)) = S := by ext d; simp
    rw [hfilt, hScard, one_pow, mul_one]
  have hsub : {x : Fin D → ℝ | (1 + δ) * k < ∑ i : Fin k, x (f i) ^ 2} ⊆
      {x : Fin D → ℝ | rexp (lam * ((1 + δ) * k)) ≤ rexp (lam * ∑ i : Fin k, x (f i) ^ 2)} := fun x hx =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt hx) hlam_pos.le)
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := gaussPi D)
    (ae_of_all _ fun x => (Real.exp_pos _).le) hint (rexp (lam * ((1 + δ) * k)))
  rw [hmgf] at hmarkov
  have hle1 : (gaussPi D).real {x : Fin D → ℝ | (1 + δ) * k < ∑ i : Fin k, x (f i) ^ 2} ≤
      (gaussPi D).real {x : Fin D → ℝ | rexp (lam * ((1 + δ) * k)) ≤ rexp (lam * ∑ i : Fin k, x (f i) ^ 2)} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hpos : 0 < rexp (lam * ((1 + δ) * k)) := Real.exp_pos _
  have hle2 : (gaussPi D).real {x : Fin D → ℝ | rexp (lam * ((1 + δ) * k)) ≤ rexp (lam * ∑ i : Fin k, x (f i) ^ 2)} ≤
      ((√(1 - 2 * lam))⁻¹) ^ k / rexp (lam * ((1 + δ) * k)) := by
    rw [le_div_iff₀ hpos, mul_comm]; exact hmarkov
  have hpow : ((√(1 - 2 * lam))⁻¹) ^ k = rexp ((k : ℝ) * Real.log (1 + δ) / 2) := by
    rw [h12lam, Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul h1δ.le, Real.rpow_def_of_pos h1δ]
    congr 1; ring
  have hlam_prod : lam * ((1 + δ) * k) = (k : ℝ) * δ / 2 := by
    simp only [lam]; field_simp [h1δ.ne']
  have hrhs : ((√(1 - 2 * lam))⁻¹) ^ k / rexp (lam * ((1 + δ) * k)) =
      rexp (-(k : ℝ) * (δ - Real.log (1 + δ)) / 2) := by
    rw [hpow, hlam_prod, ← Real.exp_sub]; congr 1; ring
  exact hle1.trans (hle2.trans_eq hrhs)

private lemma gB_tail_exp {n p : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (gaussPi (n * p + p + n + 1)).real {x | (1 + δ) * p < ∑ j : Fin p, gB n x j ^ 2} ≤
      rexp (-(p : ℝ) * (δ - Real.log (1 + δ)) / 2) := by
  have hig : Function.Injective (ig (n := n) (p := p)) := fun j₁ j₂ h => by
    have := congrArg Fin.val h
    simp only [ig, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd] at this
    exact Fin.ext (by omega)
  exact chisq_inj_tail_exp (ig (n := n) (p := p)) hig hδ

private lemma hB_tail_exp {n p : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (gaussPi (n * p + p + n + 1)).real {x | (1 + δ) * n < ∑ i : Fin n, hB p x i ^ 2} ≤
      rexp (-(n : ℝ) * (δ - Real.log (1 + δ)) / 2) := by
  have hih : Function.Injective (ih (n := n) (p := p)) := fun i₁ i₂ h => by
    have := congrArg Fin.val h
    simp only [ih, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd] at this
    exact Fin.ext (by omega)
  exact chisq_inj_tail_exp (ih (n := n) (p := p)) hih hδ

/-- **Exponential Davidson–Szarek tail bound** (`lem:galerkin`):
for `n(p)/p → α > 0` and any `ε > 0`, there exists `c > 0` such that eventually
`P(∃ unit v, (√α + 1 + ε) √p < ‖Gv‖) ≤ 3 exp(-c p)`. -/
theorem opnorm_tail_exp (nseq : ℕ → ℕ) {α ε : ℝ} (hα : 0 < α)
    (hr : Tendsto (fun p : ℕ => (nseq p : ℝ) / p) atTop (𝓝 α)) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℕ in atTop,
      (gaussPi (nseq p * p + p + nseq p + 1)).real
        {x | ∃ v ∈ Sph p, (√α + 1 + ε) * √p < enrm (Gv x v)} ≤ 3 * rexp (-c * p) := by
  set δg : ℝ := (1 + ε / 8) ^ 2 - 1
  have hδg : 0 < δg := by simp only [δg]; nlinarith
  set δh : ℝ := ((√α + ε / 8) ^ 2 / α - 1) / 2
  have hδh : 0 < δh := by
    simp only [δh]
    have h1 : α < (√α + ε / 8) ^ 2 := by
      have : √α ^ 2 = α := Real.sq_sqrt hα.le
      nlinarith [Real.sqrt_pos.2 hα]
    have h2 : 1 < (√α + ε / 8) ^ 2 / α := (one_lt_div hα).2 h1
    linarith
  set c1 : ℝ := ε ^ 2 / 32
  set c2 : ℝ := (δg - Real.log (1 + δg)) / 2
  set c3 : ℝ := (α / 2) * (δh - Real.log (1 + δh)) / 2
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := div_pos (sub_log_one_add_pos hδg) two_pos
  have hc3 : 0 < c3 := by
    have := sub_log_one_add_pos hδh
    positivity
  set c : ℝ := min c1 (min c2 c3)
  have hc : 0 < c := lt_min hc1 (lt_min hc2 hc3)
  refine ⟨c, hc, ?_⟩
  -- For large `p`, `n/p` is close enough to `α` that `(1 + δh) * n ≤ (√α + ε/8)² * p` and `α/2 ≤ n/p`
  have hα_upper : α < (√α + ε / 8) ^ 2 / (1 + δh) := by
    have h1 : 0 < 1 + δh := by linarith
    rw [lt_div_iff₀ h1]
    simp only [δh]
    have h2 : α < (√α + ε / 8) ^ 2 := by
      have : √α ^ 2 = α := Real.sq_sqrt hα.le
      nlinarith [Real.sqrt_pos.2 hα]
    field_simp [hα.ne']
    nlinarith
  have hev_hi : ∀ᶠ p : ℕ in atTop, (nseq p : ℝ) / p < (√α + ε / 8) ^ 2 / (1 + δh) :=
    hr.eventually (gt_mem_nhds hα_upper)
  have hev_lo : ∀ᶠ p : ℕ in atTop, α / 2 < (nseq p : ℝ) / p :=
    hr.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hev_hi, hev_lo, Filter.eventually_gt_atTop 0] with p hhi hlo hp
  set n := nseq p
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hn : 0 < n := by
    by_contra h0; push Not at h0
    have : n = 0 := by omega
    rw [this, Nat.cast_zero, zero_div] at hlo; linarith
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp'
  set δnet : ℝ := ε / (4 * (√α + 1 + ε))
  have hδnet : 0 < δnet := by positivity
  have hδnet1 : 2 * δnet < 1 := by
    simp only [δnet]
    rw [← mul_div_assoc, div_lt_one (by positivity)]
    nlinarith [Real.sqrt_nonneg α]
  obtain ⟨L, U, hUs, hU⟩ := exists_enet hn hδnet
  obtain ⟨K, V, hVs, hV⟩ := exists_enet hp hδnet
  let e := finProdFinEquiv (m := L) (n := K)
  set u' : Fin (L * K) → Fin n → ℝ := fun a => U (e.symm a).1
  set v' : Fin (L * K) → Fin p → ℝ := fun a => V (e.symm a).2
  set t := ε * √p / 4
  set cval := (√α + 1 + ε / 4) * √p
  have hS := slepian_net u' v' (fun a => hUs _) (fun a => hVs _) cval
  set μ := gaussPi (n * p + p + n + 1)
  have i1 : {x | ∃ v ∈ Sph p, (√α + 1 + ε) * √p < enrm (Gv x v)} ⊆
      {x | ∃ a, cval < bil x (u' a) (v' a) + x (Fin.last _)} ∪ {x | x (Fin.last _) < -t} := by
    intro x ⟨v, hv, hlt⟩
    by_cases hγ : x (Fin.last _) < -t
    · exact Or.inr hγ
    · left
      obtain ⟨l, k, hlk⟩ := net_bound hn hp x hδnet.le hδnet1 U V hU hV hUs hVs v hv
      refine ⟨e (l, k), ?_⟩
      simp only [u', v', Equiv.symm_apply_apply]
      have hc1' : (1 - 2 * δnet) * ((√α + 1 + ε) * √p) = (√α + 1 + ε / 2) * √p := by
        simp only [δnet]; field_simp; ring
      have : (√α + 1 + ε / 2) * √p < bil x (U l) (V k) := by
        rw [← hc1']; exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt (by linarith)) hlk
      have : cval + t = (√α + 1 + ε / 2) * √p := by simp only [cval, t]; ring
      push Not at hγ
      linarith
  have i2 : {x : Fin (n * p + p + n + 1) → ℝ |
        ∃ a, cval < ∑ j, x (ig n j) * v' a j + ∑ i, x (ih p i) * u' a i} ⊆
      {x | (1 + δh) * n < ∑ i : Fin n, hB p x i ^ 2} ∪
      {x | (1 + δg) * p < ∑ j : Fin p, gB n x j ^ 2} := by
    intro x ⟨a, ha⟩
    have hg : ∑ j, x (ig n j) * v' a j ≤ enrm (gB n x) := by
      have := inner_le_enrm (gB n x) (v' a); rw [hVs _, mul_one] at this; exact this
    have hh : ∑ i, x (ih p i) * u' a i ≤ enrm (hB (n := n) p x) := by
      have := inner_le_enrm (hB (n := n) p x) (u' a); rw [hUs _, mul_one] at this; exact this
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hsum_h : ∑ i : Fin n, hB p x i ^ 2 ≤ ((√α + ε / 8) * √p) ^ 2 := by
      have h1 : (1 + δh) * n ≤ (√α + ε / 8) ^ 2 * p := by
        have := (div_lt_iff₀ hp').1 hhi
        have h1δh : 0 < 1 + δh := by linarith
        have := mul_lt_mul_of_pos_left this h1δh
        rw [← mul_assoc, mul_div_cancel₀ _ h1δh.ne'] at this
        linarith
      calc ∑ i : Fin n, hB p x i ^ 2 ≤ (1 + δh) * n := hnot.1
        _ ≤ (√α + ε / 8) ^ 2 * p := h1
        _ = ((√α + ε / 8) * √p) ^ 2 := by rw [mul_pow, Real.sq_sqrt hp'.le]
    have hsum_g : ∑ j : Fin p, gB n x j ^ 2 ≤ ((1 + ε / 8) * √p) ^ 2 := by
      calc ∑ j : Fin p, gB n x j ^ 2 ≤ (1 + δg) * p := hnot.2
        _ = (1 + ε / 8) ^ 2 * p := by simp only [δg]; ring
        _ = ((1 + ε / 8) * √p) ^ 2 := by rw [mul_pow, Real.sq_sqrt hp'.le]
    have a1 : enrm (hB (n := n) p x) ≤ (√α + ε / 8) * √p := by
      rw [enrm]
      exact (Real.sqrt_le_sqrt hsum_h).trans_eq (Real.sqrt_sq (by positivity))
    have a2 : enrm (gB n x) ≤ (1 + ε / 8) * √p := by
      rw [enrm]
      exact (Real.sqrt_le_sqrt hsum_g).trans_eq (Real.sqrt_sq (by positivity))
    have h5 : cval < (√α + ε / 8) * √p + (1 + ε / 8) * √p := by linarith
    have h6 : (√α + ε / 8) * √p + (1 + ε / 8) * √p = cval := by simp only [cval]; ring
    rw [h6] at h5; exact lt_irrefl _ h5
  have ht1 : μ.real {x | x (Fin.last _) < -t} ≤ rexp (-c * p) := by
    refine (coord_tail_exp (Fin.last _) (by positivity)).trans (Real.exp_le_exp.2 ?_)
    have ht_sq : -(t ^ 2) / 2 = -c1 * p := by
      simp only [t, c1, div_pow, mul_pow, Real.sq_sqrt hp'.le]; ring
    rw [ht_sq]
    have : c ≤ c1 := min_le_left _ _
    nlinarith
  have ht2 : μ.real {x | (1 + δg) * p < ∑ j : Fin p, gB n x j ^ 2} ≤ rexp (-c * p) := by
    refine (gB_tail_exp hδg).trans (Real.exp_le_exp.2 ?_)
    have : -(p : ℝ) * (δg - Real.log (1 + δg)) / 2 = -c2 * p := by simp only [c2]; ring
    rw [this]
    have : c ≤ c2 := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith
  have ht3 : μ.real {x | (1 + δh) * n < ∑ i : Fin n, hB p x i ^ 2} ≤ rexp (-c * p) := by
    refine (hB_tail_exp hδh).trans (Real.exp_le_exp.2 ?_)
    have hn_ge : (α / 2) * p ≤ n := le_of_lt ((lt_div_iff₀ hp').1 hlo)
    have hpos_d : 0 < δh - Real.log (1 + δh) := sub_log_one_add_pos hδh
    have : c ≤ c3 := (min_le_right _ _).trans (min_le_right _ _)
    simp only [c3] at this
    nlinarith
  calc μ.real {x | ∃ v ∈ Sph p, (√α + 1 + ε) * √p < enrm (Gv x v)}
      ≤ μ.real {x | ∃ a, cval < bil x (u' a) (v' a) + x (Fin.last _)} +
          μ.real {x | x (Fin.last _) < -t} :=
        (measureReal_mono i1).trans (measureReal_union_le _ _)
    _ ≤ (μ.real {x | (1 + δh) * n < ∑ i : Fin n, hB p x i ^ 2} +
          μ.real {x | (1 + δg) * p < ∑ j : Fin p, gB n x j ^ 2}) +
          μ.real {x | x (Fin.last _) < -t} := by
        gcongr
        exact hS.trans ((measureReal_mono i2).trans (measureReal_union_le _ _))
    _ ≤ (rexp (-c * p) + rexp (-c * p)) + rexp (-c * p) := by gcongr
    _ = 3 * rexp (-c * p) := by ring

/-- **In particular** (`lem:galerkin`): `P(‖G / √p‖ > √α + 2) ≤ 3 exp(-c p)` eventually. -/
theorem opnorm_le_sqrt_add_two_exp (nseq : ℕ → ℕ) {α : ℝ} (hα : 0 < α)
    (hr : Tendsto (fun p : ℕ => (nseq p : ℝ) / p) atTop (𝓝 α)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℕ in atTop,
      (gaussPi (nseq p * p + p + nseq p + 1)).real
        {x | ∃ v ∈ Sph p, (√α + 2) * √p < enrm (Gv x v)} ≤ 3 * rexp (-c * p) := by
  simpa [show √α + 1 + 1 = √α + 2 by ring] using opnorm_tail_exp nseq hα hr one_pos

/-! ### Strong law of large numbers for i.i.d. squared labels (`lem:galerkin`) -/

/-- **Almost sure limit of the label term** (`lem:galerkin`): for i.i.d. real-valued labels
`ξ : ℕ → Ω → ℝ` with `E[ξ_0²] < ∞`, `n⁻¹ ∑_{i < n} ξ_i² → E[ξ_0²]` almost surely. -/
theorem label_sq_ae_tendsto {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {ξ : ℕ → Ω → ℝ} (hindep : Pairwise (fun i j => IndepFun (ξ i) (ξ j) volume))
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) volume volume)
    (hsq : Integrable (fun ω => ξ 0 ω ^ 2) volume) :
    ∀ᵐ ω ∂(volume : Measure Ω),
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, ξ i ω ^ 2) / n) atTop
        (𝓝 (∫ ω, ξ 0 ω ^ 2)) := by
  have hmeas_sq : Measurable (fun x : ℝ => x ^ 2) := measurable_id.pow_const 2
  exact ProbabilityTheory.strong_law_ae_real (fun i ω => ξ i ω ^ 2) hsq
    (fun i j hij => (hindep hij).comp hmeas_sq hmeas_sq)
    (fun i => (hident i).comp hmeas_sq)

end FrozenCGMT.Gauss
