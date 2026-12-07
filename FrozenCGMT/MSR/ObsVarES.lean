/-
**Annealed `lem:var` and `cor:obs-smooth` for non-convex MSR actions with arbitrary (non-Gaussian) row inputs.**

`MSR/ObsVarGauss` proves `Var_w(E_g ζ(x_0)) ≤ V₀/n` for Gaussian row inputs through the Gaussian Poincaré inequality. Here the same
bound is proved for **any** laws `P_L`, `P_R` of the row inputs with finite moments, through the Efron–Stein inequality
(`Annealed/EfronStein`), under the same regularity `RowFamC1` (the row solutions are `K`-Lipschitz in the row input, uniformly in
the Gaussian field).

At `s = 0` the rows of `x_0` decouple: `x_0 = Σ_r e_r sol_r(w_r, z_r(g))`. Replacing the input of row `r` by `0` moves `x_0` by a
vector `e_r δ_r` with `‖δ_r‖ ≤ K‖w_r‖`. A second-order Taylor bound gives

  `|ζ(x) − ζ(x^{(r)})| ≤ ‖(∇ζ(x^{(r)}))_r‖ K‖w_r‖ + (C_ζ/n) U^q T_r^q K²‖w_r‖²`,

with `U = 1 + ‖x‖/√n`, `T_r = 1 + K‖w_r‖`. The point `x^{(r)}` does not depend on `w_r`, so the expectation of the first term
squared factorises (`lintegral_upd_mul_L/R`). Summing over the rows gives `Var_w(E_g ζ(x_0)) ≤ V₀/n` (`var0_le_of_lip`).

* **`PopProb.var0_le_of_lip`**: `Var_w(E_g ζ(x_0)) ≤ V0ES/n` for arbitrary row-input laws with `E‖ξ‖^{4q+8} < ∞`.
* **`PopProb.obs_var_tail_ann_lip`**: unconditional annealed `L²`, variance and Chebyshev bounds for general smooth `ζ` at every
  `s ∈ [0,1]`, for arbitrary row-input laws.
* **`GDPop.obs_var_tail_ann_gd_lip`**: gradient descent with arbitrary labels and initialisations with finite moments.
-/
import FrozenCGMT.MSR.ObsVarGauss
import FrozenCGMT.Annealed.EfronStein

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge FrozenCGMT.Annealed
open FrozenCGMT.Est (Consts)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace FrozenCGMT.MSR

/-! ### 1. Second-order Taylor bound for an observable -/

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a segment where `‖D gΦ‖ ≤ B`: `‖gΦ b − gΦ a‖ ≤ B‖b − a‖` and `|Φ b − Φ a − ⟨gΦ a, b − a⟩| ≤ B‖b − a‖²`. -/
lemma obs_taylor (o : Frozen.Obs E) (a b : E) {B : ℝ}
    (hB : ∀ z ∈ segment ℝ a b, ‖fderiv ℝ o.gΦ z‖ ≤ B) :
    ‖o.gΦ b - o.gΦ a‖ ≤ B * ‖b - a‖ ∧ |o.Φ b - o.Φ a - ⟪o.gΦ a, b - a⟫| ≤ B * ‖b - a‖ ^ 2 := by
  have hdg : ∀ z, DifferentiableAt ℝ o.gΦ z := fun z => (o.hgΦ.differentiable one_ne_zero) z
  have hseg : Convex ℝ (segment ℝ a b) := convex_segment a b
  have ha : a ∈ segment ℝ a b := left_mem_segment ℝ a b
  have hb : b ∈ segment ℝ a b := right_mem_segment ℝ a b
  have h1 : ∀ z ∈ segment ℝ a b, ‖o.gΦ z - o.gΦ a‖ ≤ B * ‖b - a‖ := fun z hz => by
    have := hseg.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdg z) hB ha hz
    refine this.trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hB a ha)))
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := (segment_eq_image_lineMap ℝ a b ▸ hz : z ∈ AffineMap.lineMap a b '' Set.Icc (0:ℝ) 1)
    rw [AffineMap.lineMap_apply_module', show t • (b - a) + a - a = t • (b - a) by abel, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht0]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1
  refine ⟨h1 b hb, ?_⟩
  -- `ψ z = Φ z − ⟨gΦ a, z⟩` has derivative `⟨gΦ z − gΦ a, ·⟩`
  set ψ : E → ℝ := fun z => o.Φ z - ⟪o.gΦ a, z⟫
  have hψ : ∀ z, HasFDerivAt ψ (innerSL ℝ (o.gΦ z - o.gΦ a)) z := fun z => by
    have h := (o.hΦ z).sub ((innerSL ℝ (o.gΦ a)).hasFDerivAt (x := z))
    refine h.congr_fderiv ?_
    ext v; simp [inner_sub_left]
  have hψb : ∀ z ∈ segment ℝ a b, ‖fderiv ℝ ψ z‖ ≤ B * ‖b - a‖ := fun z hz => by
    rw [(hψ z).fderiv]
    refine (le_of_eq ?_).trans (h1 z hz)
    exact innerSL_apply_norm ℝ _
  have := hseg.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hψ z).differentiableAt) hψb ha hb
  have e : ψ b - ψ a = o.Φ b - o.Φ a - ⟪o.gΦ a, b - a⟫ := by
    simp only [ψ, inner_sub_right]; ring
  rw [e, Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_); ring

end Taylor

/-! ### 2. Factorisation over one row of a product measure -/

section Factor

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `E[h(w with w_i := a₀) B(w_i)] = E[h(w with w_i := a₀)] E[B]` under `Measure.pi`. -/
lemma lintegral_upd_mul (i : ι) (a₀ : E) {h : (ι → E) → ℝ≥0∞} (hh : Measurable h) {B : E → ℝ≥0∞} (hB : Measurable B) :
    ∫⁻ w, h (Function.update w i a₀) * B (w i) ∂(Measure.pi fun _ => ν) =
      (∫⁻ w, h (Function.update w i a₀) ∂(Measure.pi fun _ => ν)) * ∫⁻ a, B a ∂ν := by
  set S : Finset ι := Finset.univ.erase i
  set T : Finset ι := {i}
  have hST : Disjoint S T := by simp [S, T]
  have hind : iIndepFun (fun j (w : ι → E) => w j) (Measure.pi fun _ => ν) :=
    iIndepFun_pi (X := fun _ (a : E) => a) fun _ => measurable_id.aemeasurable
  have hI := hind.indepFun_finset S T hST fun j => measurable_pi_apply j
  set ext : (S → E) → (ι → E) := fun v k => if hk : k ∈ S then v ⟨k, hk⟩ else a₀
  have hext : Measurable ext := measurable_pi_iff.2 fun k => by
    by_cases hk : k ∈ S
    · simp only [ext, hk, dif_pos]; exact measurable_pi_apply _
    · simp only [ext, hk, dif_neg, not_false_eq_true]; exact measurable_const
  have e1 : ∀ w : ι → E, Function.update w i a₀ = ext (fun j : S => w j) := fun w => by
    funext k
    by_cases hk : k = i
    · subst hk; simp [ext, S]
    · have : k ∈ S := by simp [S, hk]
      simp [ext, this, Function.update_of_ne hk]
  have e2 : ∀ w : ι → E, w i = (fun j : T => w j) ⟨i, by simp [T]⟩ := fun w => rfl
  have hI' := hI.comp (hh.comp hext) (hB.comp (measurable_pi_apply (⟨i, by simp [T]⟩ : T)))
  have := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    ((hh.comp hext).comp (measurable_pi_iff.2 fun j : S => measurable_pi_apply (j : ι)))
    ((hB.comp (measurable_pi_apply (⟨i, by simp [T]⟩ : T))).comp
      (measurable_pi_iff.2 fun j : T => measurable_pi_apply (j : ι))) hI'
  simp only [Function.comp_def, Pi.mul_apply] at this
  simp_rw [e1]
  rw [this]
  congr 1
  exact (measurePreserving_eval (fun _ : ι => ν) i).lintegral_comp hB

end Factor

/-! ### 3. Lipschitz row solutions and the row update -/

section RowUpd

variable {K τ E : Type*} [Fintype K] [Fintype τ] [DecidableEq K] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under `RowFamC1`, `ξ ↦ sol ξ S z` is `κr S · C`-Lipschitz. -/
lemma RowFam.sol_lip {Y : Lay K} {F : RowFam E Y τ} {C : ℝ} (hF : RowFamC1 F C) {S : Matrix K K ℝ} (hS : SOk Y S)
    (z : EuclideanSpace ℝ K) (a b : E) : ‖F.sol a S z - F.sol b S z‖ ≤ F.κr S * C * ‖a - b‖ := by
  set f : E → EuclideanSpace ℝ K := fun ξ => F.sol ξ S z with hf
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (s := Set.univ) (C := F.κr S * C)
    (fun x _ => (F.contDiff_sol hF S z).differentiable one_ne_zero x)
    (fun x _ => F.norm_fderiv_sol_le hF hS z x) convex_univ (Set.mem_univ b) (Set.mem_univ a)
  exact h

end RowUpd

section MwES

variable {ι κ K τ EL ER : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  [TopologicalSpace EL] [MeasurableSpace EL] [OpensMeasurableSpace EL] [SecondCountableTopology EL]
  [TopologicalSpace ER] [MeasurableSpace ER] [OpensMeasurableSpace ER] [SecondCountableTopology ER]
  {S : Cols K} (P : PopProb S τ EL ER) (V : KP S)

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "W" => (ι → EL) × (κ → ER)

lemma PopProb.integrable_Mw [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (q : ℕ)
    (hm4L : Integrable (fun ξ => g0sq P.FL ξ ^ (4 * (q + 1))) P.PL)
    (hm4R : Integrable (fun ς => g0sq P.FR ς ^ (4 * (q + 1))) P.PR) :
    Integrable (fun w : W => P.Mw V q w) (PW ι κ P.PL P.PR) := by
  have := P.pL
  have := P.pR
  set N := 4 * (q + 1)
  have h1' : Integrable (fun w : W => nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N) (PW ι κ P.PL P.PR) :=
    (int_comp_eval_fst (Measure.pi fun _ : ι => P.PL) (Measure.pi fun _ : κ => P.PR)
      ((integrable_finsetSum Finset.univ fun i _ =>
        (MeasureTheory.measurePreserving_eval (fun _ : ι => P.PL) i).integrable_comp_of_integrable hm4L).const_mul nR⁻¹)).1
  have h2' : Integrable (fun w : W => pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N) (PW ι κ P.PL P.PR) :=
    (int_comp_eval_snd (Measure.pi fun _ : ι => P.PL) (Measure.pi fun _ : κ => P.PR)
      ((integrable_finsetSum Finset.univ fun j _ =>
        (MeasureTheory.measurePreserving_eval (fun _ : κ => P.PR) j).integrable_comp_of_integrable hm4R).const_mul pR⁻¹)).1
  refine ((integrable_const (P.aM V q)).add ((h1'.add (h2'.const_mul (Q.α⁻¹ ^ N))).const_mul (bM q * 2 ^ N))).mono'
    (P.continuous_Mw V q).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (P.Mw_nonneg V H q w)]
  have hM := P.Mw_le V (Q := Q) q w
  have hc := P.c0w_pow_le V (Q := Q) N w
  have e2N : 2 * N = 8 * (q + 1) := by omega
  rw [e2N] at hc
  have hb0 : 0 ≤ bM q := by unfold bM; positivity
  simp only [Pi.add_apply]
  linarith [mul_le_mul_of_nonneg_left hc hb0]

/-- `E_{w,g}(1 + ‖x_0‖/√n)^{4q} ≤ MwAnn`. -/
lemma PopProb.lint_U_le [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (q : ℕ)
    (hm4L : Integrable (fun ξ => g0sq P.FL ξ ^ (4 * (q + 1))) P.PL)
    (hm4R : Integrable (fun ς => g0sq P.FR ς ^ (4 * (q + 1))) P.PR) :
    ∫⁻ x, ENNReal.ofReal ((1 + ‖(P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)‖ / Q.s) ^ (4 * q)) ∂(P.PJ ι κ) ≤
      ENNReal.ofReal (P.MwAnn V Q q) := by
  have := P.pL
  have := P.pR
  have hXc := P.continuous_Xs V (ι := ι) (κ := κ) 0
  have hm : Measurable fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      ENNReal.ofReal ((1 + ‖(P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)‖ / Q.s) ^ (4 * q)) :=
    (ENNReal.continuous_ofReal.comp ((continuous_const.add (hXc.norm.div_const _)).pow _)).measurable
  rw [lintegral_prod _ hm.aemeasurable]
  have hinner : ∀ w : W, ∫⁻ g, ENNReal.ofReal ((1 + ‖(P.inst V w.1 w.2).core.X (θs 0 g)‖ / Q.s) ^ (4 * q))
      ∂(gaussPi (NC ι κ K + 1)) ≤ ENNReal.ofReal (P.Mw V q w) := fun w => by
    have hi := (Mask.pg_Wt_s (P.inst V w.1 w.2).core 0 (4 * (q + 1))).integrable
      (Mask.continuous_Wt_s (P.inst V w.1 w.2).core 0 (4 * (q + 1))).aestronglyMeasurable
    have hB := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
    have h0 : ∀ g, 0 ≤ Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)) := fun g =>
      pow_nonneg (by have := Mask.one_le_Wt hB (θs 0 g); linarith) _
    have hpt : ∀ g, (1 + ‖(P.inst V w.1 w.2).core.X (θs 0 g)‖ / Q.s) ^ (4 * q) ≤
        Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)) := fun g => by
      have hk : 1 ≤ (P.inst V w.1 w.2).core.κb (θs 0 g) ^ 5 := one_le_pow₀ (hB.hκ _)
      have hZ0 : 1 ≤ 1 + ‖(P.inst V w.1 w.2).core.X (θs 0 g)‖ / Q.s := by
        have := Q.s_pos; have : 0 ≤ ‖(P.inst V w.1 w.2).core.X (θs 0 g)‖ / Q.s := by positivity
        linarith
      have hZ : 1 + ‖(P.inst V w.1 w.2).core.X (θs 0 g)‖ / Q.s ≤ Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) :=
        le_mul_of_one_le_left (by linarith) hk
      exact (pow_le_pow_right₀ hZ0 (by omega)).trans (pow_le_pow_left₀ (by linarith) hZ _)
    refine (lintegral_mono fun g => ENNReal.ofReal_le_ofReal (hpt g)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
    exact ENNReal.ofReal_le_ofReal (P.moments_w V H.hα w q ⟨le_rfl, zero_le_one⟩)
  refine (lintegral_mono hinner).trans ?_
  have hMwi := P.integrable_Mw V H q hm4L hm4R
  rw [← ofReal_integral_eq_lintegral_ofReal hMwi (ae_of_all _ fun w => P.Mw_nonneg V H q w)]
  exact ENNReal.ofReal_le_ofReal (P.integral_Mw_le V H q hm4L hm4R)

end MwES

section ES

variable {ι κ K τ EL ER : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [MeasurableSpace EL] [BorelSpace EL]
  [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [MeasurableSpace ER] [BorelSpace ER]
  [SecondCountableTopology ER] [CompleteSpace ER]
  {S : Cols K} (P : PopProb S τ EL ER) (V : KP S)

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "W" => (ι → EL) × (κ → ER)

/-- Replace the input of row `r` by `0`. -/
def updW : ι ⊕ κ → W → W
  | Sum.inl i, w => (Function.update w.1 i 0, w.2)
  | Sum.inr j, w => (w.1, Function.update w.2 j 0)

/-- The norm of the input of row `r`. -/
noncomputable def tnW : ι ⊕ κ → W → ℝ
  | Sum.inl i, w => ‖w.1 i‖
  | Sum.inr j, w => ‖w.2 j‖

lemma tnW_nonneg (r : ι ⊕ κ) (w : W) : 0 ≤ tnW r w := by cases r <;> exact norm_nonneg _

lemma continuous_updW (r : ι ⊕ κ) : Continuous (updW (ι := ι) (κ := κ) (EL := EL) (ER := ER) r) := by
  cases r with
  | inl i => exact (continuous_fst.update i continuous_const).prodMk continuous_snd
  | inr j => exact continuous_fst.prodMk (continuous_snd.update j continuous_const)

lemma continuous_tnW (r : ι ⊕ κ) : Continuous (tnW (ι := ι) (κ := κ) (EL := EL) (ER := ER) r) := by
  cases r with
  | inl i => exact ((continuous_apply i).comp continuous_fst).norm
  | inr j => exact ((continuous_apply j).comp continuous_snd).norm

/-- The Lipschitz constant of the row solutions. -/
noncomputable def PopProb.KCs (CL CR : ℝ) : ℝ := max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)

lemma PopProb.KCs_nonneg {CL CR : ℝ} (hCL : RowFamC1 P.FL CL) : 0 ≤ P.KCs V CL CR :=
  (mul_nonneg (P.FL.κr_nonneg _) hCL.hC).trans (le_max_left _ _)

/-- **Row update at `s = 0`**: `x_0(updW r w) = x_0(w) − e_r δ` with `‖δ‖ ≤ K tnW r w`. -/
lemma PopProb.X0_updW [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    {CL CR : ℝ} (hCL : RowFamC1 P.FL CL) (hCR : RowFamC1 P.FR CR) (r : ι ⊕ κ) (w : W)
    (g : Fin (NC ι κ K + 1) → ℝ) :
    ∃ δ : EK, (P.inst V (updW r w).1 (updW r w).2).core.X (θs 0 g) =
        (P.inst V w.1 w.2).core.X (θs 0 g) - embL r δ ∧ ‖δ‖ ≤ P.KCs V CL CR * tnW r w := by
  have hα : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [np_ratio Q, H.hα]
  -- rows other than `r` agree, row `r` moves by `δ`
  have hrow : ∀ (w' : W) (r' : ι ⊕ κ), rowL r' ((P.inst V w'.1 w'.2).core.X (θs 0 g)) =
      match r' with
      | Sum.inl i => P.FL.sol (w'.1 i) (-V.χR) (noiseMap ((P.inst V w'.1 w'.2).ur (Sum.inl i)) g)
      | Sum.inr j => P.FR.sol (w'.2 j) (-(P.α • V.χL)) (noiseMap ((P.inst V w'.1 w'.2).ur (Sum.inr j)) g) := by
    intro w' r'
    cases r' with
    | inl i => exact P.xL_eq V w'.1 w'.2 i g
    | inr j => exact P.xR_eq V w'.1 w'.2 hα j g
  set x := (P.inst V w.1 w.2).core.X (θs 0 g)
  set x' := (P.inst V (updW r w).1 (updW r w).2).core.X (θs 0 g)
  have hother : ∀ r' : ι ⊕ κ, r' ≠ r → rowL r' x' = rowL r' x := fun r' hne => by
    simp only [x, x', hrow]
    cases r with
    | inl i =>
      cases r' with
      | inl i' =>
        have : i' ≠ i := fun h => hne (by rw [h])
        simp only [updW, Function.update_of_ne this]; rfl
      | inr j' => rfl
    | inr j =>
      cases r' with
      | inl i' => rfl
      | inr j' =>
        have : j' ≠ j := fun h => hne (by rw [h])
        simp only [updW, Function.update_of_ne this]; rfl
  refine ⟨rowL r x - rowL r x', ?_, ?_⟩
  · ext ⟨r', a⟩
    simp only [PiLp.sub_apply, embL_apply]
    by_cases h : r' = r
    · subst h; simp [rowL_apply]
    · simp only [h, if_false, sub_zero]
      have := congrArg (fun v : EK => v a) (hother r' h)
      simpa [rowL_apply] using this
  · have e : rowL r x - rowL r x' = match r with
        | Sum.inl i => P.FL.sol (w.1 i) (-V.χR) (noiseMap ((P.inst V w.1 w.2).ur (Sum.inl i)) g) -
            P.FL.sol 0 (-V.χR) (noiseMap ((P.inst V w.1 w.2).ur (Sum.inl i)) g)
        | Sum.inr j => P.FR.sol (w.2 j) (-(P.α • V.χL)) (noiseMap ((P.inst V w.1 w.2).ur (Sum.inr j)) g) -
            P.FR.sol 0 (-(P.α • V.χL)) (noiseMap ((P.inst V w.1 w.2).ur (Sum.inr j)) g) := by
      simp only [x, x', hrow]
      cases r with
      | inl i => simp only [updW, Function.update_self]; rfl
      | inr j => simp only [updW, Function.update_self]; rfl
    rw [e]
    cases r with
    | inl i =>
      refine (P.FL.sol_lip hCL V.sokL _ _ _).trans ?_
      simp only [sub_zero, tnW]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    | inr j =>
      refine (P.FR.sol_lip hCR (V.sokR P.α) _ _ _).trans ?_
      simp only [sub_zero, tnW]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

omit [MeasurableSpace EL] [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
  [MeasurableSpace ER] [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER] in
/-- **Pointwise bound for one row.** If `x' = x − e_r δ` with `‖δ‖ ≤ d` then, with `B = (C_ζ/n)((1 + ‖x‖/s)(1 + d))^q`,
`(ζ(x) − ζ(x'))² ≤ 2‖(∇ζ(x'))_r‖² d² + 2B²d⁴` and `‖(∇ζ(x'))_r‖² ≤ 2‖(∇ζ(x))_r‖² + 2B²d²`. -/
lemma obs_row_diff (o : Frozen.Obs Sp) (Q : Consts ι κ) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q) (x : Sp) (r : ι ⊕ κ) (δ : EK) {d : ℝ}
    (hd : ‖δ‖ ≤ d) :
    (o.Φ x - o.Φ (x - embL r δ)) ^ 2 ≤
        2 * ‖rowL r (o.gΦ (x - embL r δ))‖ ^ 2 * d ^ 2 +
          2 * (Cζ / nR * ((1 + ‖x‖ / Q.s) * (1 + d)) ^ q) ^ 2 * d ^ 4 ∧
      ‖rowL r (o.gΦ (x - embL r δ))‖ ^ 2 ≤
        2 * ‖rowL r (o.gΦ x)‖ ^ 2 + 2 * (Cζ / nR * ((1 + ‖x‖ / Q.s) * (1 + d)) ^ q) ^ 2 * d ^ 2 := by
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have hs1 := Q.s_one
  have hs0 := Q.s_pos
  have hn0 : 0 < nR := nR_pos Q
  set x' := x - embL r δ
  set B := Cζ / nR * ((1 + ‖x‖ / Q.s) * (1 + d)) ^ q
  have hB0 : 0 ≤ B := by positivity
  have hseg : ∀ z ∈ segment ℝ x' x, ‖fderiv ℝ o.gΦ z‖ ≤ B := fun z hz => by
    have hsub : segment ℝ x' x ⊆ Metric.closedBall x d :=
      (convex_closedBall x d).segment_subset
        (by rw [Metric.mem_closedBall, dist_eq_norm]; simp only [x', sub_sub_cancel_left, norm_neg, norm_embL]; exact hd)
        (Metric.mem_closedBall_self hd0)
    have hz' := hsub hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz'
    have hzn : ‖z‖ ≤ ‖x‖ + d := by
      have := norm_sub_norm_le z x; linarith
    refine (h2 z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ q) (by positivity))
    have h1 : ‖z‖ / Q.s ≤ ‖x‖ / Q.s + d := by
      rw [div_le_iff₀ hs0]
      have : d ≤ d * Q.s := le_mul_of_one_le_right hd0 hs1
      rw [add_mul, div_mul_cancel₀ _ hs0.ne']; linarith
    have h2' : 0 ≤ ‖x‖ / Q.s * d := by positivity
    nlinarith
  obtain ⟨hg, hT⟩ := obs_taylor o x' x hseg
  have hxx : x - x' = embL r δ := by simp [x']
  rw [hxx, norm_embL] at hg hT
  have hin : ⟪o.gΦ x', embL r δ⟫ = ⟪δ, rowL r (o.gΦ x')⟫ := by rw [real_inner_comm, inner_embL]
  rw [hin] at hT
  have hA := abs_real_inner_le_norm δ (rowL r (o.gΦ x'))
  set A := ‖rowL r (o.gΦ x')‖
  have hA0 : 0 ≤ A := norm_nonneg _
  have hδ2 : ‖δ‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  constructor
  · have hD : |o.Φ x - o.Φ x'| ≤ A * d + B * d ^ 2 := by
      have e := abs_sub_abs_le_abs_sub (o.Φ x - o.Φ x') ⟪δ, rowL r (o.gΦ x')⟫
      have h3 : |⟪δ, rowL r (o.gΦ x')⟫| ≤ A * d := hA.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hd hA0)
      have h4 : B * ‖δ‖ ^ 2 ≤ B * d ^ 2 := mul_le_mul_of_nonneg_left hδ2 hB0
      linarith
    have hsq : (o.Φ x - o.Φ x') ^ 2 ≤ (A * d + B * d ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2
    nlinarith [sq_nonneg (A * d - B * d ^ 2)]
  · have h5 : A ≤ ‖rowL r (o.gΦ x)‖ + B * d := by
      have e : rowL r (o.gΦ x') = rowL r (o.gΦ x) - rowL r (o.gΦ x - o.gΦ x') := by rw [map_sub]; abel
      have h6 : ‖rowL r (o.gΦ x - o.gΦ x')‖ ≤ B * d :=
        (norm_rowL_le r _).trans (hg.trans (mul_le_mul_of_nonneg_left hd hB0))
      calc A = ‖rowL r (o.gΦ x) - rowL r (o.gΦ x - o.gΦ x')‖ := by rw [← e]
        _ ≤ ‖rowL r (o.gΦ x)‖ + ‖rowL r (o.gΦ x - o.gΦ x')‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have := pow_le_pow_left₀ hA0 h5 2
    nlinarith [sq_nonneg (‖rowL r (o.gΦ x)‖ - B * d)]

/-! ### 4. Moments and factorisation on the row-input space -/

/-- The input moment `E(1 + ‖ξ‖)^{4q+8} + E(1 + ‖ς‖)^{4q+8}`. -/
noncomputable def PopProb.MiES (q : ℕ) : ℝ :=
  (∫ ξ, (1 + ‖ξ‖) ^ (4 * q + 8) ∂P.PL) + ∫ ς, (1 + ‖ς‖) ^ (4 * q + 8) ∂P.PR

lemma PopProb.MiES_nonneg (q : ℕ) : 0 ≤ P.MiES q :=
  add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)

/-- `E f(tnW r w) ≤ MiES` for `f ≤ (1 + ·)^{4q+8}`. -/
lemma PopProb.lint_tn_le (q : ℕ)
    (iL : Integrable (fun ξ : EL => (1 + ‖ξ‖) ^ (4 * q + 8)) P.PL)
    (iR : Integrable (fun ς : ER => (1 + ‖ς‖) ^ (4 * q + 8)) P.PR) (r : ι ⊕ κ) :
    ∫⁻ w, ENNReal.ofReal ((1 + tnW r w) ^ (4 * q + 8)) ∂(PW ι κ P.PL P.PR) ≤ ENNReal.ofReal (P.MiES q) := by
  have := P.pL
  have := P.pR
  have hiL0 : 0 ≤ ∫ ξ, (1 + ‖ξ‖) ^ (4 * q + 8) ∂P.PL := integral_nonneg fun _ => by positivity
  have hiR0 : 0 ≤ ∫ ς, (1 + ‖ς‖) ^ (4 * q + 8) ∂P.PR := integral_nonneg fun _ => by positivity
  cases r with
  | inl i =>
    have hm : Measurable fun w : W => ENNReal.ofReal ((1 + ‖w.1 i‖) ^ (4 * q + 8)) :=
      (ENNReal.continuous_ofReal.comp ((continuous_const.add
        ((continuous_apply i).comp continuous_fst).norm).pow _)).measurable
    show ∫⁻ w, ENNReal.ofReal ((1 + ‖w.1 i‖) ^ (4 * q + 8)) ∂((Measure.pi fun _ : ι => P.PL).prod _) ≤ _
    rw [lintegral_prod _ hm.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [(measurePreserving_eval (fun _ : ι => P.PL) i).lintegral_comp
      (f := fun ξ : EL => ENNReal.ofReal ((1 + ‖ξ‖) ^ (4 * q + 8)))
      (ENNReal.continuous_ofReal.comp ((continuous_const.add continuous_norm).pow _)).measurable,
      ← ofReal_integral_eq_lintegral_ofReal iL (ae_of_all _ fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (by unfold PopProb.MiES; linarith)
  | inr j =>
    have hm : Measurable fun w : W => ENNReal.ofReal ((1 + ‖w.2 j‖) ^ (4 * q + 8)) :=
      (ENNReal.continuous_ofReal.comp ((continuous_const.add
        ((continuous_apply j).comp continuous_snd).norm).pow _)).measurable
    show ∫⁻ w : W, ENNReal.ofReal ((1 + ‖w.2 j‖) ^ (4 * q + 8))
      ∂((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)) ≤ _
    rw [lintegral_prod_symm _ hm.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [(measurePreserving_eval (fun _ : κ => P.PR) j).lintegral_comp
      (f := fun ς : ER => ENNReal.ofReal ((1 + ‖ς‖) ^ (4 * q + 8)))
      (ENNReal.continuous_ofReal.comp ((continuous_const.add continuous_norm).pow _)).measurable,
      ← ofReal_integral_eq_lintegral_ofReal iR (ae_of_all _ fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (by unfold PopProb.MiES; linarith)

/-- **Factorisation over one row** on `(ι → EL) × (κ → ER)`. -/
lemma PopProb.lint_updW_mul (r : ι ⊕ κ) {h : W → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ w, h (updW r w) * ENNReal.ofReal (tnW r w ^ 2) ∂(PW ι κ P.PL P.PR) =
      (∫⁻ w, h (updW r w) ∂(PW ι κ P.PL P.PR)) *
        match r with
        | Sum.inl _ => ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2) ∂P.PL
        | Sum.inr _ => ∫⁻ ς, ENNReal.ofReal (‖ς‖ ^ 2) ∂P.PR := by
  have := P.pL
  have := P.pR
  have hBL : Measurable fun ξ : EL => ENNReal.ofReal (‖ξ‖ ^ 2) :=
    (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).measurable
  have hBR : Measurable fun ς : ER => ENNReal.ofReal (‖ς‖ ^ 2) :=
    (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).measurable
  have hhu : Measurable fun w => h (updW r w) := hh.comp (continuous_updW r).measurable
  cases r with
  | inl i =>
    show ∫⁻ w : W, h (Function.update w.1 i 0, w.2) * ENNReal.ofReal (‖w.1 i‖ ^ 2)
        ∂((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)) =
      (∫⁻ w : W, h (Function.update w.1 i 0, w.2) ∂((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR))) *
        ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2) ∂P.PL
    have hhu' : Measurable fun w : W => h (Function.update w.1 i 0, w.2) := hhu
    have hm2 : Measurable fun w : W => h (Function.update w.1 i 0, w.2) * ENNReal.ofReal (‖w.1 i‖ ^ 2) :=
      hhu.mul (hBL.comp ((measurable_pi_apply i).comp measurable_fst))
    rw [lintegral_prod _ hm2.aemeasurable, lintegral_prod _ hhu'.aemeasurable]
    simp_rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have hH : Measurable fun v : ι → EL => ∫⁻ w2, h (v, w2) ∂(Measure.pi fun _ : κ => P.PR) :=
      hh.lintegral_prod_right'
    exact lintegral_upd_mul P.PL i 0 hH hBL
  | inr j =>
    show ∫⁻ w : W, h (w.1, Function.update w.2 j 0) * ENNReal.ofReal (‖w.2 j‖ ^ 2)
        ∂((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)) =
      (∫⁻ w : W, h (w.1, Function.update w.2 j 0) ∂((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR))) *
        ∫⁻ ς, ENNReal.ofReal (‖ς‖ ^ 2) ∂P.PR
    have hhu' : Measurable fun w : W => h (w.1, Function.update w.2 j 0) := hhu
    have hm2 : Measurable fun w : W => h (w.1, Function.update w.2 j 0) * ENNReal.ofReal (‖w.2 j‖ ^ 2) :=
      hhu.mul (hBR.comp ((measurable_pi_apply j).comp measurable_snd))
    rw [lintegral_prod_symm _ hm2.aemeasurable, lintegral_prod_symm _ hhu'.aemeasurable]
    simp_rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have hH : Measurable fun v : κ → ER => ∫⁻ w1, h (w1, v) ∂(Measure.pi fun _ : ι => P.PL) :=
      (hh.comp measurable_swap).lintegral_prod_right'
    exact lintegral_upd_mul P.PR j 0 hH hBR

/-! ### 5. The weight moments -/

lemma PopProb.m4_of_m8 (q : ℕ) {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {f : Ξ → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (m8 : Integrable (fun x => f x ^ (8 * (q + 1))) μ) : Integrable (fun x => f x ^ (4 * (q + 1))) μ := by
  refine ((integrable_const (1 : ℝ)).add m8).mono' (hf.pow _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hf0 x) _)]
  have e : f x ^ (8 * (q + 1)) = (f x ^ (4 * (q + 1))) ^ 2 := by rw [← pow_mul]; ring_nf
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (f x ^ (4 * (q + 1)) - 1)]

omit [MeasurableSpace EL] [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
  [MeasurableSpace ER] [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER] in
/-- `(c (U(1 + Kt))^q)² (Kt)^a ≤ c²K^a/2 · (U^{4q} + (1+K)^{4q}(1+t)^{4q+8})` for `a ≤ 4`. -/
lemma bterm_le {c U t Kc : ℝ} (q a : ℕ) (ha : a ≤ 4) (hU : 1 ≤ U) (ht : 0 ≤ t) (hK : 0 ≤ Kc) (hc : 0 ≤ c) :
    (c * (U * (1 + Kc * t)) ^ q) ^ 2 * (Kc * t) ^ a ≤
      c ^ 2 * Kc ^ a / 2 * (U ^ (4 * q) + (1 + Kc) ^ (4 * q) * (1 + t) ^ (4 * q + 8)) := by
  have h1 : 1 + Kc * t ≤ (1 + Kc) * (1 + t) := by nlinarith [mul_nonneg hK ht]
  have h2 : t ^ a ≤ (1 + t) ^ 4 :=
    (pow_le_pow_left₀ ht (by linarith) a).trans (pow_le_pow_right₀ (by linarith) ha)
  set Y := (1 + Kc) ^ (2 * q) * (1 + t) ^ (2 * q + 4)
  have hY : (1 + Kc * t) ^ (2 * q) * t ^ a ≤ Y := by
    have := pow_le_pow_left₀ (by positivity) h1 (2 * q)
    rw [mul_pow] at this
    calc (1 + Kc * t) ^ (2 * q) * t ^ a ≤ ((1 + Kc) ^ (2 * q) * (1 + t) ^ (2 * q)) * (1 + t) ^ 4 :=
          mul_le_mul this h2 (pow_nonneg ht _) (by positivity)
      _ = Y := by rw [mul_assoc, ← pow_add]
  have hY2 : Y ^ 2 = (1 + Kc) ^ (4 * q) * (1 + t) ^ (4 * q + 8) := by
    simp only [Y, mul_pow, ← pow_mul]; ring_nf
  have hU2 : (U ^ (2 * q)) ^ 2 = U ^ (4 * q) := by rw [← pow_mul]; ring_nf
  have hamgm : U ^ (2 * q) * Y ≤ (U ^ (4 * q) + Y ^ 2) / 2 := by
    nlinarith [sq_nonneg (U ^ (2 * q) - Y)]
  have e : (c * (U * (1 + Kc * t)) ^ q) ^ 2 * (Kc * t) ^ a =
      c ^ 2 * Kc ^ a * (U ^ (2 * q) * ((1 + Kc * t) ^ (2 * q) * t ^ a)) := by
    simp only [mul_pow, ← pow_mul]; ring_nf
  rw [e, ← hY2]
  have h3 := (mul_le_mul_of_nonneg_left hY (pow_nonneg (by linarith : (0:ℝ) ≤ U) (2 * q))).trans hamgm
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ c ^ 2 * Kc ^ a)
  refine h4.trans (le_of_eq ?_); ring

/-! ### 6. The variance bound at `s = 0` for arbitrary row inputs -/

/-- The constant `V₀` of `var0_le_of_lip`. -/
noncomputable def PopProb.V0ES (Q : Consts ι κ) (CL CR Cζ : ℝ) (q : ℕ) : ℝ :=
  4 * P.KCs V CL CR ^ 2 * P.MiES q * Cζ ^ 2 * P.MwAnn V Q q +
    (1 + Q.α⁻¹) * Cζ ^ 2 * (4 * P.KCs V CL CR ^ 4 * P.MiES q + 2 * P.KCs V CL CR ^ 4) *
      ((P.MwAnn V Q q + (1 + P.KCs V CL CR) ^ (4 * q) * P.MiES q) / 2)

/-- **Efron–Stein variance bound at `s = 0`**: for arbitrary laws `P_L`, `P_R` of the row inputs with
`E‖ξ‖^{4q+8} < ∞`, `Var_w(E_g ζ(x_0)) ≤ V₀/n` with `V₀` independent of `n`. -/
theorem PopProb.var0_le_of_lip [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    {CL CR : ℝ} (hCL : RowFamC1 P.FL CL) (hCR : RowFamC1 P.FR CR)
    (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    (iL : Integrable (fun ξ : EL => (1 + ‖ξ‖) ^ (4 * q + 8)) P.PL)
    (iR : Integrable (fun ς : ER => (1 + ‖ς‖) ^ (4 * q + 8)) P.PR) :
    variance (fun w : W => ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1)))
      (PW ι κ P.PL P.PR) ≤ P.V0ES V Q CL CR Cζ q / nR := by
  have := P.pL
  have := P.pR
  set γ := gaussPi (NC ι κ K + 1)
  set μW := PW ι κ P.PL P.PR
  set Xf : W × (Fin (NC ι κ K + 1) → ℝ) → Sp := fun x => (P.inst V x.1.1 x.1.2).core.X (θs 0 x.2) with hXf
  set F : W × (Fin (NC ι κ K + 1) → ℝ) → ℝ := fun x => o.Φ (Xf x) with hFdef
  set μ0 : W → ℝ := fun w => ∫ g, F (w, g) ∂γ with hμ0
  have hXc : Continuous Xf := P.continuous_Xs V 0
  have hΦc : Continuous o.Φ := continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt
  have hgc : Continuous o.gΦ := o.hgΦ.continuous
  have hFc : Continuous F := hΦc.comp hXc
  have hm4L := PopProb.m4_of_m8 q (continuous_g0sq P.FL) (fun _ => sq_nonneg _) mNL
  have hm4R := PopProb.m4_of_m8 q (continuous_g0sq P.FR) (fun _ => sq_nonneg _) mNR
  set KC := P.KCs V CL CR
  have hKC0 : 0 ≤ KC := P.KCs_nonneg V hCL
  set Mb := P.MwAnn V Q q
  set Mi := P.MiES q
  have hMi0 : 0 ≤ Mi := P.MiES_nonneg q
  have hMb0 : 0 ≤ Mb := (integral_nonneg fun w => P.Mw_nonneg V H q w).trans (P.integral_Mw_le V H q hm4L hm4R)
  set Z := (Mb + (1 + KC) ^ (4 * q) * Mi) / 2
  have hZ0 : 0 ≤ Z := by positivity
  have hn0 : 0 < nR := nR_pos Q
  set c := Cζ / nR
  have hc0 : 0 ≤ c := div_nonneg hC hn0.le
  have hs0 := Q.s_pos
  set U : W × (Fin (NC ι κ K + 1) → ℝ) → ℝ := fun x => 1 + ‖Xf x‖ / Q.s
  have hU1 : ∀ x, 1 ≤ U x := fun x => by
    have : 0 ≤ ‖Xf x‖ / Q.s := by positivity
    simp only [U]; linarith
  have hUc : Continuous U := continuous_const.add (hXc.norm.div_const _)
  have hU4 : ∫⁻ x, ENNReal.ofReal (U x ^ (4 * q)) ∂(P.PJ ι κ) ≤ ENNReal.ofReal Mb := P.lint_U_le V H q hm4L hm4R
  have hupc : ∀ r : ι ⊕ κ, Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) => (updW r x.1, x.2) := fun r =>
    ((continuous_updW r).comp continuous_fst).prodMk continuous_snd
  have htnc : ∀ r : ι ⊕ κ, Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) => tnW r x.1 := fun r =>
    (continuous_tnW r).comp continuous_fst
  -- per-row quantities
  set L : ι ⊕ κ → ℝ≥0∞ := fun r => ∫⁻ x, ENNReal.ofReal ((F x - F (updW r x.1, x.2)) ^ 2) ∂(P.PJ ι κ)
  set Ap : ι ⊕ κ → W × (Fin (NC ι κ K + 1) → ℝ) → ℝ := fun r x => ‖rowL r (o.gΦ (Xf (updW r x.1, x.2)))‖ ^ 2
  set G0 : ι ⊕ κ → W × (Fin (NC ι κ K + 1) → ℝ) → ℝ := fun r x => ‖rowL r (o.gΦ (Xf x))‖ ^ 2
  set Bt : ℕ → ι ⊕ κ → W × (Fin (NC ι κ K + 1) → ℝ) → ℝ := fun a r x =>
    (c * (U x * (1 + KC * tnW r x.1)) ^ q) ^ 2 * (KC * tnW r x.1) ^ a
  -- Step A: Jensen in `g`
  have hA : ∀ r, ∫⁻ w, ENNReal.ofReal ((μ0 w - μ0 (updW r w)) ^ 2) ∂μW ≤ L r := fun r => by
    have hm : Measurable fun x : W × (Fin (NC ι κ K + 1) → ℝ) => ENNReal.ofReal ((F x - F (updW r x.1, x.2)) ^ 2) :=
      (ENNReal.continuous_ofReal.comp ((hFc.sub (hFc.comp (hupc r))).pow 2)).measurable
    simp only [L]
    rw [lintegral_prod _ hm.aemeasurable]
    refine lintegral_mono fun w => ?_
    have hi1 : Integrable (fun g => F (w, g)) γ := P.integrable_obs_w V w o 0
    have hi2 : Integrable (fun g => F (updW r w, g)) γ := P.integrable_obs_w V (updW r w) o 0
    have e : μ0 w - μ0 (updW r w) = ∫ g, (F (w, g) - F (updW r w, g)) ∂γ := (integral_sub hi1 hi2).symm
    rw [e]
    have hD : AEStronglyMeasurable (fun g => F (w, g) - F (updW r w, g)) γ :=
      ((hFc.comp (continuous_const.prodMk continuous_id)).sub
        (hFc.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    have hJ := sq_int_le γ hD
    have eo : ∀ a : ℝ, ENNReal.ofReal (a ^ 2) = ‖a‖ₑ ^ 2 := fun a => by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp_rw [eo]; exact hJ
  -- Step B: pointwise bounds
  have hpt : ∀ r x, (F x - F (updW r x.1, x.2)) ^ 2 ≤ 2 * KC ^ 2 * (Ap r x * tnW r x.1 ^ 2) + 2 * Bt 4 r x ∧
      Ap r x ≤ 2 * G0 r x + 2 * Bt 2 r x := fun r x => by
    obtain ⟨δ, hδ, hδn⟩ := P.X0_updW V H hCL hCR r x.1 x.2
    have hX' : Xf (updW r x.1, x.2) = Xf x - embL r δ := hδ
    obtain ⟨d1, d2⟩ := obs_row_diff o Q hC q h2 (Xf x) r δ hδn
    simp only [Ap, G0, Bt, F, hX']
    constructor
    · refine d1.trans (le_of_eq ?_); simp only [U, c]; ring
    · refine d2.trans (le_of_eq ?_); simp only [U, c]; ring
  have hApc : ∀ r, Continuous (Ap r) := fun r => ((continuous_norm.comp ((rowL r).continuous.comp
    (hgc.comp (hXc.comp (hupc r))))).pow 2)
  have hG0c : ∀ r, Continuous (G0 r) := fun r => ((continuous_norm.comp ((rowL r).continuous.comp
    (hgc.comp hXc))).pow 2)
  have hBtc : ∀ a r, Continuous (Bt a r) := fun a r =>
    ((continuous_const.mul ((hUc.mul (continuous_const.add (continuous_const.mul (htnc r)))).pow q)).pow 2).mul
      ((continuous_const.mul (htnc r)).pow a)
  have hAp0 : ∀ r x, 0 ≤ Ap r x := fun r x => sq_nonneg _
  have hG00 : ∀ r x, 0 ≤ G0 r x := fun r x => sq_nonneg _
  have hBt0 : ∀ a r x, 0 ≤ Bt a r x := fun a r x => by
    have := tnW_nonneg r x.1; simp only [Bt]; positivity
  have mo : ∀ {f : W × (Fin (NC ι κ K + 1) → ℝ) → ℝ}, Continuous f →
      Measurable fun x => ENNReal.ofReal (f x) := fun hf => (ENNReal.continuous_ofReal.comp hf).measurable
  -- Step C: the `B`-terms
  have hBt : ∀ a, a ≤ 4 → ∀ r, ∫⁻ x, ENNReal.ofReal (Bt a r x) ∂(P.PJ ι κ) ≤ ENNReal.ofReal (c ^ 2 * KC ^ a * Z) := by
    intro a ha r
    have hpt' : ∀ x, Bt a r x ≤ c ^ 2 * KC ^ a / 2 * (U x ^ (4 * q) +
        (1 + KC) ^ (4 * q) * (1 + tnW r x.1) ^ (4 * q + 8)) := fun x =>
      bterm_le q a ha (hU1 x) (tnW_nonneg r x.1) hKC0 hc0
    have hc2 : 0 ≤ c ^ 2 * KC ^ a / 2 := by positivity
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt' x)).trans ?_
    simp_rw [ENNReal.ofReal_mul hc2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsplit : ∫⁻ x, ENNReal.ofReal (U x ^ (4 * q) + (1 + KC) ^ (4 * q) * (1 + tnW r x.1) ^ (4 * q + 8)) ∂(P.PJ ι κ) =
        ∫⁻ x, ENNReal.ofReal (U x ^ (4 * q)) ∂(P.PJ ι κ) +
          ENNReal.ofReal ((1 + KC) ^ (4 * q)) * ∫⁻ x, ENNReal.ofReal ((1 + tnW r x.1) ^ (4 * q + 8)) ∂(P.PJ ι κ) := by
      have e : ∀ x, ENNReal.ofReal (U x ^ (4 * q) + (1 + KC) ^ (4 * q) * (1 + tnW r x.1) ^ (4 * q + 8)) =
          ENNReal.ofReal (U x ^ (4 * q)) + ENNReal.ofReal ((1 + KC) ^ (4 * q)) *
            ENNReal.ofReal ((1 + tnW r x.1) ^ (4 * q + 8)) := fun x => by
        have := tnW_nonneg r x.1
        rw [ENNReal.ofReal_add (pow_nonneg (by linarith [hU1 x]) _) (by positivity), ENNReal.ofReal_mul (by positivity)]
      simp_rw [e]
      rw [lintegral_add_left (mo (f := fun x => U x ^ (4 * q)) (hUc.pow _)), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hsplit]
    have htn : ∫⁻ x, ENNReal.ofReal ((1 + tnW r x.1) ^ (4 * q + 8)) ∂(P.PJ ι κ) ≤ ENNReal.ofReal Mi := by
      have hm : Measurable fun w : W => ENNReal.ofReal ((1 + tnW r w) ^ (4 * q + 8)) :=
        (ENNReal.continuous_ofReal.comp ((continuous_const.add (continuous_tnW r)).pow _)).measurable
      rw [lintegral_prod (f := fun x : W × (Fin (NC ι κ K + 1) → ℝ) => ENNReal.ofReal ((1 + tnW r x.1) ^ (4 * q + 8)))
        (hm.comp measurable_fst).aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      exact P.lint_tn_le q iL iR r
    calc ENNReal.ofReal (c ^ 2 * KC ^ a / 2) * (∫⁻ x, ENNReal.ofReal (U x ^ (4 * q)) ∂(P.PJ ι κ) +
          ENNReal.ofReal ((1 + KC) ^ (4 * q)) * ∫⁻ x, ENNReal.ofReal ((1 + tnW r x.1) ^ (4 * q + 8)) ∂(P.PJ ι κ))
        ≤ ENNReal.ofReal (c ^ 2 * KC ^ a / 2) * (ENNReal.ofReal Mb + ENNReal.ofReal ((1 + KC) ^ (4 * q)) * ENNReal.ofReal Mi) := by
          gcongr
      _ = ENNReal.ofReal (c ^ 2 * KC ^ a * Z) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hMb0 (by positivity),
            ← ENNReal.ofReal_mul hc2]
          congr 1; simp only [Z]; ring
  -- Step D: the gradient terms
  set Gr : ι ⊕ κ → ℝ≥0∞ := fun r => ∫⁻ x, ENNReal.ofReal (G0 r x) ∂(P.PJ ι κ)
  have hGsum : ∑ r, Gr r ≤ ENNReal.ofReal (Cζ ^ 2 / nR * Mb) := by
    simp only [Gr]
    rw [← lintegral_finsetSum _ fun r _ => mo (hG0c r)]
    have hpt' : ∀ x, ∑ r, ENNReal.ofReal (G0 r x) ≤ ENNReal.ofReal (Cζ ^ 2 / nR * U x ^ (4 * q)) := fun x => by
      rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => hG00 r x]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [G0]
      rw [sum_norm_rowL_sq]
      have hg := pow_le_pow_left₀ (norm_nonneg _) (h1 (Xf x)) 2
      have e : (Cζ / Q.s * (1 + ‖Xf x‖ / Q.s) ^ q) ^ 2 = Cζ ^ 2 / nR * U x ^ (2 * q) := by
        rw [mul_pow, div_pow, Q.s_sq, ← pow_mul, mul_comm q 2]
      rw [e] at hg
      refine hg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hU1 x) (by omega)) (by positivity))
    refine (lintegral_mono hpt').trans ?_
    simp_rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ Cζ ^ 2 / nR)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
  have hGfin : ∀ r, Gr r ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Finset.single_le_sum (fun r _ => bot_le) (Finset.mem_univ r)).trans hGsum)
  -- Step E: per-row bound
  have hmr : ∀ r : ι ⊕ κ, (match r with
      | Sum.inl _ => ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2) ∂P.PL
      | Sum.inr _ => ∫⁻ ς, ENNReal.ofReal (‖ς‖ ^ 2) ∂P.PR) ≤ ENNReal.ofReal Mi := by
    have hiL0 : 0 ≤ ∫ ξ, (1 + ‖ξ‖) ^ (4 * q + 8) ∂P.PL := integral_nonneg fun _ => by positivity
    have hiR0 : 0 ≤ ∫ ς, (1 + ‖ς‖) ^ (4 * q + 8) ∂P.PR := integral_nonneg fun _ => by positivity
    have hp : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ (1 + t) ^ (4 * q + 8) := fun t ht =>
      (pow_le_pow_left₀ ht (by linarith) 2).trans (pow_le_pow_right₀ (by linarith) (by omega))
    intro r
    cases r with
    | inl i =>
      refine (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (hp _ (norm_nonneg ξ))).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal iL (ae_of_all _ fun _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal (show _ ≤ P.MiES q by unfold PopProb.MiES; linarith)
    | inr j =>
      refine (lintegral_mono fun ς => ENNReal.ofReal_le_ofReal (hp _ (norm_nonneg ς))).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal iR (ae_of_all _ fun _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal (show _ ≤ P.MiES q by unfold PopProb.MiES; linarith)
  set ρ : ι ⊕ κ → ℝ := fun r => 2 * KC ^ 2 * ((2 * (Gr r).toReal + 2 * (c ^ 2 * KC ^ 2 * Z)) * Mi) +
    2 * (c ^ 2 * KC ^ 4 * Z)
  have hL : ∀ r, L r ≤ ENNReal.ofReal (ρ r) := fun r => by
    -- factorisation
    have hfac : ∫⁻ x, ENNReal.ofReal (Ap r x) * ENNReal.ofReal (tnW r x.1 ^ 2) ∂(P.PJ ι κ) ≤
        (∫⁻ x, ENNReal.ofReal (Ap r x) ∂(P.PJ ι κ)) * ENNReal.ofReal Mi := by
      set a : W × (Fin (NC ι κ K + 1) → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (‖rowL r (o.gΦ (Xf y))‖ ^ 2)
      have ha : Measurable a := mo ((continuous_norm.comp ((rowL r).continuous.comp (hgc.comp hXc))).pow 2)
      have hm1 : Measurable fun x : W × (Fin (NC ι κ K + 1) → ℝ) => ENNReal.ofReal (Ap r x) * ENNReal.ofReal (tnW r x.1 ^ 2) :=
        (mo (hApc r)).mul (mo (f := fun x => tnW r x.1 ^ 2) ((htnc r).pow 2))
      rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ (mo (hApc r)).aemeasurable]
      have e1 : ∀ w : W, ∫⁻ g, ENNReal.ofReal (Ap r (w, g)) * ENNReal.ofReal (tnW r w ^ 2) ∂γ =
          (∫⁻ g, a (updW r w, g) ∂γ) * ENNReal.ofReal (tnW r w ^ 2) := fun w =>
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      refine (lintegral_congr fun w => e1 w).trans_le ?_
      have hH : Measurable fun y : W => ∫⁻ g, a (y, g) ∂γ := ha.lintegral_prod_right'
      rw [P.lint_updW_mul r hH]
      gcongr; exact hmr r
    have hApb : ∫⁻ x, ENNReal.ofReal (Ap r x) ∂(P.PJ ι κ) ≤
        ENNReal.ofReal 2 * Gr r + ENNReal.ofReal (2 * (c ^ 2 * KC ^ 2 * Z)) := by
      refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt r x).2).trans ?_
      have e : ∀ x, ENNReal.ofReal (2 * G0 r x + 2 * Bt 2 r x) =
          ENNReal.ofReal 2 * ENNReal.ofReal (G0 r x) + ENNReal.ofReal 2 * ENNReal.ofReal (Bt 2 r x) := fun x => by
        rw [ENNReal.ofReal_add (by linarith [hG00 r x]) (by linarith [hBt0 2 r x]),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two]
      simp_rw [e]
      rw [lintegral_add_left ((mo (hG0c r)).const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have := hBt 2 (by norm_num) r
      calc ENNReal.ofReal 2 * Gr r + ENNReal.ofReal 2 * ∫⁻ x, ENNReal.ofReal (Bt 2 r x) ∂(P.PJ ι κ)
          ≤ ENNReal.ofReal 2 * Gr r + ENNReal.ofReal 2 * ENNReal.ofReal (c ^ 2 * KC ^ 2 * Z) := by gcongr
        _ = _ := by rw [ENNReal.ofReal_mul zero_le_two]
    have step1 : L r ≤ ENNReal.ofReal (2 * KC ^ 2) * ∫⁻ x, ENNReal.ofReal (Ap r x) * ENNReal.ofReal (tnW r x.1 ^ 2) ∂(P.PJ ι κ) +
        ENNReal.ofReal 2 * ∫⁻ x, ENNReal.ofReal (Bt 4 r x) ∂(P.PJ ι κ) := by
      refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt r x).1).trans (le_of_eq ?_)
      have e : ∀ x, ENNReal.ofReal (2 * KC ^ 2 * (Ap r x * tnW r x.1 ^ 2) + 2 * Bt 4 r x) =
          ENNReal.ofReal (2 * KC ^ 2) * (ENNReal.ofReal (Ap r x) * ENNReal.ofReal (tnW r x.1 ^ 2)) +
            ENNReal.ofReal 2 * ENNReal.ofReal (Bt 4 r x) := fun x => by
        have := hAp0 r x; have := hBt0 4 r x
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (q := Bt 4 r x) zero_le_two,
          ENNReal.ofReal_mul (q := Ap r x * tnW r x.1 ^ 2) (by positivity : (0:ℝ) ≤ 2 * KC ^ 2),
          ENNReal.ofReal_mul (hAp0 r x)]
      simp_rw [e]
      have hmt : Measurable fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
          ENNReal.ofReal (2 * KC ^ 2) * (ENNReal.ofReal (Ap r x) * ENNReal.ofReal (tnW r x.1 ^ 2)) :=
        ((mo (hApc r)).mul (mo (f := fun x => tnW r x.1 ^ 2) ((htnc r).pow 2))).const_mul _
      rw [lintegral_add_left hmt,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine step1.trans ?_
    have hG : Gr r = ENNReal.ofReal (Gr r).toReal := (ENNReal.ofReal_toReal (hGfin r)).symm
    have hGr0 : 0 ≤ (Gr r).toReal := ENNReal.toReal_nonneg
    calc ENNReal.ofReal (2 * KC ^ 2) * ∫⁻ x, ENNReal.ofReal (Ap r x) * ENNReal.ofReal (tnW r x.1 ^ 2) ∂(P.PJ ι κ) +
          ENNReal.ofReal 2 * ∫⁻ x, ENNReal.ofReal (Bt 4 r x) ∂(P.PJ ι κ)
        ≤ ENNReal.ofReal (2 * KC ^ 2) * ((ENNReal.ofReal 2 * Gr r + ENNReal.ofReal (2 * (c ^ 2 * KC ^ 2 * Z))) *
            ENNReal.ofReal Mi) + ENNReal.ofReal 2 * ENNReal.ofReal (c ^ 2 * KC ^ 4 * Z) := by
          gcongr
          · exact hfac.trans (by gcongr)
          · exact hBt 4 le_rfl r
      _ = ENNReal.ofReal (ρ r) := by
          rw [hG, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]

  -- Step F: Efron–Stein
  have hμ0m : Measurable μ0 := (hFc.stronglyMeasurable.integral_prod_right' (ν := γ)).measurable
  have hsqw : ∀ w : W, MemLp (fun g => F (w, g)) 2 γ := fun w =>
    (memLp_two_iff_integrable_sq (hFc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).2
      ((((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt 0) (Real.sqrt (1 - 0)) o.p0).pow 2).integrable
        (((hFc.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable))
  have hMwi := P.integrable_Mw V H q hm4L hm4R
  have hμ0L2 : MemLp μ0 2 μW := by
    refine (memLp_two_iff_integrable_sq hμ0m.aestronglyMeasurable).2 ?_
    refine ((integrable_const (2 * |o.Φ 0| ^ 2)).add (hMwi.const_mul (2 * Cζ ^ 2))).mono'
      (hμ0m.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hJ := ES.sq_integral_le (hsqw w)
    have hsq := P.int_sq_obs_w V H w o hC q h1 ⟨le_rfl, zero_le_one⟩
    simp only [Pi.add_apply]
    have : (μ0 w) ^ 2 ≤ ∫ g, F (w, g) ^ 2 ∂γ := hJ
    linarith
  have hDr : ∀ r, MemLp (fun w => μ0 w - μ0 (updW r w)) 2 μW ∧
      ∫ w, (μ0 w - μ0 (updW r w)) ^ 2 ∂μW ≤ ρ r := fun r => by
    have hDm : Measurable fun w => μ0 w - μ0 (updW r w) := hμ0m.sub (hμ0m.comp (continuous_updW r).measurable)
    have hlint := (hA r).trans (hL r)
    have hint : Integrable (fun w => (μ0 w - μ0 (updW r w)) ^ 2) μW := by
      refine ⟨(hDm.pow_const 2).aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have e : ∀ w, ‖(μ0 w - μ0 (updW r w)) ^ 2‖ₑ = ENNReal.ofReal ((μ0 w - μ0 (updW r w)) ^ 2) := fun w =>
        Real.enorm_of_nonneg (sq_nonneg _)
      simp_rw [e]
      exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
    refine ⟨(memLp_two_iff_integrable_sq hDm.aestronglyMeasurable).2 hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => sq_nonneg _) (hDm.pow_const 2).aestronglyMeasurable]
    have hρ0 : 0 ≤ ρ r := by
      have := ENNReal.toReal_nonneg (a := Gr r); simp only [ρ]; positivity
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans (le_of_eq (ENNReal.toReal_ofReal hρ0))
  have hcL2 : ∀ r, MemLp (fun w => μ0 (updW r w)) 2 μW := fun r => by
    have h := hμ0L2.sub (hDr r).1
    convert h using 1
    funext w; simp
  have hES := ES.efron_stein_two P.PL P.PR μ0 (fun i w => μ0 (updW (Sum.inl i) w)) (fun j w => μ0 (updW (Sum.inr j) w))
    hμ0L2 (fun i => hcL2 (Sum.inl i)) (fun j => hcL2 (Sum.inr j))
    (fun i w t => by simp only [updW, Function.update_idem])
    (fun j w t => by simp only [updW, Function.update_idem])
  have hvar : variance μ0 μW = ES.V μW μ0 := variance_eq_integral hμ0m.aemeasurable
  rw [hvar]
  refine hES.trans ?_
  have hsumρ : (∑ i : ι, ρ (Sum.inl i)) + ∑ j : κ, ρ (Sum.inr j) ≤ P.V0ES V Q CL CR Cζ q / nR := by
    rw [← Fintype.sum_sum_type (f := ρ)]
    have hGs : ∑ r, (Gr r).toReal ≤ Cζ ^ 2 / nR * Mb := by
      rw [← ENNReal.toReal_sum fun r _ => hGfin r]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hGsum).trans (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
    have hcard : (Fintype.card (ι ⊕ κ) : ℝ) * c ^ 2 = Cζ ^ 2 * (1 + Q.α⁻¹) / nR := by
      rw [Fintype.card_sum, Nat.cast_add]
      have hp : (Fintype.card κ : ℝ) = nR / Q.α := by rw [Q.hnp]; field_simp [Q.hα.ne']
      simp only [c]; rw [hp]; field_simp
    have e : ∑ r, ρ r = 2 * KC ^ 2 * (2 * (∑ r, (Gr r).toReal) * Mi) +
        (Fintype.card (ι ⊕ κ) : ℝ) * c ^ 2 * (4 * KC ^ 4 * Z * Mi + 2 * KC ^ 4 * Z) := by
      simp only [ρ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
    rw [e, hcard]
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGs zero_le_two) hMi0)
      (by positivity : (0:ℝ) ≤ 2 * KC ^ 2)
    refine (add_le_add hb le_rfl).trans (le_of_eq ?_)
    simp only [PopProb.V0ES, KC, Mb, Mi, Z]
    field_simp
    ring
  refine le_trans ?_ hsumρ
  exact add_le_add (Finset.sum_le_sum fun i _ => (hDr (Sum.inl i)).2) (Finset.sum_le_sum fun j _ => (hDr (Sum.inr j)).2)

/-- **Unconditional annealed `lem:var` and `cor:obs-smooth` (`L²`, variance and Chebyshev tail) for general smooth
observables `ζ` in non-convex MSR actions, for arbitrary row-input laws** with `E‖ξ‖^{4q+8} < ∞`, at every `s ∈ [0, 1]`. -/
theorem PopProb.obs_var_tail_ann_lip [Nonempty ι] [Nonempty κ]
    {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    {CL CR : ℝ} (hCL : RowFamC1 P.FL CL) (hCR : RowFamC1 P.FR CR)
    (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    (iL : Integrable (fun ξ : EL => (1 + ‖ξ‖) ^ (4 * q + 8)) P.PL)
    (iR : Integrable (fun ς : ER => (1 + ‖ς‖) ^ (4 * q + 8)) P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let c0 := ∫ x, o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(P.PJ ι κ)
    let C := 2 * P.CObsL2 V Q o Cζ q + 2 * P.V0ES V Q CL CR Cζ q
    Integrable (fun x => (o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, (o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤ C / nR ∧
    variance (fun x => o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) (P.PJ ι κ) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) :=
  P.obs_L2_var_tail_ann V H hA hV o hC q h1 h2 mNL mNR hs
    (P.var0_le_of_lip V H hCL hCR o hC q h1 h2 mNL mNR iL iR)

end ES

/-! ### 7. Gradient descent with arbitrary labels and initialisations -/

section GDLip

open Fld

/-- **Unconditional annealed `lem:var` and `cor:obs-smooth` for non-convex gradient descent (`thm:nonconvex`)** with
**arbitrary** laws of the labels `y ~ P_L` and of the initial weights `w₀ ~ P_R`, given finite moments
`E|ℓ'(0;y)|^{16(q+1)}`, `E|w₀|^{16(q+1)}`, `E(1+|y|)^{4q+8}`, `E(1+|w₀|)^{4q+8}`, when `(y, z) ↦ ℓ'(z; y)` is jointly `C¹` with
`|∂_y ℓ'(z; y)| ≤ C_y` (e.g. residual losses). -/
theorem GDPop.obs_var_tail_ann_gd_lip (D : GDPop) {M : ℕ} (hM : 0 < M)
    {Cy : ℝ} (hCy : 0 ≤ Cy)
    (hlp_cd : ContDiff ℝ 1 fun q : ℝ × ℝ => D.G.lp q.1 q.2)
    (hlp_dy : ∀ y u, |deriv (fun y' => D.G.lp y' u) y| ≤ Cy)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    {Q : Consts ι κ} (H : (D.pop M).QHyps Q)
    (o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × GK M))) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s) ^ q)
    (mL : Integrable (fun y => |D.G.lp y 0| ^ (16 * (q + 1))) D.PL)
    (mR : Integrable (fun w : ℝ => |w| ^ (16 * (q + 1))) D.PR)
    (iL : Integrable (fun y : ℝ => (1 + ‖y‖) ^ (4 * q + 8)) D.PL)
    (iR : Integrable (fun w : ℝ => (1 + ‖w‖) ^ (4 * q + 8)) D.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let P := D.pop M
    let V := D.fp M
    let CL := (M : ℝ) * |D.G.η| * Cy
    let c0 := ∫ x, o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS 0 x.2)) ∂(P.PJ ι κ)
    let C := 2 * P.CObsL2 V Q o Cζ q + 2 * P.V0ES V Q CL 1 Cζ q
    Integrable (fun x => (o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, (o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    variance (fun x => o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2))) (P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  have := D.pL
  have := D.pR
  have hmNL := int_g0sqN (N := 8 * (q + 1)) (D.famL M) D.PL
    (by simpa [show 2 * (8 * (q + 1)) = 16 * (q + 1) by omega] using mL) (by positivity) le_rfl (D.norm_grL M)
  have hmNR := int_g0sqN (N := 8 * (q + 1)) (D.famR M) D.PR (h := fun w => w)
    (by simpa [show 2 * (8 * (q + 1)) = 16 * (q + 1) by omega] using mR) zero_le_one (by positivity) (D.norm_grR M)
  exact (D.pop M).obs_var_tail_ann_lip (D.fp M) H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec
    (D.rowFamC1_L M hCy hlp_cd hlp_dy) (D.rowFamC1_R M) o hC q h1 h2 hmNL hmNR iL iR hs

end GDLip

end FrozenCGMT.MSR
