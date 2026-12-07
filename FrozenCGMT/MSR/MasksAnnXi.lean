/-
**`thm:sgd` conditionally on the masks: `cor:obs-smooth`, variance part, for observables depending on the row inputs.**

`MSR/ObsVarBlockXi` with independent row inputs that are not identically distributed (`MSR/ObsVarBlockNI`): row `i` of
`L` drawn from `ν_i`, row `j` of `R` from `ν'_j`, the population problem being that of the mixtures. For SGD given the
masks, the observable may depend on the labels, the masks and the initial weights.

* **`PopProb.var0_le_block_fam_ni`**: `Var_w(E_g ζ_w(x_0)) ≤ V₀/n` under the bounded-difference conditions.
* **`MaskPop.obs_var_tail_ann_masks_fam`**: `L²`, variance and Chebyshev tail at every `s`, given the masks.
-/
import FrozenCGMT.MSR.ObsVarBlockXi
import FrozenCGMT.MSR.MasksAnn

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge FrozenCGMT.Annealed
open FrozenCGMT.Est (Consts bd)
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

section BlockFamNI

variable {ι κ K τ EL ER : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  [TopologicalSpace EL] [MeasurableSpace EL] [OpensMeasurableSpace EL] [SecondCountableTopology EL]
  [TopologicalSpace ER] [MeasurableSpace ER] [OpensMeasurableSpace ER] [SecondCountableTopology ER]
  {S : Cols K} (P : PopProb S τ EL ER) (V : KP S) (νL : ι → Measure EL) (νR : κ → Measure ER)
  [∀ i, IsProbabilityMeasure (νL i)] [∀ j, IsProbabilityMeasure (νR j)]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "W" => (ι → EL) × (κ → ER)
local notation "Zs" => (ι → EuclideanSpace ℝ K) × (κ → EuclideanSpace ℝ K)

/-- The constant `V₀` of `var0_le_block_fam_ni`. -/
noncomputable def PopProb.V0BXN (Q : Consts ι κ) (Cζ Cξ : ℝ) (q : ℕ) (GmL GmR : ℝ) : ℝ :=
  32 * P.Kb V ^ 2 * P.MiBN V q GmL GmR * Cζ ^ 2 * P.MwAnn V Q q +
    (1 + Q.α⁻¹) * (Cζ ^ 2 * (32 * P.Kb V ^ 4 * P.MiBN V q GmL GmR + 4 * P.Kb V ^ 4) +
      Cξ ^ 2 * (16 * P.Kb V ^ 2 * P.MiBN V q GmL GmR + 8 * P.Kb V ^ 2 + 2)) *
      ((P.MwAnn V Q q + (1 + P.Kb V) ^ (4 * q) * P.MiBN V q GmL GmR) / 2)

/-- **Efron–Stein over (row input, row noise) blocks for observables depending on the row inputs**: for every
`PopProb` and independent row inputs that are not identically distributed (`w_r ~ ν_r`), if replacing the input of one row changes `ζ_w(y)` and `∇ζ_w(y)` by at
most `C_ξ/n (1 + ‖y‖/√n)^q`, then `Var_w(E_g ζ_w(x_0)) ≤ V₀/n`, with `V₀` independent of `n`. -/
theorem PopProb.var0_le_block_fam_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (o : W → Frozen.Obs Sp) (hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2)
    (hgc : Continuous fun p : W × Sp => (o p.1).gΦ p.2) {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (hCξ : 0 ≤ Cξ) (q : ℕ)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (hdL : ∀ i w a y, |(o w).Φ y - (o (Function.update w.1 i a, w.2)).Φ y| ≤ Cξ / nR * (1 + ‖y‖ / Q.s) ^ q)
    (hdR : ∀ j w a y, |(o w).Φ y - (o (w.1, Function.update w.2 j a)).Φ y| ≤ Cξ / nR * (1 + ‖y‖ / Q.s) ^ q)
    (hgL : ∀ i w a y, ‖(o w).gΦ y - (o (Function.update w.1 i a, w.2)).gΦ y‖ ≤ Cξ / nR * (1 + ‖y‖ / Q.s) ^ q)
    (hgR : ∀ j w a y, ‖(o w).gΦ y - (o (w.1, Function.update w.2 j a)).gΦ y‖ ≤ Cξ / nR * (1 + ‖y‖ / Q.s) ^ q)
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) ((Measure.pi νL).prod (Measure.pi νR)))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    (hmixL : P.PL = mixM νL) (hmixR : P.PR = mixM νR)
    {GmL GmR : ℝ} (gL : ∀ i, Integrable (fun ξ => g0sq P.FL ξ ^ (2 * q + 4)) (νL i))
    (gR : ∀ j, Integrable (fun ς => g0sq P.FR ς ^ (2 * q + 4)) (νR j))
    (GLb : ∀ i, ∫ ξ, g0sq P.FL ξ ^ (2 * q + 4) ∂(νL i) ≤ GmL)
    (GRb : ∀ j, ∫ ς, g0sq P.FR ς ^ (2 * q + 4) ∂(νR j) ≤ GmR) :
    variance (fun w : W => ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1)))
      ((Measure.pi νL).prod (Measure.pi νR)) ≤ P.V0BXN V Q Cζ Cξ q GmL GmR / nR := by
  have := P.pL
  have := P.pR
  have hrow : ∀ r w y, |(o w).Φ y - (o (P.updV r w)).Φ y| ≤ Cξ / nR * (1 + ‖y‖ / Q.s) ^ q := fun r w y =>
    P.updV_cases (f := fun w w' => |(o w).Φ y - (o w').Φ y| ≤ Cξ / nR * (1 + ‖y‖ / Q.s) ^ q)
      (fun i w a => hdL i w a y) (fun j w a => hdR j w a y) r w
  have hgrow : ∀ r w y, ‖(o w).gΦ y - (o (P.updV r w)).gΦ y‖ ≤ Cξ / nR * (1 + ‖y‖ / Q.s) ^ q := fun r w y =>
    P.updV_cases (f := fun w w' => ‖(o w).gΦ y - (o w').gΦ y‖ ≤ Cξ / nR * (1 + ‖y‖ / Q.s) ^ q)
      (fun i w a => hgL i w a y) (fun j w a => hgR j w a y) r w
  set γ := gaussPi (NC ι κ K + 1)
  set μW := (Measure.pi νL).prod (Measure.pi νR)
  set μN := piN ι κ V
  set μB := μW.prod μN
  set Xf : W × Zs → Sp := fun x => P.Xt V x.1 x.2 with hXf
  set F : W × Zs → ℝ := fun x => (o x.1).Φ (Xf x) with hFdef
  set F0 : W × (Fin (NC ι κ K + 1) → ℝ) → ℝ := fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2))
    with hF0
  set μ0 : W → ℝ := fun w => ∫ g, F0 (w, g) ∂γ with hμ0
  set cB : ι ⊕ κ → W → ℝ := fun r w => ∫ z, F (P.updB r (w, z)) ∂μN with hcB
  have hXc : Continuous Xf := P.continuous_Xt V
  have hFc : Continuous F := hoc.comp (continuous_fst.prodMk hXc)
  have hF0c : Continuous F0 := hoc.comp (continuous_fst.prodMk (P.continuous_Xs V 0))
  have hμ0z : ∀ w, μ0 w = ∫ z, F (w, z) ∂μN := fun w =>
    P.integral_X0_eq V H w (hoc.comp (continuous_const.prodMk continuous_id))
  have hm4L := PopProb.m4_of_m8 q (continuous_g0sq P.FL) (fun _ => sq_nonneg _) mNL
  have hm4R := PopProb.m4_of_m8 q (continuous_g0sq P.FR) (fun _ => sq_nonneg _) mNR
  set KC := P.Kb V
  have hKC0 : 0 ≤ KC := P.Kb_nonneg V
  set Mb := P.MwAnn V Q q
  set Mi := P.MiBN V q GmL GmR
  have hMi0 : 0 ≤ Mi := P.MiBN_nonneg V νL νR q gL gR GLb GRb
  have hMb0 : 0 ≤ Mb := (integral_nonneg fun w => P.Mw_nonneg V H q w).trans (P.integrable_Mw_ni V νL νR H hmixL hmixR q hm4L hm4R).2
  set Z := (Mb + (1 + KC) ^ (4 * q) * Mi) / 2
  have hZ0 : 0 ≤ Z := by positivity
  have hn0 : 0 < nR := nR_pos Q
  set c := Cζ / nR
  have hc0 : 0 ≤ c := div_nonneg hC hn0.le
  set cξ := Cξ / nR
  have hcξ0 : 0 ≤ cξ := div_nonneg hCξ hn0.le
  have hs0 := Q.s_pos
  have hs1 := Q.s_one
  set U : W × Zs → ℝ := fun x => 1 + ‖Xf x‖ / Q.s
  have hU1 : ∀ x, 1 ≤ U x := fun x => by
    have : 0 ≤ ‖Xf x‖ / Q.s := by positivity
    simp only [U]; linarith
  have hUc : Continuous U := continuous_const.add (hXc.norm.div_const _)
  have hU4 : ∫⁻ x, ENNReal.ofReal (U x ^ (4 * q)) ∂μB ≤ ENNReal.ofReal Mb := by
    have hm : Measurable fun y : Sp => ENNReal.ofReal ((1 + ‖y‖ / Q.s) ^ (4 * q)) :=
      (ENNReal.continuous_ofReal.comp ((continuous_const.add (continuous_norm.div_const _)).pow _)).measurable
    have e := P.lintegral_PJ_eq_ni V νL νR H hm
    refine le_of_eq_of_le ?_ (P.lint_U_le_ni V νL νR H q hm4L hm4R hmixL hmixR)
    rw [e]
  have hupc : ∀ r : ι ⊕ κ, Continuous fun x : W × Zs => P.updB r x := P.continuous_updB
  have htnc : ∀ r : ι ⊕ κ, Continuous fun x : W × Zs => P.Tb r x := fun r => by
    cases r with
    | inl i =>
      exact (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).norm.add
        (P.FL.continuous_gr0.comp ((continuous_apply i).comp (continuous_fst.comp continuous_fst))).norm).add
          continuous_const
    | inr j =>
      exact (((continuous_apply j).comp (continuous_snd.comp continuous_snd)).norm.add
        (P.FR.continuous_gr0.comp ((continuous_apply j).comp (continuous_snd.comp continuous_fst))).norm).add
          continuous_const
  have hTb0 : ∀ (r : ι ⊕ κ) (x : W × Zs), 0 ≤ P.Tb r x := fun r x => P.Tb_nonneg r x
  have mo : ∀ {f : W × Zs → ℝ}, Continuous f → Measurable fun x => ENNReal.ofReal (f x) := fun hf =>
    (ENNReal.continuous_ofReal.comp hf).measurable
  -- integrability in the noise
  have hiz : ∀ w, Integrable (fun z => F (w, z)) μN := fun w =>
    P.integrable_obs_Xt V (o w) hC q (h1 w) w continuous_id (fun _ _ => le_rfl)
  have hizr : ∀ r w, Integrable (fun z => F (P.updB r (w, z))) μN := fun r w =>
    P.integrable_obs_Xt V (o (P.updV r w)) hC q (h1 _) (P.updV r w) (continuous_updZ r)
      (fun z r' => norm_zrow_updZ_le r z r')
  -- Step A: Jensen in `z`
  set L0 : ι ⊕ κ → ℝ≥0∞ := fun r => ∫⁻ x, ENNReal.ofReal ((F x - F (P.updB r x)) ^ 2) ∂μB
  have hA : ∀ r, ∫⁻ w, ENNReal.ofReal ((μ0 w - cB r w) ^ 2) ∂μW ≤ L0 r := fun r => by
    have hm : Measurable fun x : W × Zs => ENNReal.ofReal ((F x - F (P.updB r x)) ^ 2) :=
      (ENNReal.continuous_ofReal.comp ((hFc.sub (hFc.comp (hupc r))).pow 2)).measurable
    simp only [L0, μB]
    rw [lintegral_prod _ hm.aemeasurable]
    refine lintegral_mono fun w => ?_
    have e : μ0 w - cB r w = ∫ z, (F (w, z) - F (P.updB r (w, z))) ∂μN := by
      rw [hμ0z w, integral_sub (hiz w) (hizr r w)]
    rw [e]
    have hD : AEStronglyMeasurable (fun z => F (w, z) - F (P.updB r (w, z))) μN :=
      ((hFc.comp (continuous_const.prodMk continuous_id)).sub
        (hFc.comp ((hupc r).comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
    have hJ := sq_int_le μN hD
    have eo : ∀ a : ℝ, ENNReal.ofReal (a ^ 2) = ‖a‖ₑ ^ 2 := fun a => by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp_rw [eo]; exact hJ
  -- the terms
  set Aw : ι ⊕ κ → W × Zs → ℝ := fun r x => ‖rowL r ((o x.1).gΦ (Xf (P.updB r x)))‖ ^ 2
  set Au : ι ⊕ κ → W × Zs → ℝ := fun r x => ‖rowL r ((o (P.updB r x).1).gΦ (Xf (P.updB r x)))‖ ^ 2
  set G0 : ι ⊕ κ → W × Zs → ℝ := fun r x => ‖rowL r ((o x.1).gΦ (Xf x))‖ ^ 2
  set Bg : ℕ → ι ⊕ κ → W × Zs → ℝ := fun a r x =>
    (c * (U x * (1 + KC * P.Tb r x)) ^ q) ^ 2 * (KC * P.Tb r x) ^ a
  set Bh : ℕ → ι ⊕ κ → W × Zs → ℝ := fun a r x =>
    (cξ * (U x * (1 + KC * P.Tb r x)) ^ q) ^ 2 * P.Tb r x ^ a
  have hAwc : ∀ r, Continuous (Aw r) := fun r => ((continuous_norm.comp ((rowL r).continuous.comp
    (hgc.comp (continuous_fst.prodMk (hXc.comp (hupc r)))))).pow 2)
  have hAuc : ∀ r, Continuous (Au r) := fun r => ((continuous_norm.comp ((rowL r).continuous.comp
    (hgc.comp ((continuous_fst.comp (hupc r)).prodMk (hXc.comp (hupc r)))))).pow 2)
  have hG0c : ∀ r, Continuous (G0 r) := fun r => ((continuous_norm.comp ((rowL r).continuous.comp
    (hgc.comp (continuous_fst.prodMk hXc)))).pow 2)
  have hBgc : ∀ a r, Continuous (Bg a r) := fun a r =>
    ((continuous_const.mul ((hUc.mul (continuous_const.add (continuous_const.mul (htnc r)))).pow q)).pow 2).mul
      ((continuous_const.mul (htnc r)).pow a)
  have hBhc : ∀ a r, Continuous (Bh a r) := fun a r =>
    ((continuous_const.mul ((hUc.mul (continuous_const.add (continuous_const.mul (htnc r)))).pow q)).pow 2).mul
      ((htnc r).pow a)
  have hAw0 : ∀ r x, 0 ≤ Aw r x := fun r x => sq_nonneg _
  have hAu0 : ∀ r x, 0 ≤ Au r x := fun r x => sq_nonneg _
  have hG00 : ∀ r x, 0 ≤ G0 r x := fun r x => sq_nonneg _
  have hBg0 : ∀ a r x, 0 ≤ Bg a r x := fun a r x => by have := hTb0 r x; simp only [Bg]; positivity
  have hBh0 : ∀ a r x, 0 ≤ Bh a r x := fun a r x => by have := hTb0 r x; simp only [Bh]; positivity
  -- block moments and the `B`-terms
  have hTm : ∀ r, ∫⁻ x, ENNReal.ofReal ((1 + P.Tb r x) ^ (4 * q + 8)) ∂μB ≤ ENNReal.ofReal Mi := fun r => by
    have h := P.lint_Tb_le_ni V νL νR H q gL gR GLb GRb r (h := fun _ => 1) measurable_const
      (φ := fun t => (1 + t) ^ (4 * q + 8)) (by fun_prop) (fun t _ => le_rfl)
    simp only [one_mul, lintegral_const, measure_univ] at h
    simpa using h
  have hBg : ∀ a, a ≤ 4 → ∀ r, ∫⁻ x, ENNReal.ofReal (Bg a r x) ∂μB ≤ ENNReal.ofReal (c ^ 2 * KC ^ a * Z) :=
    fun a ha r => (lint_bterm hU1 (hTb0 r) hUc.measurable (htnc r).measurable q hMb0 hMi0 hKC0 hc0 hU4 (hTm r)
      a ha).1
  have hBh : ∀ a, a ≤ 4 → ∀ r, ∫⁻ x, ENNReal.ofReal (Bh a r x) ∂μB ≤ ENNReal.ofReal (cξ ^ 2 * Z) :=
    fun a ha r => (lint_bterm hU1 (hTb0 r) hUc.measurable (htnc r).measurable q hMb0 hMi0 hKC0 hcξ0 hU4 (hTm r)
      a ha).2
  -- pointwise bounds
  have hpt : ∀ r x, (F x - F (P.updB r x)) ^ 2 ≤ 4 * KC ^ 2 * (Aw r x * P.Tb r x ^ 2) + 4 * Bg 4 r x +
      2 * Bh 0 r x ∧ Aw r x ≤ 2 * G0 r x + 2 * Bg 2 r x ∧
      Aw r x * P.Tb r x ^ 2 ≤ 2 * (Au r x * P.Tb r x ^ 2) + 2 * Bh 2 r x ∧
      Au r x ≤ 2 * Aw r x + 2 * Bh 0 r x := fun r x => by
    obtain ⟨δ, hδ, hδn⟩ := P.Xt_updB V r x
    have hX' : Xf (P.updB r x) = Xf x - embL r δ := hδ
    obtain ⟨d1, d2⟩ := obs_row_diff (o x.1) Q hC q (h2 x.1) (Xf x) r δ hδn
    -- the size of the updated point
    have hY : 1 + ‖Xf (P.updB r x)‖ / Q.s ≤ U x * (1 + KC * P.Tb r x) := by
      rw [hX']
      have hn : ‖Xf x - embL r δ‖ ≤ ‖Xf x‖ + KC * P.Tb r x := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_embL]; linarith
      have hd : 0 ≤ KC * P.Tb r x := mul_nonneg hKC0 (hTb0 r x)
      have h3 : ‖Xf x - embL r δ‖ / Q.s ≤ ‖Xf x‖ / Q.s + KC * P.Tb r x := by
        rw [div_le_iff₀ hs0, add_mul, div_mul_cancel₀ _ hs0.ne']
        nlinarith [le_mul_of_one_le_right hd hs1]
      have h4 : 0 ≤ ‖Xf x‖ / Q.s * (KC * P.Tb r x) := by positivity
      simp only [U]; nlinarith
    have hYq : (cξ * (1 + ‖Xf (P.updB r x)‖ / Q.s) ^ q) ^ 2 ≤ Bh 0 r x := by
      simp only [Bh, pow_zero, mul_one]
      have : 0 ≤ 1 + ‖Xf (P.updB r x)‖ / Q.s := by positivity
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this hY q) hcξ0) 2
    -- the bounded differences at the updated point
    have hΦd : (F1' : ℝ) → F1' = (o x.1).Φ (Xf (P.updB r x)) →
        (F1' - F (P.updB r x)) ^ 2 ≤ Bh 0 r x := fun F1' e => by
      rw [e]
      have h := hrow r x.1 (Xf (P.updB r x))
      have h' : |(o x.1).Φ (Xf (P.updB r x)) - F (P.updB r x)| ≤ cξ * (1 + ‖Xf (P.updB r x)‖ / Q.s) ^ q := h
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h' 2
      rw [sq_abs] at h2
      exact h2.trans hYq
    have hgd : ‖rowL r ((o x.1).gΦ (Xf (P.updB r x))) - rowL r ((o (P.updB r x).1).gΦ (Xf (P.updB r x)))‖ ^ 2 ≤
        Bh 0 r x := by
      rw [← map_sub]
      refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_rowL_le r _).trans (hgrow r x.1 _)) 2).trans hYq
    have sq2 : ∀ a b : ℝ, a ^ 2 ≤ 2 * b ^ 2 + 2 * (a - b) ^ 2 := fun a b => by nlinarith [sq_nonneg (a - 2 * b)]
    have hnorm2 : ∀ u v : EK, ‖u‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖u - v‖ ^ 2 := fun u v => by
      have h1 : ‖u‖ ≤ ‖v‖ + ‖u - v‖ := by simpa using norm_add_le v (u - v)
      have h0 := norm_nonneg (u - v)
      have hu := norm_nonneg u
      nlinarith [sq_nonneg (‖v‖ - ‖u - v‖), norm_nonneg v]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e1 : (F x - (o x.1).Φ (Xf (P.updB r x))) ^ 2 ≤ 2 * KC ^ 2 * (Aw r x * P.Tb r x ^ 2) + 2 * Bg 4 r x := by
        simp only [Aw, Bg, F, hX']
        refine d1.trans (le_of_eq ?_); simp only [U, c]; ring
      have e2 := hΦd _ rfl
      have : (F x - F (P.updB r x)) ^ 2 ≤ 2 * (F x - (o x.1).Φ (Xf (P.updB r x))) ^ 2 +
          2 * ((o x.1).Φ (Xf (P.updB r x)) - F (P.updB r x)) ^ 2 := by
        nlinarith [sq_nonneg ((F x - (o x.1).Φ (Xf (P.updB r x))) - ((o x.1).Φ (Xf (P.updB r x)) - F (P.updB r x)))]
      linarith
    · simp only [Aw, G0, Bg, hX']
      refine d2.trans (le_of_eq ?_); simp only [U, c]; ring
    · have h := hnorm2 (rowL r ((o x.1).gΦ (Xf (P.updB r x)))) (rowL r ((o (P.updB r x).1).gΦ (Xf (P.updB r x))))
      have hT2 : 0 ≤ P.Tb r x ^ 2 := sq_nonneg _
      have h3 : Aw r x ≤ 2 * Au r x + 2 * Bh 0 r x := by simp only [Aw, Au]; linarith
      have e : Bh 2 r x = Bh 0 r x * P.Tb r x ^ 2 := by simp only [Bh]; ring
      rw [e]; nlinarith [mul_le_mul_of_nonneg_right h3 hT2]
    · have h := hnorm2 (rowL r ((o (P.updB r x).1).gΦ (Xf (P.updB r x)))) (rowL r ((o x.1).gΦ (Xf (P.updB r x))))
      rw [norm_sub_rev] at h
      simp only [Aw, Au]; linarith
  -- Step D: the gradient terms
  set Gr : ι ⊕ κ → ℝ≥0∞ := fun r => ∫⁻ x, ENNReal.ofReal (G0 r x) ∂μB
  have hGsum : ∑ r, Gr r ≤ ENNReal.ofReal (Cζ ^ 2 / nR * Mb) := by
    simp only [Gr]
    rw [← lintegral_finsetSum _ fun r _ => mo (hG0c r)]
    have hpt' : ∀ x, ∑ r, ENNReal.ofReal (G0 r x) ≤ ENNReal.ofReal (Cζ ^ 2 / nR * U x ^ (4 * q)) := fun x => by
      rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => hG00 r x]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [G0]
      rw [sum_norm_rowL_sq]
      have hg := pow_le_pow_left₀ (norm_nonneg _) (h1 x.1 (Xf x)) 2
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
  set β2 := c ^ 2 * KC ^ 2 * Z
  set β4 := c ^ 2 * KC ^ 4 * Z
  set η := cξ ^ 2 * Z
  have hβ2 : 0 ≤ β2 := by positivity
  have hβ4 : 0 ≤ β4 := by positivity
  have hη : 0 ≤ η := by positivity
  set A1 : ι ⊕ κ → ℝ := fun r => 2 * (2 * (Gr r).toReal + 2 * β2) + 2 * η
  set ρ : ι ⊕ κ → ℝ := fun r => 2 * (2 * KC ^ 2 * (2 * (A1 r * Mi) + 2 * η) + 2 * β4) + 2 * η
  have hL : ∀ r, L0 r ≤ ENNReal.ofReal (ρ r) := fun r => by
    have hGr0 : 0 ≤ (Gr r).toReal := ENNReal.toReal_nonneg
    have hGr : Gr r ≤ ENNReal.ofReal (Gr r).toReal := le_of_eq (ENNReal.ofReal_toReal (hGfin r)).symm
    have hA10 : 0 ≤ A1 r := by simp only [A1]; positivity
    -- `∫ Aw ≤ 2 Gr + 2 β₂`
    have iAw : ∫⁻ x, ENNReal.ofReal (Aw r x) ∂μB ≤ ENNReal.ofReal (2 * (Gr r).toReal + 2 * β2) :=
      lint_lin (hG0c r).measurable (hG00 r) (hBg0 2 r) zero_le_two zero_le_two hGr0 hβ2
        (fun x => (hpt r x).2.1) hGr (hBg 2 (by norm_num) r)
    -- `∫ Au ≤ A1`
    have iAu : ∫⁻ x, ENNReal.ofReal (Au r x) ∂μB ≤ ENNReal.ofReal (A1 r) :=
      lint_lin (hAwc r).measurable (hAw0 r) (hBh0 0 r) zero_le_two zero_le_two (by positivity) hη
        (fun x => (hpt r x).2.2.2) iAw (hBh 0 (by norm_num) r)
    -- factorisation: `∫ Au T² ≤ A1 Mi`
    have iAuT : ∫⁻ x, ENNReal.ofReal (Au r x * P.Tb r x ^ 2) ∂μB ≤ ENNReal.ofReal (A1 r * Mi) := by
      set a : W × Zs → ℝ≥0∞ := fun y => ENNReal.ofReal (‖rowL r ((o y.1).gΦ (Xf y))‖ ^ 2)
      have ha : Measurable a := mo ((continuous_norm.comp ((rowL r).continuous.comp
        (hgc.comp (continuous_fst.prodMk hXc)))).pow 2)
      have hφle : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ (1 + t) ^ (4 * q + 8) := fun t ht =>
        (pow_le_pow_left₀ ht (by linarith) 2).trans (pow_le_pow_right₀ (by linarith) (by omega))
      have h := P.lint_Tb_le_ni V νL νR H q gL gR GLb GRb r ha (φ := fun t => t ^ 2) (continuous_pow 2) hφle
      have e : ∀ x, ENNReal.ofReal (Au r x * P.Tb r x ^ 2) = a (P.updB r x) * ENNReal.ofReal (P.Tb r x ^ 2) :=
        fun x => ENNReal.ofReal_mul (hAu0 r x)
      simp_rw [e]
      refine h.trans ?_
      rw [ENNReal.ofReal_mul hA10]
      exact mul_le_mul_of_nonneg_right iAu bot_le
    -- `∫ Aw T² ≤ 2 A1 Mi + 2 η`
    have iAwT : ∫⁻ x, ENNReal.ofReal (Aw r x * P.Tb r x ^ 2) ∂μB ≤ ENNReal.ofReal (2 * (A1 r * Mi) + 2 * η) :=
      lint_lin ((hAuc r).mul ((htnc r).pow 2)).measurable (fun x => mul_nonneg (hAu0 r x) (sq_nonneg _))
        (hBh0 2 r) zero_le_two zero_le_two (by positivity) hη (fun x => (hpt r x).2.2.1) iAuT (hBh 2 (by norm_num) r)
    -- `L₁ ≤ 2KC²(...) + 2β₄`, then `L₀ ≤ 2 L₁ + 2η`
    have iL1 : ∫⁻ x, ENNReal.ofReal (2 * KC ^ 2 * (Aw r x * P.Tb r x ^ 2) + 2 * Bg 4 r x) ∂μB ≤
        ENNReal.ofReal (2 * KC ^ 2 * (2 * (A1 r * Mi) + 2 * η) + 2 * β4) :=
      lint_lin ((hAwc r).mul ((htnc r).pow 2)).measurable (fun x => mul_nonneg (hAw0 r x) (sq_nonneg _))
        (hBg0 4 r) (by positivity) zero_le_two (by positivity) hβ4 (fun x => le_rfl) iAwT (hBg 4 le_rfl r)
    refine lint_lin (((((hAwc r).mul ((htnc r).pow 2)).const_mul _).add ((hBgc 4 r).const_mul _))).measurable
      (fun x => add_nonneg (mul_nonneg (by positivity) (mul_nonneg (hAw0 r x) (sq_nonneg _)))
        (mul_nonneg zero_le_two (hBg0 4 r x))) (hBh0 0 r) zero_le_two zero_le_two
      (by positivity) hη (fun x => ?_) iL1 (hBh 0 (by norm_num) r)
    have := (hpt r x).1
    show (F x - F (P.updB r x)) ^ 2 ≤ 2 * (2 * KC ^ 2 * (Aw r x * P.Tb r x ^ 2) + 2 * Bg 4 r x) + 2 * Bh 0 r x
    linarith
  -- Step F: Efron–Stein
  have hμ0m : Measurable μ0 := (hF0c.stronglyMeasurable.integral_prod_right' (ν := γ)).measurable
  have hcBm : ∀ r, Measurable (cB r) := fun r =>
    ((hFc.comp (hupc r)).stronglyMeasurable.integral_prod_right' (ν := μN)).measurable
  have hsqw : ∀ w : W, MemLp (fun g => F0 (w, g)) 2 γ := fun w =>
    (memLp_two_iff_integrable_sq (hF0c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).2
      ((((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt 0) (Real.sqrt (1 - 0)) (o w).p0).pow 2).integrable
        (((hF0c.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable))
  have hMwi := (P.integrable_Mw_ni V νL νR H hmixL hmixR q hm4L hm4R).1
  have hμ0L2 : MemLp μ0 2 μW := by
    refine (memLp_two_iff_integrable_sq hμ0m.aestronglyMeasurable).2 ?_
    refine ((h00.const_mul 2).add (hMwi.const_mul (2 * Cζ ^ 2))).mono'
      (hμ0m.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hJ := ES.sq_integral_le (hsqw w)
    have hsq := P.int_sq_obs_w V H w (o w) hC q (h1 w) ⟨le_rfl, zero_le_one⟩
    simp only [sq_abs] at hsq
    have : (μ0 w) ^ 2 ≤ ∫ g, F0 (w, g) ^ 2 ∂γ := hJ
    show μ0 w ^ 2 ≤ 2 * (o w).Φ 0 ^ 2 + 2 * Cζ ^ 2 * P.Mw V q w
    linarith
  have hDr : ∀ r, MemLp (fun w => μ0 w - cB r w) 2 μW ∧
      ∫ w, (μ0 w - cB r w) ^ 2 ∂μW ≤ ρ r := fun r => by
    have hDm : Measurable fun w => μ0 w - cB r w := hμ0m.sub (hcBm r)
    have hlint := (hA r).trans (hL r)
    have hint : Integrable (fun w => (μ0 w - cB r w) ^ 2) μW := by
      refine ⟨(hDm.pow_const 2).aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have e : ∀ w, ‖(μ0 w - cB r w) ^ 2‖ₑ = ENNReal.ofReal ((μ0 w - cB r w) ^ 2) := fun w =>
        Real.enorm_of_nonneg (sq_nonneg _)
      simp_rw [e]
      exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
    refine ⟨(memLp_two_iff_integrable_sq hDm.aestronglyMeasurable).2 hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => sq_nonneg _) (hDm.pow_const 2).aestronglyMeasurable]
    have hρ0 : 0 ≤ ρ r := by
      have := ENNReal.toReal_nonneg (a := Gr r); simp only [ρ, A1]; positivity
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans (le_of_eq (ENNReal.toReal_ofReal hρ0))
  have hcL2 : ∀ r, MemLp (cB r) 2 μW := fun r => by
    have h := hμ0L2.sub (hDr r).1
    convert h using 1
    funext w; simp
  have hES := ES.efron_stein_two_ni νL νR μ0 (fun i w => cB (Sum.inl i) w) (fun j w => cB (Sum.inr j) w)
    hμ0L2 (fun i => hcL2 (Sum.inl i)) (fun j => hcL2 (Sum.inr j))
    (fun i w t => by simp only [cB, F, PopProb.updB, PopProb.updV, Function.update_idem])
    (fun j w t => by simp only [cB, F, PopProb.updB, PopProb.updV, Function.update_idem])
  have hvar : variance μ0 μW = ES.V μW μ0 := variance_eq_integral hμ0m.aemeasurable
  rw [hvar]
  refine hES.trans ?_
  have hsumρ : (∑ i : ι, ρ (Sum.inl i)) + ∑ j : κ, ρ (Sum.inr j) ≤ P.V0BXN V Q Cζ Cξ q GmL GmR / nR := by
    rw [← Fintype.sum_sum_type (f := ρ)]
    have hGs : ∑ r, (Gr r).toReal ≤ Cζ ^ 2 / nR * Mb := by
      rw [← ENNReal.toReal_sum fun r _ => hGfin r]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hGsum).trans (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
    have hp : (Fintype.card κ : ℝ) = nR / Q.α := by rw [Q.hnp]; field_simp [Q.hα.ne']
    have hcard : (Fintype.card (ι ⊕ κ) : ℝ) * c ^ 2 = Cζ ^ 2 * (1 + Q.α⁻¹) / nR := by
      rw [Fintype.card_sum, Nat.cast_add]
      simp only [c]; rw [hp]; field_simp
    have hcardξ : (Fintype.card (ι ⊕ κ) : ℝ) * cξ ^ 2 = Cξ ^ 2 * (1 + Q.α⁻¹) / nR := by
      rw [Fintype.card_sum, Nat.cast_add]
      simp only [cξ]; rw [hp]; field_simp
    have e : ∑ r, ρ r = 32 * KC ^ 2 * Mi * (∑ r, (Gr r).toReal) +
        ((Fintype.card (ι ⊕ κ) : ℝ) * c ^ 2) * (32 * KC ^ 4 * Mi * Z + 4 * KC ^ 4 * Z) +
        ((Fintype.card (ι ⊕ κ) : ℝ) * cξ ^ 2) * (16 * KC ^ 2 * Mi * Z + 8 * KC ^ 2 * Z + 2 * Z) := by
      simp only [ρ, A1, β2, β4, η, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [e, hcard, hcardξ]
    have hb := mul_le_mul_of_nonneg_left hGs (by positivity : (0:ℝ) ≤ 32 * KC ^ 2 * Mi)
    refine (add_le_add (add_le_add hb le_rfl) le_rfl).trans (le_of_eq ?_)
    simp only [PopProb.V0BXN, KC, Mb, Mi, Z]
    field_simp
    ring
  refine le_trans ?_ hsumρ
  exact add_le_add (Finset.sum_le_sum fun i _ => (hDr (Sum.inl i)).2) (Finset.sum_le_sum fun j _ => (hDr (Sum.inr j)).2)

end BlockFamNI

namespace MaskPop

variable {M : ℕ} (D : MaskPop) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **Annealed `cor:obs-smooth` for SGD conditionally on arbitrary fixed masks (`thm:sgd`), for observables depending on
the labels, the masks and the initial weights**, under the bounded-difference conditions in each row's input. The row
inputs are `(y_i, s_i)` and `(w_{0,j}, c_j)` with `y_i ~ μ_y`, `w_{0,j} ~ μ_w` i.i.d. and the patterns `s`, `c` fixed;
the fixed point is that of the empirical pattern laws. For every `s ∈ [0, 1]`: the `L²` bound, the variance bound and the
Chebyshev tail, with a constant `C` that does not depend on `n` (only on the fixed point and the moments of `μ_y`,
`μ_w`). -/
theorem obs_var_tail_ann_masks_fam (hM : 0 < M) [Nonempty ι] [Nonempty κ] (sL : ι → Pat M) (sR : κ → Pat M)
    {Q : Consts ι κ} (H : (D.sgd (emp sL) (emp sR)).pop.QHyps Q)
    (o : (ι → Inp M) × (κ → Inp M) → Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × SK M)))
    (hoc : Continuous fun p : ((ι → Inp M) × (κ → Inp M)) × EuclideanSpace ℝ ((ι ⊕ κ) × SK M) => (o p.1).Φ p.2)
    (hgc : Continuous fun p : ((ι → Inp M) × (κ → Inp M)) × EuclideanSpace ℝ ((ι ⊕ κ) × SK M) => (o p.1).gΦ p.2)
    {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (hCξ : 0 ≤ Cξ) (q : ℕ)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s) ^ q)
    (hdL : ∀ i w a y, |(o w).Φ y - (o (Function.update w.1 i a, w.2)).Φ y| ≤
      Cξ / (Fintype.card ι : ℝ) * (1 + ‖y‖ / Q.s) ^ q)
    (hdR : ∀ j w a y, |(o w).Φ y - (o (w.1, Function.update w.2 j a)).Φ y| ≤
      Cξ / (Fintype.card ι : ℝ) * (1 + ‖y‖ / Q.s) ^ q)
    (hgL : ∀ i w a y, ‖(o w).gΦ y - (o (Function.update w.1 i a, w.2)).gΦ y‖ ≤
      Cξ / (Fintype.card ι : ℝ) * (1 + ‖y‖ / Q.s) ^ q)
    (hgR : ∀ j w a y, ‖(o w).gΦ y - (o (w.1, Function.update w.2 j a)).gΦ y‖ ≤
      Cξ / (Fintype.card ι : ℝ) * (1 + ‖y‖ / Q.s) ^ q)
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) ((Measure.pi fun i => D.μy.prod (Measure.dirac (sL i))).prod
      (Measure.pi fun j => D.μw.prod (Measure.dirac (sR j)))))
    (mL : Integrable (fun y => |D.G.lp y 0| ^ (16 * (q + 1))) D.μy)
    (mR : Integrable (fun w => |w| ^ (16 * (q + 1))) D.μw)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let E := D.sgd (emp sL) (emp sR)
    let P := E.pop
    let V := P.fp
    let μ := ((Measure.pi fun i => D.μy.prod (Measure.dirac (sL i))).prod
      (Measure.pi fun j => D.μw.prod (Measure.dirac (sR j)))).prod (gaussPi (NC ι κ (SK M) + 1))
    ∃ C : ℝ,
    let c0 := ∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS 0 x.2)) ∂μ
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2) μ ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2 ∂μ ≤ C / (Fintype.card ι : ℝ) ∧
    variance (fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2))) μ ≤ C / (Fintype.card ι : ℝ) ∧
    ∀ t : ℝ, 0 < t →
      μ {x | t / Q.s ≤ |(o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  intro E P V μ
  set νL : ι → Measure (Inp M) := fun i => D.μy.prod (Measure.dirac (sL i))
  set νR : κ → Measure (Inp M) := fun j => D.μw.prod (Measure.dirac (sR j))
  have hmixL : P.PL = mixM νL := prod_mixM D.μy _
  have hmixR : P.PR = mixM νR := prod_mixM D.μw _
  have := E.pL
  have := E.pR
  have := P.pL
  have := P.pR
  have hcm := E.cm_nonneg
  set aL : ℝ := 3 * (M : ℝ) * E.cm
  set bL : ℝ := (M : ℝ)
  set aR : ℝ := 1
  set bR : ℝ := (M : ℝ) + 3 * (M : ℝ) * (E.cm * |E.G.rp 0|)
  have haL : 0 ≤ aL := by positivity
  have hbL : 0 ≤ bL := by positivity
  have haR : 0 ≤ aR := zero_le_one
  have hbR : 0 ≤ bR := by positivity
  have hleL : ∀ x, ‖(P.FL.R x).gr 0‖ ≤ aL * |E.G.lp x.1 0| + bL := E.norm_grL
  have hleR : ∀ x, ‖(P.FR.R x).gr 0‖ ≤ aR * |x.1| + bR := E.norm_grR
  have hlpc : Continuous fun y : ℝ => D.G.lp y 0 := D.hl0.comp (continuous_id.prodMk continuous_const)
  -- moments on `μ_y`, `μ_w`
  have iyL : ∀ m, m ≤ 16 * (q + 1) → Integrable (fun y => (aL * |D.G.lp y 0| + bL) ^ m) D.μy := fun m hm =>
    integrable_affine_pow hlpc.aestronglyMeasurable haL hbL hm mL
  have iwR : ∀ m, m ≤ 16 * (q + 1) → Integrable (fun w : ℝ => (aR * |w| + bR) ^ m) D.μw := fun m hm =>
    integrable_affine_pow continuous_id.aestronglyMeasurable haR hbR hm mR
  -- moments of the conditional row laws: they depend on the row only through the label/weight
  have rowL : ∀ m, m ≤ 16 * (q + 1) → ∀ i, Integrable (fun x : Inp M => (aL * |E.G.lp x.1 0| + bL) ^ m) (νL i) ∧
      ∫ x : Inp M, (aL * |E.G.lp x.1 0| + bL) ^ m ∂(νL i) = ∫ y, (aL * |D.G.lp y 0| + bL) ^ m ∂D.μy :=
    fun m hm i => int_comp_eval_fst D.μy (Measure.dirac (sL i)) (iyL m hm)
  have rowR : ∀ m, m ≤ 16 * (q + 1) → ∀ j, Integrable (fun x : Inp M => (aR * |x.1| + bR) ^ m) (νR j) ∧
      ∫ x : Inp M, (aR * |x.1| + bR) ^ m ∂(νR j) = ∫ w, (aR * |w| + bR) ^ m ∂D.μw :=
    fun m hm j => int_comp_eval_fst D.μw (Measure.dirac (sR j)) (iwR m hm)
  have gLk : ∀ k, 2 * k ≤ 16 * (q + 1) → ∀ i, Integrable (fun x => g0sq P.FL x ^ k) (νL i) ∧
      ∫ x, g0sq P.FL x ^ k ∂(νL i) ≤ ∫ y, (aL * |D.G.lp y 0| + bL) ^ (2 * k) ∂D.μy := fun k hk i => by
    obtain ⟨a, b⟩ := row_g0sq_le P.FL (νL i) haL hbL hleL k (rowL _ hk i).1
    exact ⟨a, b.trans (le_of_eq (rowL _ hk i).2)⟩
  have gRk : ∀ k, 2 * k ≤ 16 * (q + 1) → ∀ j, Integrable (fun x => g0sq P.FR x ^ k) (νR j) ∧
      ∫ x, g0sq P.FR x ^ k ∂(νR j) ≤ ∫ w, (aR * |w| + bR) ^ (2 * k) ∂D.μw := fun k hk j => by
    obtain ⟨a, b⟩ := row_g0sq_le P.FR (νR j) haR hbR hleR k (rowR _ hk j).1
    exact ⟨a, b.trans (le_of_eq (rowR _ hk j).2)⟩
  -- mixture moments
  have mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL :=
    int_g0sqN P.FL P.PL (h := fun x : Inp M => E.G.lp x.1 0) (N := 8 * (q + 1))
      (by rw [show 2 * (8 * (q + 1)) = 16 * (q + 1) by ring]; exact mL.comp_fst (emp sL))
      haL hbL hleL
  have mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR :=
    int_g0sqN P.FR P.PR (h := fun x : Inp M => x.1) (N := 8 * (q + 1))
      (by rw [show 2 * (8 * (q + 1)) = 16 * (q + 1) by ring]; exact mR.comp_fst (emp sR))
      haR hbR hleR
  -- fourth central moments, row by row
  set mL0 := ∫ y, g0sq P.FL y ∂P.PL
  set mR0 := ∫ y, g0sq P.FR y ∂P.PR
  have h4 : 2 * 4 ≤ 16 * (q + 1) := by omega
  have h4L : ∀ i, ∫ x, (g0sq P.FL x - mL0) ^ 4 ∂(νL i) ≤
      8 * ∫ y, (aL * |D.G.lp y 0| + bL) ^ (2 * 4) ∂D.μy + 8 * mL0 ^ 4 := fun i => by
    obtain ⟨gi, gb⟩ := gLk 4 h4 i
    have hi2 : Integrable (fun x => 8 * g0sq P.FL x ^ 4 + 8 * mL0 ^ 4) (νL i) := (gi.const_mul 8).add (integrable_const _)
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => (even_two_mul 2).pow_nonneg _) hi2
      (ae_of_all _ fun x => sub_pow_four_le _ _)).trans ?_
    rw [integral_add (gi.const_mul 8) (integrable_const _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    linarith
  have h4R : ∀ j, ∫ x, (g0sq P.FR x - mR0) ^ 4 ∂(νR j) ≤
      8 * ∫ w, (aR * |w| + bR) ^ (2 * 4) ∂D.μw + 8 * mR0 ^ 4 := fun j => by
    obtain ⟨gi, gb⟩ := gRk 4 h4 j
    have hi2 : Integrable (fun x => 8 * g0sq P.FR x ^ 4 + 8 * mR0 ^ 4) (νR j) := (gi.const_mul 8).add (integrable_const _)
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => (even_two_mul 2).pow_nonneg _) hi2
      (ae_of_all _ fun x => sub_pow_four_le _ _)).trans ?_
    rw [integral_add (gi.const_mul 8) (integrable_const _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    linarith
  -- block moments
  have hk : 2 * (2 * q + 4) ≤ 16 * (q + 1) := by omega
  have hvar0 := P.var0_le_block_fam_ni V νL νR H o hoc hgc hC hCξ q h1 h2 hdL hdR hgL hgR h00 mNL mNR hmixL hmixR
    (fun i => (gLk _ hk i).1) (fun j => (gRk _ hk j).1) (fun i => (gLk _ hk i).2) (fun j => (gRk _ hk j).2)
  have := P.obs_L2_var_tail_ann_fam_ni V νL νR H hmixL hmixR ⟨_, memS_U ⟨0, hM⟩⟩ P.fp_spec o hoc hC q
    h1 h2 h00 mNL mNR h4L h4R hs hvar0
  exact ⟨_, this⟩

end MaskPop

end FrozenCGMT.MSR
