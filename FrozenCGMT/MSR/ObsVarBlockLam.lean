/-
**`cor:obs-smooth`, variance part, with the factor `‖ξ‖/√n` and arbitrary row-input laws (MSR actions).**

`MSR/ObsVarLam` proves the variance part with the factor `λ(w)` (`= ‖ξ‖/√n` in the paper) for Gaussian row inputs, and
`MSR/ObsVarLamPoincare` for row-input laws with a Poincaré inequality. `MSR/ObsVarBlockXi` proves it for arbitrary laws
(SGD's masks included, not conditioned on), but with bounds uniform in `ξ`. Here the two are combined: Efron–Stein over
(row input, row noise) blocks, with every bound carrying the factor `(1 + ‖y‖/√n + λ(w))^q`, for any row-input laws with
finite moments. Since `1 + a + λ ≤ (1 + a)(1 + λ)`, the weight `U = 1 + ‖x_0‖/√n` of `MSR/ObsVarBlockXi` becomes
`(1 + ‖x_0‖/√n)(1 + λ(w))`; its `4q`-th moment is bounded by `(E(1 + ‖x_0‖/√n)^{8q} + E(1 + λ)^{8q})/2`.

* **`PopProb.var0_le_block_lam`**: `Var_w(E_g ζ_w(x_0)) ≤ V₀/n`.
* **`PopProb.obs_var_tail_ann_block_lam`**: `L²`, variance and Chebyshev tail at every `s ∈ [0, 1]`.
* **`SGDPop.obs_var_tail_ann_sgd_lam`**, **`GDPop.obs_var_tail_ann_gd_block_lam`**: SGD with unconditioned masks, and
  gradient descent, with arbitrary label and initial-weight laws and `λ(w) = (n⁻¹(Σ h_L(w_i)² + Σ h_R(w_j)²))^{1/2}`.
-/
import FrozenCGMT.MSR.ObsVarBlockXi
import FrozenCGMT.MSR.ObsVarLam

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

/-- Integrability of a smaller power of a nonnegative function. -/
lemma int_pow_mono {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {f : Ξ → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {a b : ℕ}
    (hab : b ≤ a) (ha : Integrable (fun x => f x ^ a) μ) : Integrable (fun x => f x ^ b) μ := by
  refine ((integrable_const (1 : ℝ)).add ha).mono' (hf.pow _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hf0 x) _)]
  simp only [Pi.add_apply]
  rcases le_total (f x) 1 with h | h
  · have := pow_le_one₀ (hf0 x) h (n := b); have := pow_nonneg (hf0 x) a; linarith
  · have := pow_le_pow_right₀ h hab; linarith

section BlockLam

variable {ι κ K τ EL ER : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  [TopologicalSpace EL] [MeasurableSpace EL] [OpensMeasurableSpace EL] [SecondCountableTopology EL]
  [TopologicalSpace ER] [MeasurableSpace ER] [OpensMeasurableSpace ER] [SecondCountableTopology ER]
  {S : Cols K} (P : PopProb S τ EL ER) (V : KP S)

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "W" => (ι → EL) × (κ → ER)
local notation "Zs" => (ι → EuclideanSpace ℝ K) × (κ → EuclideanSpace ℝ K)

/-- The weight moment `(E(1 + ‖x_0‖/√n)^{8q} + E(1 + λ)^{8q})/2`. -/
noncomputable def PopProb.MbL (Q : Consts ι κ) (q : ℕ) (Λ4 : ℝ) : ℝ := (P.MwAnn V Q (2 * q) + Λ4) / 2

/-- The constant `V₀` of `var0_le_block_lam`. -/
noncomputable def PopProb.V0BL (Q : Consts ι κ) (Cζ Cξ : ℝ) (q : ℕ) (Λ4 : ℝ) : ℝ :=
  32 * P.Kb V ^ 2 * P.MiB V q * Cζ ^ 2 * P.MbL V Q q Λ4 +
    (1 + Q.α⁻¹) * (Cζ ^ 2 * (32 * P.Kb V ^ 4 * P.MiB V q + 4 * P.Kb V ^ 4) +
      Cξ ^ 2 * (16 * P.Kb V ^ 2 * P.MiB V q + 8 * P.Kb V ^ 2 + 2)) *
      ((P.MbL V Q q Λ4 + (1 + P.Kb V) ^ (4 * q) * P.MiB V q) / 2)

/-- **Efron–Stein over (row input, row noise) blocks with the factor `λ(w)`**: for every `PopProb` and arbitrary laws of
the row inputs, if `ζ_w`, `∇ζ_w` have the bounds of `cor:obs-smooth` with the factor `(1 + ‖z‖/√n + λ(w))^q`, and
replacing the input of one row changes `ζ_w(y)` and `∇ζ_w(y)` by at most `C_ξ/n (1 + ‖y‖/√n + λ(w))^q`, then
`Var_w(E_g ζ_w(x_0)) ≤ V₀/n`, with `V₀` independent of `n`. -/
theorem PopProb.var0_le_block_lam [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (o : W → Frozen.Obs Sp) (hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2)
    (hgc : Continuous fun p : W × Sp => (o p.1).gΦ p.2) {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (hCξ : 0 ≤ Cξ) (q : ℕ)
    {lam : W → ℝ} (hlc : Continuous lam) (hl0 : ∀ w, 0 ≤ lam w)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (hdL : ∀ i w a y, |(o w).Φ y - (o (Function.update w.1 i a, w.2)).Φ y| ≤
      Cξ / nR * (1 + ‖y‖ / Q.s + lam w) ^ q)
    (hdR : ∀ j w a y, |(o w).Φ y - (o (w.1, Function.update w.2 j a)).Φ y| ≤
      Cξ / nR * (1 + ‖y‖ / Q.s + lam w) ^ q)
    (hgL : ∀ i w a y, ‖(o w).gΦ y - (o (Function.update w.1 i a, w.2)).gΦ y‖ ≤
      Cξ / nR * (1 + ‖y‖ / Q.s + lam w) ^ q)
    (hgR : ∀ j w a y, ‖(o w).gΦ y - (o (w.1, Function.update w.2 j a)).gΦ y‖ ≤
      Cξ / nR * (1 + ‖y‖ / Q.s + lam w) ^ q)
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ P.PL P.PR))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (16 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (16 * (q + 1))) P.PR)
    {Λ4 : ℝ} (il : Integrable (fun w => (1 + lam w) ^ (8 * q)) (PW ι κ P.PL P.PR))
    (hΛ : ∫ w, (1 + lam w) ^ (8 * q) ∂(PW ι κ P.PL P.PR) ≤ Λ4) :
    variance (fun w : W => ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1)))
      (PW ι κ P.PL P.PR) ≤ P.V0BL V Q Cζ Cξ q Λ4 / nR := by
  have := P.pL
  have := P.pR
  -- moments
  have mNL8 := int_pow_mono (continuous_g0sq P.FL) (fun _ => sq_nonneg _) (by omega : 8 * (q + 1) ≤ 16 * (q + 1)) mNL
  have mNR8 := int_pow_mono (continuous_g0sq P.FR) (fun _ => sq_nonneg _) (by omega : 8 * (q + 1) ≤ 16 * (q + 1)) mNR
  have m2L := int_pow_mono (continuous_g0sq P.FL) (fun _ => sq_nonneg _) (by omega : 4 * (2 * q + 1) ≤ 16 * (q + 1)) mNL
  have m2R := int_pow_mono (continuous_g0sq P.FR) (fun _ => sq_nonneg _) (by omega : 4 * (2 * q + 1) ≤ 16 * (q + 1)) mNR
  -- the weight: `(1 + a + λ)^q ≤ ((1 + a)(1 + λ))^q`
  have hw : ∀ (w : W) (a : ℝ), 0 ≤ a → (1 + a + lam w) ^ q ≤ ((1 + a) * (1 + lam w)) ^ q := fun w a ha => by
    have := hl0 w
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) q
  set cw : W → ℝ := fun w => Cζ * (1 + lam w) ^ q with hcw
  have hcw0 : ∀ w, 0 ≤ cw w := fun w => by have := hl0 w; positivity
  have h1' : ∀ w z, ‖(o w).gΦ z‖ ≤ cw w / Q.s * (1 + ‖z‖ / Q.s) ^ q := fun w z => by
    have := Q.s_pos
    calc ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q := h1 w z
      _ ≤ Cζ / Q.s * ((1 + ‖z‖ / Q.s) * (1 + lam w)) ^ q :=
          mul_le_mul_of_nonneg_left (hw w _ (by positivity)) (by positivity)
      _ = cw w / Q.s * (1 + ‖z‖ / Q.s) ^ q := by simp only [cw]; rw [mul_pow]; ring
  have h2' : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ cw w / nR * (1 + ‖z‖ / Q.s) ^ q := fun w z => by
    have := Q.s_pos
    have := nR_pos Q
    calc ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s + lam w) ^ q := h2 w z
      _ ≤ Cζ / nR * ((1 + ‖z‖ / Q.s) * (1 + lam w)) ^ q :=
          mul_le_mul_of_nonneg_left (hw w _ (by positivity)) (by positivity)
      _ = cw w / nR * (1 + ‖z‖ / Q.s) ^ q := by simp only [cw]; rw [mul_pow]; ring
  have hrow : ∀ r w y, |(o w).Φ y - (o (P.updV r w)).Φ y| ≤ Cξ / nR * (1 + ‖y‖ / Q.s + lam w) ^ q := fun r w y =>
    P.updV_cases (f := fun w w' => |(o w).Φ y - (o w').Φ y| ≤ Cξ / nR * (1 + ‖y‖ / Q.s + lam w) ^ q)
      (fun i w a => hdL i w a y) (fun j w a => hdR j w a y) r w
  have hgrow : ∀ r w y, ‖(o w).gΦ y - (o (P.updV r w)).gΦ y‖ ≤ Cξ / nR * (1 + ‖y‖ / Q.s + lam w) ^ q := fun r w y =>
    P.updV_cases (f := fun w w' => ‖(o w).gΦ y - (o w').gΦ y‖ ≤ Cξ / nR * (1 + ‖y‖ / Q.s + lam w) ^ q)
      (fun i w a => hgL i w a y) (fun j w a => hgR j w a y) r w
  set γ := gaussPi (NC ι κ K + 1)
  set μW := PW ι κ P.PL P.PR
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
  set KC := P.Kb V
  have hKC0 : 0 ≤ KC := P.Kb_nonneg V
  set Mb := P.MbL V Q q Λ4
  set Mi := P.MiB V q
  have hMi0 : 0 ≤ Mi := P.MiB_nonneg V q
  have hMw2 : 0 ≤ P.MwAnn V Q (2 * q) :=
    (integral_nonneg fun w => P.Mw_nonneg V H (2 * q) w).trans (P.integral_Mw_le V H (2 * q) m2L m2R)
  have hΛ0 : 0 ≤ Λ4 := (integral_nonneg fun w => by have := hl0 w; positivity).trans hΛ
  have hMb0 : 0 ≤ Mb := by simp only [Mb, PopProb.MbL]; positivity
  set Z := (Mb + (1 + KC) ^ (4 * q) * Mi) / 2
  have hZ0 : 0 ≤ Z := by positivity
  have hn0 : 0 < nR := nR_pos Q
  set c := Cζ / nR
  have hc0 : 0 ≤ c := div_nonneg hC hn0.le
  set cξ := Cξ / nR
  have hcξ0 : 0 ≤ cξ := div_nonneg hCξ hn0.le
  have hs0 := Q.s_pos
  have hs1 := Q.s_one
  set U : W × Zs → ℝ := fun x => (1 + ‖Xf x‖ / Q.s) * (1 + lam x.1)
  have hU1 : ∀ x, 1 ≤ U x := fun x => by
    have : 0 ≤ ‖Xf x‖ / Q.s := by positivity
    have := hl0 x.1
    simp only [U]; nlinarith
  have hUc : Continuous U :=
    (continuous_const.add (hXc.norm.div_const _)).mul (continuous_const.add (hlc.comp continuous_fst))
  have hU4 : ∫⁻ x, ENNReal.ofReal (U x ^ (4 * q)) ∂μB ≤ ENNReal.ofReal Mb := by
    set A : W × Zs → ℝ := fun x => (1 + ‖Xf x‖ / Q.s) ^ (4 * (2 * q))
    set B : W × Zs → ℝ := fun x => (1 + lam x.1) ^ (8 * q)
    have hAm : Measurable fun x => ENNReal.ofReal (A x) :=
      (ENNReal.continuous_ofReal.comp ((continuous_const.add (hXc.norm.div_const _)).pow _)).measurable
    have hBm : Measurable fun x => ENNReal.ofReal (B x) :=
      (ENNReal.continuous_ofReal.comp ((continuous_const.add (hlc.comp continuous_fst)).pow _)).measurable
    have hpt : ∀ x, ENNReal.ofReal (U x ^ (4 * q)) ≤
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (A x) + ENNReal.ofReal (1 / 2) * ENNReal.ofReal (B x) := fun x => by
      have hA0 : 0 ≤ (1 + ‖Xf x‖ / Q.s) := by positivity
      have hB0 : 0 ≤ 1 + lam x.1 := by have := hl0 x.1; linarith
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have eA : A x = ((1 + ‖Xf x‖ / Q.s) ^ (4 * q)) ^ 2 := by simp only [A]; rw [← pow_mul]; ring_nf
      have eB : B x = ((1 + lam x.1) ^ (4 * q)) ^ 2 := by simp only [B]; rw [← pow_mul]; ring_nf
      have eU : U x ^ (4 * q) = (1 + ‖Xf x‖ / Q.s) ^ (4 * q) * (1 + lam x.1) ^ (4 * q) := by
        simp only [U]; rw [mul_pow]
      rw [eA, eB, eU]
      nlinarith [sq_nonneg ((1 + ‖Xf x‖ / Q.s) ^ (4 * q) - (1 + lam x.1) ^ (4 * q))]
    have iA : ∫⁻ x, ENNReal.ofReal (A x) ∂μB ≤ ENNReal.ofReal (P.MwAnn V Q (2 * q)) := by
      have hm : Measurable fun y : Sp => ENNReal.ofReal ((1 + ‖y‖ / Q.s) ^ (4 * (2 * q))) :=
        (ENNReal.continuous_ofReal.comp ((continuous_const.add (continuous_norm.div_const _)).pow _)).measurable
      have e := P.lintegral_PJ_eq V H hm
      refine le_of_eq_of_le ?_ (P.lint_U_le V H (2 * q) m2L m2R)
      rw [e]
    have iB : ∫⁻ x, ENNReal.ofReal (B x) ∂μB ≤ ENNReal.ofReal Λ4 := by
      have e : ∫⁻ x, ENNReal.ofReal (B x) ∂μB = ∫⁻ w, ENNReal.ofReal ((1 + lam w) ^ (8 * q)) ∂μW := by
        rw [lintegral_prod _ hBm.aemeasurable]
        simp [B, lintegral_const, measure_univ]
      rw [e, ← ofReal_integral_eq_lintegral_ofReal il
        (Filter.Eventually.of_forall fun w => by have := hl0 w; positivity)]
      exact ENNReal.ofReal_le_ofReal hΛ
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left (hAm.const_mul _), lintegral_const_mul _ hAm, lintegral_const_mul _ hBm]
    calc _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (P.MwAnn V Q (2 * q)) +
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal Λ4 := by gcongr
      _ = ENNReal.ofReal Mb := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; simp only [Mb, PopProb.MbL]; ring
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
    P.integrable_obs_Xt V (o w) (hcw0 w) q (h1' w) w continuous_id (fun _ _ => le_rfl)
  have hizr : ∀ r w, Integrable (fun z => F (P.updB r (w, z))) μN := fun r w =>
    P.integrable_obs_Xt V (o (P.updV r w)) (hcw0 _) q (h1' _) (P.updV r w) (continuous_updZ r)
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
    have h := P.lint_Tb_le V H q mNL8 mNR8 r (h := fun _ => 1) measurable_const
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
    obtain ⟨d1, d2⟩ := obs_row_diff (o x.1) Q (hcw0 x.1) q (h2' x.1) (Xf x) r δ hδn
    have hlx := hl0 x.1
    -- the size of the updated point
    have hY0 : 1 + ‖Xf (P.updB r x)‖ / Q.s ≤ (1 + ‖Xf x‖ / Q.s) * (1 + KC * P.Tb r x) := by
      rw [hX']
      have hn : ‖Xf x - embL r δ‖ ≤ ‖Xf x‖ + KC * P.Tb r x := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_embL]; linarith
      have hd : 0 ≤ KC * P.Tb r x := mul_nonneg hKC0 (hTb0 r x)
      have h3 : ‖Xf x - embL r δ‖ / Q.s ≤ ‖Xf x‖ / Q.s + KC * P.Tb r x := by
        rw [div_le_iff₀ hs0, add_mul, div_mul_cancel₀ _ hs0.ne']
        nlinarith [le_mul_of_one_le_right hd hs1]
      have h4 : 0 ≤ ‖Xf x‖ / Q.s * (KC * P.Tb r x) := by positivity
      nlinarith
    have hY : (1 + ‖Xf (P.updB r x)‖ / Q.s) * (1 + lam x.1) ≤ U x * (1 + KC * P.Tb r x) := by
      calc _ ≤ ((1 + ‖Xf x‖ / Q.s) * (1 + KC * P.Tb r x)) * (1 + lam x.1) :=
            mul_le_mul_of_nonneg_right hY0 (by linarith)
        _ = U x * (1 + KC * P.Tb r x) := by simp only [U]; ring
    have hYq : (cξ * ((1 + ‖Xf (P.updB r x)‖ / Q.s) * (1 + lam x.1)) ^ q) ^ 2 ≤ Bh 0 r x := by
      simp only [Bh, pow_zero, mul_one]
      have : 0 ≤ (1 + ‖Xf (P.updB r x)‖ / Q.s) * (1 + lam x.1) := by positivity
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this hY q) hcξ0) 2
    -- the bounded differences at the updated point
    have hΦd : (F1' : ℝ) → F1' = (o x.1).Φ (Xf (P.updB r x)) →
        (F1' - F (P.updB r x)) ^ 2 ≤ Bh 0 r x := fun F1' e => by
      rw [e]
      have h := hrow r x.1 (Xf (P.updB r x))
      have h' : |(o x.1).Φ (Xf (P.updB r x)) - F (P.updB r x)| ≤
          cξ * ((1 + ‖Xf (P.updB r x)‖ / Q.s) * (1 + lam x.1)) ^ q :=
        h.trans (mul_le_mul_of_nonneg_left (hw _ _ (by positivity)) hcξ0)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h' 2
      rw [sq_abs] at h2
      exact h2.trans hYq
    have hgd : ‖rowL r ((o x.1).gΦ (Xf (P.updB r x))) - rowL r ((o (P.updB r x).1).gΦ (Xf (P.updB r x)))‖ ^ 2 ≤
        Bh 0 r x := by
      rw [← map_sub]
      refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_rowL_le r _).trans ((hgrow r x.1 _).trans
        (mul_le_mul_of_nonneg_left (hw _ _ (by positivity)) hcξ0))) 2).trans hYq
    have sq2 : ∀ a b : ℝ, a ^ 2 ≤ 2 * b ^ 2 + 2 * (a - b) ^ 2 := fun a b => by nlinarith [sq_nonneg (a - 2 * b)]
    have hnorm2 : ∀ u v : EK, ‖u‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖u - v‖ ^ 2 := fun u v => by
      have h1 : ‖u‖ ≤ ‖v‖ + ‖u - v‖ := by simpa using norm_add_le v (u - v)
      have h0 := norm_nonneg (u - v)
      have hu := norm_nonneg u
      nlinarith [sq_nonneg (‖v‖ - ‖u - v‖), norm_nonneg v]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e1 : (F x - (o x.1).Φ (Xf (P.updB r x))) ^ 2 ≤ 2 * KC ^ 2 * (Aw r x * P.Tb r x ^ 2) + 2 * Bg 4 r x := by
        simp only [Aw, Bg, F, hX']
        refine d1.trans (le_of_eq ?_); simp only [U, c, cw, mul_pow]; ring
      have e2 := hΦd _ rfl
      have : (F x - F (P.updB r x)) ^ 2 ≤ 2 * (F x - (o x.1).Φ (Xf (P.updB r x))) ^ 2 +
          2 * ((o x.1).Φ (Xf (P.updB r x)) - F (P.updB r x)) ^ 2 := by
        nlinarith [sq_nonneg ((F x - (o x.1).Φ (Xf (P.updB r x))) - ((o x.1).Φ (Xf (P.updB r x)) - F (P.updB r x)))]
      linarith
    · simp only [Aw, G0, Bg, hX']
      refine d2.trans (le_of_eq ?_); simp only [U, c, cw, mul_pow]; ring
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
      have hg := pow_le_pow_left₀ (norm_nonneg _) (h1' x.1 (Xf x)) 2
      have e : (cw x.1 / Q.s * (1 + ‖Xf x‖ / Q.s) ^ q) ^ 2 = Cζ ^ 2 / nR * U x ^ (2 * q) := by
        rw [div_mul_eq_mul_div, div_pow, Q.s_sq]; simp only [cw, U, mul_pow]; ring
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
      have h := P.lint_Tb_le V H q mNL8 mNR8 r ha (φ := fun t => t ^ 2) (continuous_pow 2) hφle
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
  have hMwi := P.integrable_LamMw V H q hlc.measurable hl0 mNL mNR il
  have hμ0L2 : MemLp μ0 2 μW := by
    refine (memLp_two_iff_integrable_sq hμ0m.aestronglyMeasurable).2 ?_
    refine ((h00.const_mul 2).add (hMwi.const_mul (2 * Cζ ^ 2))).mono'
      (hμ0m.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hJ := ES.sq_integral_le (hsqw w)
    have hsq := P.int_sq_obs_w V H w (o w) (hcw0 w) q (h1' w) ⟨le_rfl, zero_le_one⟩
    simp only [sq_abs] at hsq
    have : (μ0 w) ^ 2 ≤ ∫ g, F0 (w, g) ^ 2 ∂γ := hJ
    have e : cw w ^ 2 = Cζ ^ 2 * (1 + lam w) ^ (2 * q) := by simp only [cw]; rw [mul_pow, ← pow_mul]; ring_nf
    rw [e] at hsq
    show μ0 w ^ 2 ≤ 2 * (o w).Φ 0 ^ 2 + 2 * Cζ ^ 2 * ((1 + lam w) ^ (2 * q) * P.Mw V q w)
    nlinarith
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
  have hES := ES.efron_stein_two P.PL P.PR μ0 (fun i w => cB (Sum.inl i) w) (fun j w => cB (Sum.inr j) w)
    hμ0L2 (fun i => hcL2 (Sum.inl i)) (fun j => hcL2 (Sum.inr j))
    (fun i w t => by simp only [cB, F, PopProb.updB, PopProb.updV, Function.update_idem])
    (fun j w t => by simp only [cB, F, PopProb.updB, PopProb.updV, Function.update_idem])
  have hvar : variance μ0 μW = ES.V μW μ0 := variance_eq_integral hμ0m.aemeasurable
  rw [hvar]
  refine hES.trans ?_
  have hsumρ : (∑ i : ι, ρ (Sum.inl i)) + ∑ j : κ, ρ (Sum.inr j) ≤ P.V0BL V Q Cζ Cξ q Λ4 / nR := by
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
    simp only [PopProb.V0BL, KC, Mb, Mi, Z]
    field_simp
    ring
  refine le_trans ?_ hsumρ
  exact add_le_add (Finset.sum_le_sum fun i _ => (hDr (Sum.inl i)).2) (Finset.sum_le_sum fun j _ => (hDr (Sum.inr j)).2)

/-- **Unconditional annealed `cor:obs-smooth` (`L²`, variance and Chebyshev tail) with the factor `λ(w)`, for arbitrary
row-input laws**, for every MSR action and every `s ∈ [0, 1]`, under the bounded-difference conditions of
`var0_le_block_lam`. -/
theorem PopProb.obs_var_tail_ann_block_lam [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hA : S.A.Nonempty) (hV : P.Φ V = V)
    (o : W → Frozen.Obs Sp) (hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2)
    (hgc : Continuous fun p : W × Sp => (o p.1).gΦ p.2) {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (hCξ : 0 ≤ Cξ) (q : ℕ)
    {lam : W → ℝ} (hlc : Continuous lam) (hl0 : ∀ w, 0 ≤ lam w)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (hdL : ∀ i w a y, |(o w).Φ y - (o (Function.update w.1 i a, w.2)).Φ y| ≤
      Cξ / nR * (1 + ‖y‖ / Q.s + lam w) ^ q)
    (hdR : ∀ j w a y, |(o w).Φ y - (o (w.1, Function.update w.2 j a)).Φ y| ≤
      Cξ / nR * (1 + ‖y‖ / Q.s + lam w) ^ q)
    (hgL : ∀ i w a y, ‖(o w).gΦ y - (o (Function.update w.1 i a, w.2)).gΦ y‖ ≤
      Cξ / nR * (1 + ‖y‖ / Q.s + lam w) ^ q)
    (hgR : ∀ j w a y, ‖(o w).gΦ y - (o (w.1, Function.update w.2 j a)).gΦ y‖ ≤
      Cξ / nR * (1 + ‖y‖ / Q.s + lam w) ^ q)
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ P.PL P.PR))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (16 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (16 * (q + 1))) P.PR)
    {Λ4 : ℝ} (il : Integrable (fun w => (1 + lam w) ^ (8 * q)) (PW ι κ P.PL P.PR))
    (hΛ : ∫ w, (1 + lam w) ^ (8 * q) ∂(PW ι κ P.PL P.PR) ≤ Λ4)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let c0 := ∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(P.PJ ι κ)
    let C := 2 * P.CObsLamV V Q Cζ q Λ4 + 2 * P.V0BL V Q Cζ Cξ q Λ4
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤ C / nR ∧
    variance (fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) (P.PJ ι κ) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |(o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) :=
  P.obs_L2_var_tail_ann_lam V H hA hV o hoc hC q hlc.measurable hl0 h1 h2 h00 mNL mNR il hΛ hs
    (P.var0_le_block_lam V H o hoc hgc hC hCξ q hlc hl0 h1 h2 hdL hdR hgL hgR h00 mNL mNR il hΛ)

end BlockLam

/-! ### SGD and gradient descent -/

section InstancesLam

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma continuous_lamH {ΞL ΞR : Type*} [MeasurableSpace ΞL] [MeasurableSpace ΞR] [TopologicalSpace ΞL]
    [TopologicalSpace ΞR] {hL : ΞL → ℝ} {hR : ΞR → ℝ} (cL : Continuous hL) (cR : Continuous hR) :
    Continuous (lamH (ι := ι) (κ := κ) hL hR) := by
  unfold lamH
  exact Real.continuous_sqrt.comp (continuous_const.mul
    ((continuous_finsetSum _ fun i _ => (cL.comp ((continuous_apply i).comp continuous_fst)).pow 2).add
      (continuous_finsetSum _ fun j _ => (cR.comp ((continuous_apply j).comp continuous_snd)).pow 2)))

/-- **`thm:sgd`: `cor:obs-smooth`, variance part, with the factor `‖ξ‖/√n`, for observables depending on the labels, the
masks and the initial weights, the masks not conditioned on**: arbitrary laws of the row inputs `(y, s)`, `(w₀, c)`,
`λ(w) = (n⁻¹(Σ_i h_L(y_i, s_i)² + Σ_j h_R(w_{0,j}, c_j)²))^{1/2}` with `E h^{8q} < ∞`, and `E|ℓ'(0; y)|^{32(q+1)}`,
`E|w₀|^{32(q+1)} < ∞`. -/
theorem SGDPop.obs_var_tail_ann_sgd_lam {M : ℕ} (D : SGDPop M) (hM : 0 < M)
    [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : D.pop.QHyps Q)
    (o : (ι → Inp M) × (κ → Inp M) → Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × SK M)))
    (hoc : Continuous fun p : ((ι → Inp M) × (κ → Inp M)) × EuclideanSpace ℝ ((ι ⊕ κ) × SK M) => (o p.1).Φ p.2)
    (hgc : Continuous fun p : ((ι → Inp M) × (κ → Inp M)) × EuclideanSpace ℝ ((ι ⊕ κ) × SK M) => (o p.1).gΦ p.2)
    {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (hCξ : 0 ≤ Cξ) (q : ℕ)
    {hL hR : Inp M → ℝ} (hLc : Continuous hL) (hRc : Continuous hR)
    (iL : Integrable (fun y => hL y ^ (8 * q)) D.PL) (iR : Integrable (fun w => hR w ^ (8 * q)) D.PR)
        (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lamH hL hR w) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s + lamH hL hR w) ^ q)
    (hdL : ∀ i w a y, |(o w).Φ y - (o (Function.update w.1 i a, w.2)).Φ y| ≤
      Cξ / (Fintype.card ι : ℝ) * (1 + ‖y‖ / Q.s + lamH hL hR w) ^ q)
    (hdR : ∀ j w a y, |(o w).Φ y - (o (w.1, Function.update w.2 j a)).Φ y| ≤
      Cξ / (Fintype.card ι : ℝ) * (1 + ‖y‖ / Q.s + lamH hL hR w) ^ q)
    (hgL : ∀ i w a y, ‖(o w).gΦ y - (o (Function.update w.1 i a, w.2)).gΦ y‖ ≤
      Cξ / (Fintype.card ι : ℝ) * (1 + ‖y‖ / Q.s + lamH hL hR w) ^ q)
    (hgR : ∀ j w a y, ‖(o w).gΦ y - (o (w.1, Function.update w.2 j a)).gΦ y‖ ≤
      Cξ / (Fintype.card ι : ℝ) * (1 + ‖y‖ / Q.s + lamH hL hR w) ^ q)
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ D.PL D.PR))
    (mL : Integrable (fun x => |D.G.lp x.1 0| ^ (2 * (16 * (q + 1)))) D.PL)
    (mR : Integrable (fun x => |x.1| ^ (2 * (16 * (q + 1)))) D.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let P := D.pop
    let V := D.pop.fp
    let c0 := ∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS 0 x.2)) ∂(P.PJ ι κ)
    let Λ4 := 2 ^ (8 * q) * (1 + 2 ^ (4 * q) * ((∫ y, hL y ^ (8 * q) ∂D.PL) +
      Q.α⁻¹ ^ (4 * q) * ∫ w, hR w ^ (8 * q) ∂D.PR))
    let C := 2 * P.CObsLamV V Q Cζ q Λ4 + 2 * P.V0BL V Q Cζ Cξ q Λ4
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    variance (fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2))) (P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |(o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  have := D.pL
  have := D.pR
  have := D.cm_nonneg
  have e8 : 2 * (4 * q) = 8 * q := by ring
  obtain ⟨li, le⟩ := lamH_moment (ι := ι) (κ := κ) Q D.PL D.PR hLc.measurable hRc.measurable (4 * q)
    (by rw [e8]; exact iL) (by rw [e8]; exact iR)
  rw [e8] at li le
  obtain ⟨il, hΛ⟩ := one_add_pow_moment (measurable_lamH hLc.measurable hRc.measurable) (lamH_nonneg hL hR) (8 * q) li le
  exact D.pop.obs_var_tail_ann_block_lam D.pop.fp H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec o hoc hgc hC hCξ q
    (continuous_lamH hLc hRc) (lamH_nonneg hL hR) h1 h2 hdL hdR hgL hgR h00
    (int_g0sqN D.famL D.PL mL (by positivity) (by positivity) D.norm_grL)
    (int_g0sqN D.famR D.PR (h := fun x => x.1) mR zero_le_one (by positivity) D.norm_grR) il hΛ hs

/-- **`thm:nonconvex`: `cor:obs-smooth`, variance part, with the factor `‖ξ‖/√n`**, for observables depending on the
labels and the initial weights, with arbitrary laws and an arbitrary loss `ℓ(z; y)`, under the bounded-difference
conditions. -/
theorem GDPop.obs_var_tail_ann_gd_block_lam (D : GDPop) {M : ℕ} (hM : 0 < M)
    [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : (D.pop M).QHyps Q)
    (o : (ι → ℝ) × (κ → ℝ) → Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × GK M)))
    (hoc : Continuous fun p : ((ι → ℝ) × (κ → ℝ)) × EuclideanSpace ℝ ((ι ⊕ κ) × GK M) => (o p.1).Φ p.2)
    (hgc : Continuous fun p : ((ι → ℝ) × (κ → ℝ)) × EuclideanSpace ℝ ((ι ⊕ κ) × GK M) => (o p.1).gΦ p.2)
    {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (hCξ : 0 ≤ Cξ) (q : ℕ)
    {hL hR : ℝ → ℝ} (hLc : Continuous hL) (hRc : Continuous hR)
    (iL : Integrable (fun y => hL y ^ (8 * q)) D.PL) (iR : Integrable (fun w => hR w ^ (8 * q)) D.PR)
        (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lamH hL hR w) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s + lamH hL hR w) ^ q)
    (hdL : ∀ i w a y, |(o w).Φ y - (o (Function.update w.1 i a, w.2)).Φ y| ≤
      Cξ / (Fintype.card ι : ℝ) * (1 + ‖y‖ / Q.s + lamH hL hR w) ^ q)
    (hdR : ∀ j w a y, |(o w).Φ y - (o (w.1, Function.update w.2 j a)).Φ y| ≤
      Cξ / (Fintype.card ι : ℝ) * (1 + ‖y‖ / Q.s + lamH hL hR w) ^ q)
    (hgL : ∀ i w a y, ‖(o w).gΦ y - (o (Function.update w.1 i a, w.2)).gΦ y‖ ≤
      Cξ / (Fintype.card ι : ℝ) * (1 + ‖y‖ / Q.s + lamH hL hR w) ^ q)
    (hgR : ∀ j w a y, ‖(o w).gΦ y - (o (w.1, Function.update w.2 j a)).gΦ y‖ ≤
      Cξ / (Fintype.card ι : ℝ) * (1 + ‖y‖ / Q.s + lamH hL hR w) ^ q)
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ D.PL D.PR))
    (mL : Integrable (fun y => |D.G.lp y 0| ^ (2 * (16 * (q + 1)))) D.PL)
    (mR : Integrable (fun w : ℝ => |w| ^ (2 * (16 * (q + 1)))) D.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let P := D.pop M
    let V := D.fp M
    let c0 := ∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS 0 x.2)) ∂(P.PJ ι κ)
    let Λ4 := 2 ^ (8 * q) * (1 + 2 ^ (4 * q) * ((∫ y, hL y ^ (8 * q) ∂D.PL) +
      Q.α⁻¹ ^ (4 * q) * ∫ w, hR w ^ (8 * q) ∂D.PR))
    let C := 2 * P.CObsLamV V Q Cζ q Λ4 + 2 * P.V0BL V Q Cζ Cξ q Λ4
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    variance (fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2))) (P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |(o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  have := D.pL
  have := D.pR
  have e8 : 2 * (4 * q) = 8 * q := by ring
  obtain ⟨li, le⟩ := lamH_moment (ι := ι) (κ := κ) Q D.PL D.PR hLc.measurable hRc.measurable (4 * q)
    (by rw [e8]; exact iL) (by rw [e8]; exact iR)
  rw [e8] at li le
  obtain ⟨il, hΛ⟩ := one_add_pow_moment (measurable_lamH hLc.measurable hRc.measurable) (lamH_nonneg hL hR) (8 * q) li le
  exact (D.pop M).obs_var_tail_ann_block_lam (D.fp M) H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec o hoc hgc hC hCξ q
    (continuous_lamH hLc hRc) (lamH_nonneg hL hR) h1 h2 hdL hdR hgL hgR h00
    (int_g0sqN (D.famL M) D.PL mL (by positivity) le_rfl (D.norm_grL M))
    (int_g0sqN (D.famR M) D.PR (h := fun w => w) mR zero_le_one (by positivity) (D.norm_grR M)) il hΛ hs

end InstancesLam

end FrozenCGMT.MSR
