/-
**`thm:sgd` conditionally on the masks: the `L²` transfer, variance and tail of `cor:obs-smooth` for independent row
inputs that are not identically distributed.**

The row inputs are independent with laws `ν_i` (rows of `L`) and `ν'_j` (rows of `R`); the population problem `P` is that
of the mixtures, `P.PL = mixM νL`, `P.PR = mixM νR`, so its fixed point is the one of `thm:sgd`(i) (patterns drawn from
the empirical pattern law). Only the fourth moments of `‖∇f(0; ξ)‖²` are needed row by row (`M4L`, `M4R`); everything
else is a moment of the mixture.

* `BO2_ni`, `integrable_Mw_ni`, `integral_Mw_le_ni`, `int_devSum_sq_ni`, `integrable_devSum_ni`, `memLp_dev4_ni`;
* **`PopProb.obs_L2_transfer_ann_fam_ni`**: `E[(ζ_w(x_s) − E_g ζ_w(x_0))²] ≤ C/n` for every `s`;
* **`PopProb.obs_L2_var_tail_ann_fam_ni`**: given `Var_w(E_g ζ_w(x_0)) ≤ V₀/n`, the `L²`, variance and Chebyshev bounds.
-/
import FrozenCGMT.MSR.ObsVarXi
import FrozenCGMT.MSR.NonIdent

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge FrozenCGMT.Annealed
open FrozenCGMT.Est (Consts)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace FrozenCGMT.MSR

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)

/-! ### Row averages -/

section DevNI

variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
variable {Y : Lay K} (F : RowFam Ξ Y τ) {σ : Type*} [Fintype σ] [Nonempty σ] (ν : σ → Measure Ξ)
  [∀ i, IsProbabilityMeasure (ν i)] (Sg T : Matrix K K ℝ)

lemma memLp_dev4_ni (Pm : Measure Ξ) {f : Ξ → ℝ} (hf : ∀ i, MemLp f 4 (ν i)) :
    MemLp (fun ξ : σ → Ξ => dev Pm f ξ) 4 (Measure.pi ν) := by
  have mp : ∀ i, MeasurePreserving (Function.eval i) (Measure.pi ν) (ν i) := fun i => measurePreserving_eval _ i
  exact ((memLp_finsetSum univ fun i _ => (hf i).comp_measurePreserving (mp i)).const_mul _).sub (memLp_const _)

lemma integrable_abs_dev_ni {f : Ξ → ℝ} (hf : Integrable f (mixM ν)) :
    Integrable (fun ξ : σ → Ξ => |dev (mixM ν) f ξ|) (Measure.pi ν) :=
  ((int_avg_ni ν hf).1.sub (integrable_const _)).abs

lemma integrable_devSum_ni (hT : SOk Y T) (h4 : MemLp (g0sq F) 2 (mixM ν)) :
    Integrable (devSum F (mixM ν) Sg T) (Measure.pi ν) := by
  obtain ⟨hQ, hχ⟩ := memLp_rows F (mixM ν) Sg hT h4
  have iQ := fun ab : K × K => integrable_abs_dev_ni ν ((hQ ab.1 ab.2).integrable (by norm_num : (1:ENNReal) ≤ 2))
  have iχ := fun ab : K × K => integrable_abs_dev_ni ν ((hχ ab.1 ab.2).integrable (by norm_num : (1:ENNReal) ≤ 2))
  have i0 := integrable_abs_dev_ni ν (h4.integrable (by norm_num : (1:ENNReal) ≤ 2))
  exact (integrable_finsetSum _ fun ab _ => (iQ ab).add (iχ ab)).add i0

/-- **`E δ² ≤ v_{S,2}/|σ|`** for independent, non-identically distributed rows (`v_{S,2}` of the mixture). -/
theorem int_devSum_sq_ni (hT : SOk Y T) (h4 : MemLp (g0sq F) 2 (mixM ν)) :
    Integrable (fun ξ => devSum F (mixM ν) Sg T ξ ^ 2) (Measure.pi ν) ∧
      ∫ ξ, devSum F (mixM ν) Sg T ξ ^ 2 ∂(Measure.pi ν) ≤ vS2 F (mixM ν) Sg T / Fintype.card σ := by
  obtain ⟨hQ, hχ⟩ := memLp_rows F (mixM ν) Sg hT h4
  set P := mixM ν
  set μ := Measure.pi ν
  have dQ : ∀ ab : K × K, Integrable (fun ξ => dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 2) μ ∧
      ∫ ξ, dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 2 ∂μ ≤ variance (F.yQ Sg T ab.1 ab.2) P / Fintype.card σ :=
    fun ab => avg_dev_sq_ni ν (hQ ab.1 ab.2)
  have dχ : ∀ ab : K × K, Integrable (fun ξ => dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 2) μ ∧
      ∫ ξ, dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 2 ∂μ ≤ variance (F.yχ Sg T ab.1 ab.2) P / Fintype.card σ :=
    fun ab => avg_dev_sq_ni ν (hχ ab.1 ab.2)
  have d0 : Integrable (fun ξ => dev P (g0sq F) ξ ^ 2) μ ∧
      ∫ ξ, dev P (g0sq F) ξ ^ 2 ∂μ ≤ variance (g0sq F) P / Fintype.card σ := avg_dev_sq_ni ν h4
  have iab : ∀ ab ∈ (univ : Finset (K × K)), Integrable (fun ξ : σ → Ξ =>
      dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 2 + dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 2) μ := fun ab _ =>
    (dQ ab).1.add (dχ ab).1
  have i1 : Integrable (fun ξ : σ → Ξ => ∑ ab : K × K,
      (dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 2 + dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 2)) μ := integrable_finsetSum _ iab
  have i2 : Integrable (fun ξ : σ → Ξ => 4 * kR ^ 2 * (∑ ab : K × K,
      (dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 2 + dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 2)) + 2 * dev P (g0sq F) ξ ^ 2) μ :=
    (i1.const_mul _).add (d0.1.const_mul 2)
  have a := integrable_devSum_ni F ν Sg T hT h4
  have isq : Integrable (fun ξ => devSum F P Sg T ξ ^ 2) μ :=
    i2.mono' (a.aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact devSum_sq_le F P Sg T ξ)
  refine ⟨isq, (integral_mono isq i2 fun ξ => devSum_sq_le F P Sg T ξ).trans ?_⟩
  rw [integral_add (i1.const_mul _) (d0.1.const_mul 2), integral_const_mul, integral_const_mul,
    integral_finsetSum _ iab]
  rw [sum_congr rfl fun ab _ => integral_add (dQ ab).1 (dχ ab).1]
  have hs : ∑ ab : K × K, (∫ ξ, dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 2 ∂μ + ∫ ξ, dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 2 ∂μ) ≤
      ∑ ab : K × K, (variance (F.yQ Sg T ab.1 ab.2) P / Fintype.card σ +
        variance (F.yχ Sg T ab.1 ab.2) P / Fintype.card σ) :=
    sum_le_sum fun ab _ => add_le_add (dQ ab).2 (dχ ab).2
  have hk : 0 ≤ 4 * kR ^ 2 := by positivity
  have e : vS2 F P Sg T / Fintype.card σ = 4 * kR ^ 2 * ∑ ab : K × K, (variance (F.yQ Sg T ab.1 ab.2) P /
      Fintype.card σ + variance (F.yχ Sg T ab.1 ab.2) P / Fintype.card σ) +
      2 * (variance (g0sq F) P / Fintype.card σ) := by
    unfold vS2
    simp_rw [← add_div]
    rw [← sum_div]
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hs hk
  linarith [d0.2]

end DevNI

/-! ### Transfer, variance and tail -/

section TransferNI

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

local notation "W" => (ι → ΞL) × (κ → ΞR)

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S) (νL : ι → Measure ΞL) (νR : κ → Measure ΞR)
  [∀ i, IsProbabilityMeasure (νL i)] [∀ j, IsProbabilityMeasure (νR j)]


lemma avg_fst_ni [Nonempty ι] {h : ΞL → ℝ} (hh : Integrable h (mixM νL)) :
    Integrable (fun w : W => nR⁻¹ * ∑ i, h (w.1 i)) ((Measure.pi νL).prod (Measure.pi νR)) ∧
    ∫ w : W, nR⁻¹ * ∑ i, h (w.1 i) ∂((Measure.pi νL).prod (Measure.pi νR)) = ∫ x, h x ∂(mixM νL) := by
  obtain ⟨a, b⟩ := int_avg_ni νL hh
  obtain ⟨c, d⟩ := int_comp_eval_fst (Measure.pi νL) (Measure.pi νR) a
  exact ⟨c, d.trans b⟩

lemma avg_snd_ni [Nonempty κ] {h : ΞR → ℝ} (hh : Integrable h (mixM νR)) :
    Integrable (fun w : W => pR⁻¹ * ∑ j, h (w.2 j)) ((Measure.pi νL).prod (Measure.pi νR)) ∧
    ∫ w : W, pR⁻¹ * ∑ j, h (w.2 j) ∂((Measure.pi νL).prod (Measure.pi νR)) = ∫ x, h x ∂(mixM νR) := by
  obtain ⟨a, b⟩ := int_avg_ni νR hh
  obtain ⟨c, d⟩ := int_comp_eval_snd (Measure.pi νL) (Measure.pi νR) a
  exact ⟨c, d.trans b⟩

lemma integrable_Mw_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hL : P.PL = mixM νL) (hR : P.PR = mixM νR) (q : ℕ)
    (hm4L : Integrable (fun ξ => g0sq P.FL ξ ^ (4 * (q + 1))) P.PL)
    (hm4R : Integrable (fun ς => g0sq P.FR ς ^ (4 * (q + 1))) P.PR) :
    Integrable (fun w : W => P.Mw V q w) ((Measure.pi νL).prod (Measure.pi νR)) ∧ ∫ w : W, P.Mw V q w ∂((Measure.pi νL).prod (Measure.pi νR)) ≤ P.MwAnn V Q q := by
  set N := 4 * (q + 1)
  obtain ⟨h1, i1⟩ := avg_fst_ni νL νR (hL ▸ hm4L)
  obtain ⟨h2, i2⟩ := avg_snd_ni νL νR (hR ▸ hm4R)
  rw [← hL] at i1
  rw [← hR] at i2
  have hdom : Integrable (fun w : W =>
      P.aM V q + bM q * 2 ^ N * (nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N +
        Q.α⁻¹ ^ N * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N))) ((Measure.pi νL).prod (Measure.pi νR)) :=
    (integrable_const _).add ((h1.add (h2.const_mul _)).const_mul _)
  have hpt : ∀ w : W, P.Mw V q w ≤
      P.aM V q + bM q * 2 ^ N * (nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N +
        Q.α⁻¹ ^ N * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N)) := fun w => by
    have hM := P.Mw_le V (Q := Q) q w
    have hc := P.c0w_pow_le V (Q := Q) N w
    have e2N : 2 * N = 8 * (q + 1) := by omega
    rw [e2N] at hc
    have hb0 : 0 ≤ bM q := by unfold bM; positivity
    have := mul_le_mul_of_nonneg_left hc hb0
    nlinarith
  have hMwi : Integrable (fun w : W => P.Mw V q w) ((Measure.pi νL).prod (Measure.pi νR)) :=
    hdom.mono' (P.continuous_Mw V q).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (P.Mw_nonneg V H q w)]; exact hpt w)
  refine ⟨hMwi, (integral_mono hMwi hdom hpt).trans (le_of_eq ?_)⟩
  have e1 := integral_add (integrable_const (P.aM V q)) ((h1.add (h2.const_mul (Q.α⁻¹ ^ N))).const_mul (bM q * 2 ^ N))
  have e2 := integral_add h1 (h2.const_mul (Q.α⁻¹ ^ N))
  simp only [Pi.add_apply] at e1 e2
  rw [e1, integral_const, probReal_univ, one_smul, integral_const_mul (bM q * 2 ^ N), e2,
    integral_const_mul (Q.α⁻¹ ^ N), i1, i2]
  rfl

lemma BO2_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hL : P.PL = mixM νL) (hR : P.PR = mixM νR) (o : Frozen.Obs Sp) (Cζ : ℝ) (q : ℕ)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR) :
    Integrable (P.BO2 V o Cζ q) ((Measure.pi νL).prod (Measure.pi νR)) ∧ MemLp (P.BO2 V o Cζ q) 2 ((Measure.pi νL).prod (Measure.pi νR)) ∧
    ∫ w, P.BO2 V o Cζ q w ^ 2 ∂((Measure.pi νL).prod (Measure.pi νR)) ≤ P.DCO2 V Q o Cζ q := by
  set N := 8 * (q + 1) with hN
  obtain ⟨jL, eL⟩ := avg_fst_ni νL νR (hL ▸ mNL)
  obtain ⟨jR, eR⟩ := avg_snd_ni νL νR (hR ▸ mNR)
  rw [← hL] at eL
  rw [← hR] at eR
  set a0 := 128 * |o.Φ 0| ^ 4 + 256 * Cζ ^ 4 * P.aM V q ^ 2
  set b0 := 256 * Cζ ^ 4 * bM q ^ 2 * 2 ^ N
  set fL : W → ℝ := fun w => nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N
  set fR : W → ℝ := fun w => pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N
  have eDw : ∀ w, P.DO2 V Q o Cζ q w = a0 + b0 * (fL w + Q.α⁻¹ ^ N * fR w) := fun _ => rfl
  have i2 : Integrable (fun w => b0 * (fL w + Q.α⁻¹ ^ N * fR w)) ((Measure.pi νL).prod (Measure.pi νR)) := (jL.add (jR.const_mul _)).const_mul b0
  have iD : Integrable (P.DO2 V Q o Cζ q) ((Measure.pi νL).prod (Measure.pi νR)) :=
    ((integrable_const a0).add i2).congr (ae_of_all _ fun w => (eDw w).symm)
  have eD : ∫ w, P.DO2 V Q o Cζ q w ∂((Measure.pi νL).prod (Measure.pi νR)) = P.DCO2 V Q o Cζ q := by
    rw [integral_congr_ae (ae_of_all _ eDw), integral_add (integrable_const _) i2,
      integral_const_mul b0, integral_add jL (jR.const_mul _), integral_const_mul (Q.α⁻¹ ^ N)]
    simp only [fL, fR]
    rw [eL, eR]
    simp only [DCO2, a0, b0, probReal_univ, integral_const, smul_eq_mul, one_mul, hN]
  have hBc : Continuous (P.BO2 (ι := ι) (κ := κ) V o Cζ q) := by
    unfold BO2
    exact continuous_const.mul (continuous_const.add (continuous_const.mul (P.continuous_Mw V q)))
  have hB2_int : Integrable (fun w => P.BO2 V o Cζ q w ^ 2) ((Measure.pi νL).prod (Measure.pi νR)) :=
    iD.mono' (hBc.pow 2).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact P.BO2_sq_le V H o Cζ q w)
  have hB2 : MemLp (P.BO2 V o Cζ q) 2 ((Measure.pi νL).prod (Measure.pi νR)) :=
    (memLp_two_iff_integrable_sq hBc.aestronglyMeasurable).2 hB2_int
  refine ⟨hB2.integrable one_le_two, hB2, ?_⟩
  rw [← eD]
  exact integral_mono hB2_int iD (P.BO2_sq_le V H o Cζ q)

/-- The constant of `obs_L2_transfer_ann_fam_ni`: that of `CObsL2` for the zero observable, with `48 M₄` for `3 m₄`. -/
noncomputable def CObsL2N (Q : Consts ι κ) (Cζ : ℝ) (q : ℕ) (M4L M4R : ℝ) : ℝ :=
  let R := Cζ * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1)))
  let K1 := P.Ko V Q 1
  let a1 := (P.L0E V Q + P.L1E V Q * (Real.exp K1 + 1)) * (2 * R)
  let a2 := P.L1E V Q * (Real.exp K1 + 1) * (2 * R)
  let vL := vS2 P.FL P.PL V.QR (-V.χR)
  let vR := vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))
  P.KVar V Q 1 * R ^ 2 + 2 * a1 ^ 2 + 4 * a2 ^ 2 * (vL + Q.α * vR) +
    Real.sqrt (48 * (M4L + Q.α ^ 2 * M4R)) * Real.sqrt (P.DCO2 V Q zeroObs Cζ q)

/-- **Annealed `L²` transfer in `s` for observables depending on the row inputs**:
`E_{w,g}[(ζ_w(x_s) − E_g ζ_w(x_0))²] ≤ CObsL2(0)/n`, with the constant of the zero observable, for every `s ∈ [0, 1]`.
The bounds on `∇ζ_w`, `∇²ζ_w` are uniform in `w`; nothing is assumed on `ζ_w(0)`. -/
theorem obs_L2_transfer_ann_fam_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hL : P.PL = mixM νL) (hR : P.PR = mixM νR)
    (hA : S.A.Nonempty) (hV : P.Φ V = V) (o : W → Frozen.Obs Sp)
    (hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    {M4L M4R : ℝ}
    (h4L : ∀ i, ∫ x, (g0sq P.FL x - ∫ y, g0sq P.FL y ∂P.PL) ^ 4 ∂(νL i) ≤ M4L)
    (h4R : ∀ j, ∫ x, (g0sq P.FR x - ∫ y, g0sq P.FR y ∂P.PR) ^ 4 ∂(νR j) ≤ M4R)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let γ := gaussPi (NC ι κ K + 1)
    let μ0 : W → ℝ := fun w => ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂γ
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - μ0 x.1) ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - μ0 x.1) ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) ≤
      P.CObsL2N V Q Cζ q M4L M4R / nR := by
  intro γ μ0
  have := P.pL
  have := P.pR
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hpn : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
  set μL := Measure.pi νL
  set μR := Measure.pi νR
  set μW := μL.prod μR
  set F : ℝ → W × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun t x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))
  have hFc : ∀ t, Continuous (F t) := fun t => hoc.comp (continuous_fst.prodMk (P.continuous_Xs V t))
  -- Moments of `g0sq`
  have g0L : ∀ ξ, 0 ≤ g0sq P.FL ξ := fun ξ => sq_nonneg _
  have g0R : ∀ ς, 0 ≤ g0sq P.FR ς := fun ς => sq_nonneg _
  have mL2 : MemLp (g0sq P.FL) 2 P.PL :=
    memLp_two_of_pow (continuous_g0sq P.FL).aestronglyMeasurable g0L (by omega) mNL
  have mR2 : MemLp (g0sq P.FR) 2 P.PR :=
    memLp_two_of_pow (continuous_g0sq P.FR).aestronglyMeasurable g0R (by omega) mNR
  have mL4 : MemLp (g0sq P.FL) 4 P.PL :=
    memLp_four_of (continuous_g0sq P.FL).aestronglyMeasurable
      (integrable_pow_of_le (continuous_g0sq P.FL).aestronglyMeasurable g0L (by omega) mNL)
  have mR4 : MemLp (g0sq P.FR) 4 P.PR :=
    memLp_four_of (continuous_g0sq P.FR).aestronglyMeasurable
      (integrable_pow_of_le (continuous_g0sq P.FR).aestronglyMeasurable g0R (by omega) mNR)
  obtain ⟨hBi, hB2, hBB⟩ := P.BO2_ni V νL νR H hL hR zeroObs Cζ q mNL mNR
  have hB0 : ∀ w, 0 ≤ P.BO2 V zeroObs Cζ q w := P.BO2_nonneg V H zeroObs Cζ q
  have hμ0_meas : AEStronglyMeasurable μ0 μW := (hFc 0).aestronglyMeasurable.integral_prod_right'
  set L : W → ℝ := fun w => ∫ g, (F s (w, g) - μ0 w) ^ 2 ∂γ
  -- the crude bound, through the shift
  have hcrude : ∀ w, L w ≤ P.BO2 V zeroObs Cζ q w := fun w => by
    have h := P.obs_L2_crude V H w hs (obsSh (o w)) hC q (h1 w)
    dsimp only at h
    rw [P.L2_obsSh V w (o w) s, P.BO2_obsSh V (o w) Cζ q w] at h
    exact h
  have hdiff_meas : AEStronglyMeasurable
      (fun x : W × (Fin (NC ι κ K + 1) → ℝ) => (F s x - μ0 x.1) ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) :=
    ((hFc s).aestronglyMeasurable.sub hμ0_meas.comp_fst).pow 2
  have hint : Integrable (fun x => (F s x - μ0 x.1) ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) := by
    refine (integrable_prod_iff hdiff_meas).2 ⟨ae_of_all _ fun w => ?_, ?_⟩
    · have hi1 := P.integrable_obs_w V w (o w) s
      have hf2 : Integrable (fun g => F s (w, g) ^ 2) γ :=
        (((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) (o w).p0).pow 2).integrable
          ((((hFc s).comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable)
      have : (fun g => (F s (w, g) - μ0 w) ^ 2) = fun g => F s (w, g) ^ 2 - 2 * μ0 w * F s (w, g) + μ0 w ^ 2 := by
        ext g; ring
      show Integrable (fun g => (F s (w, g) - μ0 w) ^ 2) γ
      rw [this]
      exact (hf2.sub (hi1.const_mul _)).add (integrable_const _)
    · refine hBi.mono' hdiff_meas.norm.integral_prod_right' (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
      have heq : (∫ g, ‖(F s (w, g) - μ0 w) ^ 2‖ ∂γ) = L w :=
        integral_congr_ae (ae_of_all _ fun g => by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
      rw [heq]; exact hcrude w
  have e0 : ∫ x, (F s x - μ0 x.1) ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) = ∫ w, L w ∂μW := integral_prod _ hint
  have hLi : Integrable L μW := hint.integral_prod_left
  -- `E δ² = O(1/n)`
  obtain ⟨dL, dL'⟩ := int_devSum_sq_ni P.FL νL V.QR (-V.χR) V.sokL (hL ▸ mL2)
  obtain ⟨dR, dR'⟩ := int_devSum_sq_ni P.FR νR (P.α • V.QL) (-(P.α • V.χL)) (V.sokR P.α) (hR ▸ mR2)
  have dL1 := integrable_devSum_ni P.FL νL V.QR (-V.χR) V.sokL (hL ▸ mL2)
  rw [← hL] at dL dL' dL1
  have dR1 := integrable_devSum_ni P.FR νR (P.α • V.QL) (-(P.α • V.χL)) (V.sokR P.α) (hR ▸ mR2)
  rw [← hR] at dR dR' dR1
  obtain ⟨k1, k1'⟩ := int_comp_eval_fst μL μR dL
  obtain ⟨k2, k2'⟩ := int_comp_eval_snd μL μR dR
  obtain ⟨k1L, _⟩ := int_comp_eval_fst μL μR dL1
  obtain ⟨k2R, _⟩ := int_comp_eval_snd μL μR dR1
  have hδ_am : AEStronglyMeasurable (fun w : W => P.δw V w ^ 2) μW :=
    (k1L.add k2R).aestronglyMeasurable.pow 2
  have h12 : Integrable (fun w : W => 2 * devSum P.FL P.PL V.QR (-V.χR) w.1 ^ 2 +
      2 * devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ^ 2) μW :=
    (k1.const_mul 2).add (k2.const_mul 2)
  have hδ2b : ∀ w : W, P.δw V w ^ 2 ≤ 2 * devSum P.FL P.PL V.QR (-V.χR) w.1 ^ 2 +
      2 * devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ^ 2 := fun w => by
    unfold δw
    nlinarith [sq_nonneg (devSum P.FL P.PL V.QR (-V.χR) w.1 -
      devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2)]
  have hδ2i : Integrable (fun w : W => P.δw V w ^ 2) μW :=
    h12.mono' hδ_am (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hδ2b w)
  set vL := vS2 P.FL P.PL V.QR (-V.χR)
  set vR := vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))
  have hδ2 : ∫ w, P.δw V w ^ 2 ∂μW ≤ 2 * (vL + Q.α * vR) / nR := by
    refine (integral_mono hδ2i h12 hδ2b).trans ?_
    rw [integral_add (k1.const_mul 2) (k2.const_mul 2), integral_const_mul, integral_const_mul, k1', k2']
    have hvR : vR / pR = Q.α * vR / nR := by rw [hpn]; field_simp
    rw [hvR] at dR'
    have : 2 * (vL / nR) + 2 * (Q.α * vR / nR) = 2 * (vL + Q.α * vR) / nR := by ring
    linarith
  -- Bad event
  set E : Set W :=
    {w | 1 ≤ |dev P.PL (g0sq P.FL) w.1|} ∪ {w | 1 ≤ |dev P.PR (g0sq P.FR) w.2|}
  have hEm : MeasurableSet E := by
    have c1 : Continuous fun w : W => |dev P.PL (g0sq P.FL) w.1| := by
      unfold dev
      exact ((continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_g0sq P.FL).comp
        ((continuous_apply i).comp continuous_fst))).sub continuous_const).abs
    have c2 : Continuous fun w : W => |dev P.PR (g0sq P.FR) w.2| := by
      unfold dev
      exact ((continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_g0sq P.FR).comp
        ((continuous_apply i).comp continuous_snd))).sub continuous_const).abs
    exact (measurableSet_le measurable_const c1.measurable).union (measurableSet_le measurable_const c2.measurable)
  set m4L := M4L
  set m4R := M4R
  have hm4L : 0 ≤ m4L :=
    (integral_nonneg fun _ => (even_two_mul 2).pow_nonneg _).trans (h4L (Classical.arbitrary ι))
  have hm4R : 0 ≤ m4R :=
    (integral_nonneg fun _ => (even_two_mul 2).pow_nonneg _).trans (h4R (Classical.arbitrary κ))
  have f4L : ∫ ξ, dev P.PL (g0sq P.FL) ξ ^ 4 ∂μL ≤ 48 * M4L / nR ^ 2 := by
    have h := dev_four_le_ni νL (continuous_g0sq P.FL).measurable (fun i => memLp_of_mixM νL (hL ▸ mL4) i)
      (hL ▸ mL4.integrable (by norm_num)) (M4 := M4L) (by rw [← hL]; exact h4L)
    rw [← hL] at h; exact h
  have f4R : ∫ ς, dev P.PR (g0sq P.FR) ς ^ 4 ∂μR ≤ 48 * M4R / pR ^ 2 := by
    have h := dev_four_le_ni νR (continuous_g0sq P.FR).measurable (fun i => memLp_of_mixM νR (hR ▸ mR4) i)
      (hR ▸ mR4.integrable (by norm_num)) (M4 := M4R) (by rw [← hR]; exact h4R)
    rw [← hR] at h; exact h
  have iL4 : Integrable (fun ξ => dev P.PL (g0sq P.FL) ξ ^ 4) μL :=
    Frozen.integrable_pow4 (memLp_dev4_ni νL P.PL (fun i => memLp_of_mixM νL (hL ▸ mL4) i))
  have iR4 : Integrable (fun ς => dev P.PR (g0sq P.FR) ς ^ 4) μR :=
    Frozen.integrable_pow4 (memLp_dev4_ni νR P.PR (fun i => memLp_of_mixM νR (hR ▸ mR4) i))
  obtain ⟨n1, n1'⟩ := int_comp_eval_fst μL μR iL4
  obtain ⟨n2, n2'⟩ := int_comp_eval_snd μL μR iR4
  have hE : μW.real E ≤ 48 * (m4L + Q.α ^ 2 * m4R) / nR ^ 2 := by
    rw [← integral_indicator_one hEm]
    have hpt : ∀ w, E.indicator (fun _ => (1 : ℝ)) w ≤
        dev P.PL (g0sq P.FL) w.1 ^ 4 + dev P.PR (g0sq P.FR) w.2 ^ 4 := fun w => by
      have a : 0 ≤ dev P.PL (g0sq P.FL) w.1 ^ 4 := (even_two_mul 2).pow_nonneg _
      have b : 0 ≤ dev P.PR (g0sq P.FR) w.2 ^ 4 := (even_two_mul 2).pow_nonneg _
      have aa : |dev P.PL (g0sq P.FL) w.1| ^ 4 = dev P.PL (g0sq P.FL) w.1 ^ 4 := (even_two_mul 2).pow_abs _
      have bb : |dev P.PR (g0sq P.FR) w.2| ^ 4 = dev P.PR (g0sq P.FR) w.2 ^ 4 := (even_two_mul 2).pow_abs _
      by_cases hw : w ∈ E
      · rw [Set.indicator_of_mem hw]
        rcases hw with h | h
        · have h' : (1 : ℝ) ≤ |dev P.PL (g0sq P.FL) w.1| ^ 4 := one_le_pow₀ h; linarith
        · have h' : (1 : ℝ) ≤ |dev P.PR (g0sq P.FR) w.2| ^ 4 := one_le_pow₀ h; linarith
      · rw [Set.indicator_of_notMem hw]; linarith
    have n12 : Integrable (fun w : W =>
        dev P.PL (g0sq P.FL) w.1 ^ 4 + dev P.PR (g0sq P.FR) w.2 ^ 4) μW := n1.add n2
    refine (integral_mono ((integrable_const (1 : ℝ)).indicator hEm) n12 hpt).trans ?_
    rw [integral_add n1 n2, n1', n2']
    have : 48 * m4R / pR ^ 2 = 48 * Q.α ^ 2 * m4R / nR ^ 2 := by rw [hpn]; field_simp
    rw [this] at f4R
    have : 48 * m4L / nR ^ 2 + 48 * Q.α ^ 2 * m4R / nR ^ 2 = 48 * (m4L + Q.α ^ 2 * m4R) / nR ^ 2 := by ring
    linarith
  -- Pointwise assembly
  set R := Cζ * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1)))
  set K1 := P.Ko V Q 1
  set a1 := (P.L0E V Q + P.L1E V Q * (Real.exp K1 + 1)) * (2 * R)
  set a2 := P.L1E V Q * (Real.exp K1 + 1) * (2 * R)
  have hKV0 : 0 ≤ P.KVar V Q 1 := by
    have ⟨ξ₀⟩ : Nonempty ΞL := by
      by_contra h; rw [not_nonempty_iff] at h
      have := P.pL.measure_univ; simp [Set.univ_eq_empty_iff.2 h] at this
    have ⟨ς₀⟩ : Nonempty ΞR := by
      by_contra h; rw [not_nonempty_iff] at h
      have := P.pR.measure_univ; simp [Set.univ_eq_empty_iff.2 h] at this
    have : 0 ≤ P.G0 V := by
      rw [← P.G0C_inst (V := V) (ξ := fun _ => ξ₀) (ς := fun _ => ς₀) H.hα]
      exact Mask.G0C_nonneg _
    unfold KVar; positivity
  set G : W → ℝ := fun w =>
    (P.KVar V Q 1 * R ^ 2 + 2 * a1 ^ 2) / nR + 2 * a2 ^ 2 * P.δw V w ^ 2
  have hG0 : ∀ w, 0 ≤ G w := fun w => by simp only [G]; positivity
  have hpt : ∀ w, L w ≤ G w + E.indicator (P.BO2 V zeroObs Cζ q) w := fun w => by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      have := hG0 w
      have := hcrude w
      linarith
    · rw [Set.indicator_of_notMem hw, add_zero]
      simp only [E, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hw
      exact P.obs_L2_E1 V H hA hV ⟨hw.1.le, hw.2.le⟩ hs (o w) hC q (h1 w) (h2 w)
  have hGi : Integrable G μW := (integrable_const _).add (hδ2i.const_mul _)
  have hind : Integrable (E.indicator (P.BO2 V zeroObs Cζ q)) μW := hBi.indicator hEm
  have hrhs : Integrable (fun w => G w + E.indicator (P.BO2 V zeroObs Cζ q) w) μW := hGi.add hind
  have hCS := integral_indicator_le_sqrt μW hEm hB0 hB2
  refine ⟨hint, ?_⟩
  rw [e0]
  refine (integral_mono hLi hrhs hpt).trans ?_
  rw [integral_add hGi hind]
  have eG : ∫ w, G w ∂μW = (P.KVar V Q 1 * R ^ 2 + 2 * a1 ^ 2) / nR + 2 * a2 ^ 2 * ∫ w, P.δw V w ^ 2 ∂μW := by
    simp only [G]
    rw [integral_add (integrable_const _) (hδ2i.const_mul _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
  rw [eG]
  have hE' : Real.sqrt (μW.real E) ≤ Real.sqrt (48 * (m4L + Q.α ^ 2 * m4R)) / nR := by
    have hv : 0 ≤ 48 * (m4L + Q.α ^ 2 * m4R) := by positivity
    rw [← Real.sqrt_sq hn.le, ← Real.sqrt_div hv]
    exact Real.sqrt_le_sqrt hE
  have hD' : Real.sqrt (∫ w, P.BO2 V zeroObs Cζ q w ^ 2 ∂μW) ≤ Real.sqrt (P.DCO2 V Q zeroObs Cζ q) :=
    Real.sqrt_le_sqrt hBB
  have t1 := mul_le_mul_of_nonneg_left hδ2 (by positivity : (0 : ℝ) ≤ 2 * a2 ^ 2)
  have t2 := mul_le_mul hE' hD' (Real.sqrt_nonneg _) (by positivity)
  have eC : (P.KVar V Q 1 * R ^ 2 + 2 * a1 ^ 2) / nR + 2 * a2 ^ 2 * (2 * (vL + Q.α * vR) / nR) +
      Real.sqrt (48 * (m4L + Q.α ^ 2 * m4R)) / nR * Real.sqrt (P.DCO2 V Q zeroObs Cζ q) =
      P.CObsL2N V Q Cζ q M4L M4R / nR := by
    simp only [CObsL2N, R, K1, a1, a2, vL, vR, m4L, m4R]
    ring
  linarith

/-- `x ↦ ζ_w(x_t)²` is integrable, given `E_w ζ_w(0)² < ∞`. -/
lemma integrable_F2_fam_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hL : P.PL = mixM νL) (hR : P.PR = mixM νR) (o : W → Frozen.Obs Sp)
    (hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) ((Measure.pi νL).prod (Measure.pi νR)))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2)) ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) := by
  set γ := gaussPi (NC ι κ K + 1)
  have hFc : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2)) :=
    hoc.comp (continuous_fst.prodMk (P.continuous_Xs V t))
  have hFc2 : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2)) ^ 2 := hFc.pow 2
  have := P.pL
  have := P.pR
  have hm4L := PopProb.m4_of_m8 q (continuous_g0sq P.FL) (fun _ => sq_nonneg _) mNL
  have hm4R := PopProb.m4_of_m8 q (continuous_g0sq P.FR) (fun _ => sq_nonneg _) mNR
  have hMwi := (P.integrable_Mw_ni V νL νR H hL hR q hm4L hm4R).1
  refine (integrable_prod_iff hFc2.aestronglyMeasurable).2 ⟨ae_of_all _ fun w => ?_, ?_⟩
  · exact (((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt t) (Real.sqrt (1 - t)) (o w).p0).pow 2).integrable
      ((hFc2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · have hdom : Integrable (fun w => 2 * (o w).Φ 0 ^ 2 + 2 * Cζ ^ 2 * P.Mw V q w) ((Measure.pi νL).prod (Measure.pi νR)) :=
      (h00.const_mul 2).add (hMwi.const_mul (2 * Cζ ^ 2))
    refine hdom.mono' (hFc2.norm.aestronglyMeasurable.integral_prod_right') (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
    have heq : (∫ g, ‖(o w).Φ ((P.inst V w.1 w.2).core.X (θs t g)) ^ 2‖ ∂γ) =
        ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs t g)) ^ 2 ∂γ :=
      integral_congr_ae (ae_of_all _ fun g => by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
    rw [heq]
    have := P.int_sq_obs_w V H w (o w) hC q (h1 w) ht
    simp only [sq_abs] at this
    linarith

/-- **Annealed `L²`, variance and Chebyshev tail for observables depending on the row inputs**, given
`Var_w(E_g ζ_w(x_0)) ≤ V₀/n` and `E_w ζ_w(0)² < ∞`, for every `s ∈ [0, 1]`. -/
theorem obs_L2_var_tail_ann_fam_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hL : P.PL = mixM νL) (hR : P.PR = mixM νR)
    (hA : S.A.Nonempty) (hV : P.Φ V = V) (o : W → Frozen.Obs Sp)
    (hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) ((Measure.pi νL).prod (Measure.pi νR)))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    {M4L M4R : ℝ}
    (h4L : ∀ i, ∫ x, (g0sq P.FL x - ∫ y, g0sq P.FL y ∂P.PL) ^ 4 ∂(νL i) ≤ M4L)
    (h4R : ∀ j, ∫ x, (g0sq P.FR x - ∫ y, g0sq P.FR y ∂P.PR) ^ 4 ∂(νR j) ≤ M4R)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {V₀ : ℝ}
    (hvar0 : variance (fun w : W =>
        ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))) ((Measure.pi νL).prod (Measure.pi νR)) ≤ V₀ / nR) :
    let c0 := ∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1)))
    let C := 2 * P.CObsL2N V Q Cζ q M4L M4R + 2 * V₀
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) ≤ C / nR ∧
    variance (fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) {x | t / Q.s ≤ |(o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  intro c0 C
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  set γ := gaussPi (NC ι κ K + 1)
  set μW := ((Measure.pi νL).prod (Measure.pi νR))
  set F : ℝ → W × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun t x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))
  set μ0 : W → ℝ := fun w => ∫ g, F 0 (w, g) ∂γ
  have hFc : ∀ t, Continuous (F t) := fun t => hoc.comp (continuous_fst.prodMk (P.continuous_Xs V t))
  obtain ⟨htr_int, htr_le⟩ := P.obs_L2_transfer_ann_fam_ni V νL νR H hL hR hA hV o hoc hC q h1 h2 mNL mNR h4L h4R hs
  have hF02 : Integrable (fun x => F 0 x ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) :=
    P.integrable_F2_fam_ni V νL νR H hL hR o hoc hC q h1 h00 mNL mNR ⟨le_rfl, zero_le_one⟩
  have hF0_int : Integrable (F 0) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) :=
    ((memLp_two_iff_integrable_sq (hFc 0).aestronglyMeasurable).2 hF02).integrable one_le_two
  have hc0_eq : c0 = ∫ w, μ0 w ∂μW := integral_prod _ hF0_int
  have hμ0_meas : AEStronglyMeasurable μ0 μW := (hFc 0).aestronglyMeasurable.integral_prod_right'
  have hμ0_2 : Integrable (fun w => μ0 w ^ 2) μW := by
    refine hF02.integral_prod_left.mono' (hμ0_meas.pow 2) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hm : MemLp (fun g => F 0 (w, g)) 2 γ :=
      (memLp_two_iff_integrable_sq ((hFc 0).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).2
        ((((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt 0) (Real.sqrt (1 - 0)) (o w).p0).pow 2).integrable
          ((((hFc 0).comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable))
    have hv := variance_nonneg (fun g => F 0 (w, g)) γ
    rw [variance_eq_sub hm] at hv
    have heq : ∫ g, ((fun g => F 0 (w, g)) ^ 2) g ∂γ = ∫ g, F 0 (w, g) ^ 2 ∂γ := rfl
    rw [heq] at hv
    linarith
  have hμ0_sq : Integrable (fun w => (μ0 w - c0) ^ 2) μW := by
    have hμ0_1 : Integrable μ0 μW := ((memLp_two_iff_integrable_sq hμ0_meas).2 hμ0_2).integrable one_le_two
    have : (fun w => (μ0 w - c0) ^ 2) = fun w => μ0 w ^ 2 - 2 * c0 * μ0 w + c0 ^ 2 := by ext w; ring
    rw [this]
    exact (hμ0_2.sub (hμ0_1.const_mul _)).add (integrable_const _)
  have hμ0_var_eq : ∫ w, (μ0 w - c0) ^ 2 ∂μW = variance μ0 μW := by
    rw [variance_eq_integral hμ0_meas.aemeasurable, ← hc0_eq]
  have hμ0_prod : Integrable (fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      (μ0 x.1 - c0) ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) := hμ0_sq.comp_fst γ
  have hμ0_prod_int : ∫ x, (μ0 x.1 - c0) ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) = variance μ0 μW := by
    rw [integral_prod _ hμ0_prod]
    simp only [integral_const, probReal_univ, one_smul]
    exact hμ0_var_eq
  have hrhs_sq : Integrable (fun x => 2 * (F s x - μ0 x.1) ^ 2 + 2 * (μ0 x.1 - c0) ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) :=
    (htr_int.const_mul 2).add (hμ0_prod.const_mul 2)
  have hsq_int : Integrable (fun x => (F s x - c0) ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) :=
    hrhs_sq.mono'
      (((hFc s).sub continuous_const).pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg ((F s x - μ0 x.1) - (μ0 x.1 - c0))])
  have hsq_le : ∫ x, (F s x - c0) ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) ≤ C / nR := by
    refine (integral_mono hsq_int hrhs_sq fun x => by
      nlinarith [sq_nonneg ((F s x - μ0 x.1) - (μ0 x.1 - c0))]).trans ?_
    rw [integral_add (htr_int.const_mul 2) (hμ0_prod.const_mul 2), integral_const_mul,
      integral_const_mul, hμ0_prod_int]
    have : 2 * (P.CObsL2N V Q Cζ q M4L M4R / nR) + 2 * (V₀ / nR) = C / nR := by simp only [C]; ring
    have hv : variance μ0 μW ≤ V₀ / nR := hvar0
    linarith
  have hvar_le : variance (F s) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) ≤ C / nR := by
    have hFs2 : Integrable (fun x => F s x ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) :=
      P.integrable_F2_fam_ni V νL νR H hL hR o hoc hC q h1 h00 mNL mNR hs
    have hm : MemLp (F s) 2 (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) :=
      (memLp_two_iff_integrable_sq (hFc s).aestronglyMeasurable).2 hFs2
    have hFi := hm.integrable one_le_two
    rw [variance_eq_sub hm]
    have hexp : ∫ x, (F s x - c0) ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) =
        (∫ x, F s x ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) - (∫ x, F s x ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1)))) ^ 2) +
        (∫ x, F s x ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) - c0) ^ 2 := by
      have : (fun x => (F s x - c0) ^ 2) = fun x => (F s x ^ 2 - (2 * c0) * F s x) + c0 ^ 2 := by ext x; ring
      have hsub : Integrable (fun x => F s x ^ 2 - (2 * c0) * F s x) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) :=
        hFs2.sub (hFi.const_mul (2 * c0))
      rw [this, integral_add hsub (integrable_const (c0 ^ 2)),
        integral_sub hFs2 (hFi.const_mul (2 * c0)), integral_const_mul, integral_const]
      simp only [probReal_univ, one_smul]; ring
    have heq2 : ∫ x, (F s ^ 2) x ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) = ∫ x, F s x ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) := rfl
    rw [heq2]
    nlinarith [sq_nonneg (∫ x, F s x ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) - c0)]
  refine ⟨hsq_int, hsq_le, hvar_le, fun t ht => ?_⟩
  have hsub : {x | t / Q.s ≤ |F s x - c0|} ⊆ {x | ENNReal.ofReal ((t / Q.s) ^ 2) ≤ ENNReal.ofReal ((F s x - c0) ^ 2)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (F s x - c0)]
    exact pow_le_pow_left₀ (by positivity) hx 2
  have hmk := mul_meas_ge_le_lintegral₀ (μ := ((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1)))
    (f := fun x => ENNReal.ofReal ((F s x - c0) ^ 2))
    (((((hFc s).sub continuous_const).pow 2).measurable.ennreal_ofReal).aemeasurable)
    (ENNReal.ofReal ((t / Q.s) ^ 2))
  have hlint : ∫⁻ x, ENNReal.ofReal ((F s x - c0) ^ 2) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) =
      ENNReal.ofReal (∫ x, (F s x - c0) ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1)))) :=
    (ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hpos : (0 : ENNReal) < ENNReal.ofReal ((t / Q.s) ^ 2) :=
    ENNReal.ofReal_pos.2 (sq_pos_of_pos (div_pos ht hs0))
  have hne : ENNReal.ofReal ((t / Q.s) ^ 2) ≠ 0 := hpos.ne'
  have htop : ENNReal.ofReal ((t / Q.s) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) {x | t / Q.s ≤ |F s x - c0|}
      ≤ (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) {x | ENNReal.ofReal ((t / Q.s) ^ 2) ≤ ENNReal.ofReal ((F s x - c0) ^ 2)} :=
        measure_mono hsub
    _ ≤ (∫⁻ x, ENNReal.ofReal ((F s x - c0) ^ 2) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1)))) / ENNReal.ofReal ((t / Q.s) ^ 2) := by
        rwa [ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl htop), mul_comm]
    _ = ENNReal.ofReal (∫ x, (F s x - c0) ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1)))) / ENNReal.ofReal ((t / Q.s) ^ 2) := by rw [hlint]
    _ ≤ ENNReal.ofReal (C / nR) / ENNReal.ofReal ((t / Q.s) ^ 2) :=
        ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hsq_le) _
    _ = ENNReal.ofReal ((C / nR) / (t / Q.s) ^ 2) := by
        rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos (div_pos ht hs0))]
    _ = ENNReal.ofReal (C / t ^ 2) := by
        congr 1; rw [div_pow, Q.s_sq]; field_simp

end PopProb

end TransferNI

end FrozenCGMT.MSR
