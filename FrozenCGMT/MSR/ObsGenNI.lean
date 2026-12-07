/-
**`thm:sgd` conditionally on the masks: `thm:obs` with general `M₁, M₂`** (annealed over independent,
non-identically distributed row inputs and `X`).

`obs_gen_ann_ni` is `obs_gen_ann` (`MSR/ObsGenAnn`) for row inputs with laws `ν_i`, `ν'_j` whose mixtures are the
population laws (`P.PL = mixM νL`, `P.PR = mixM νR`). Its ingredients are the `NI` versions of `Wt_L4_ann`,
`eχC_L2_ann`, `eΔC_L2_ann`, `WeΔC_L2_ann`, built on `order_L2_ann_ni` (`MSR/OrderL2NI`). The fourth moments of
`‖∇f(0; ξ)‖²` enter row by row (`M4L`, `M4R`).
-/
import FrozenCGMT.MSR.OrderL2NI
import FrozenCGMT.MSR.ObsGenAnn

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (fro Consts)

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)
  (νL : ι → Measure ΞL) (νR : κ → Measure ΞR) [∀ i, IsProbabilityMeasure (νL i)] [∀ j, IsProbabilityMeasure (νR j)]

/-- **Annealed `L⁴` bound on `W`**: `E_{w,g} Wt⁴ ≤ MW4` for every `s ∈ [0, 1]`. -/
theorem Wt_L4_ann_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hL : P.PL = mixM νL) (hR : P.PR = mixM νR)
    (m4L : Integrable (fun ξ => g0sq P.FL ξ ^ 4) P.PL)
    (m4R : Integrable (fun ς => g0sq P.FR ς ^ 4) P.PR) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun q => Mask.Wt (P.inst V q.1.1 q.1.2).core (θs s q.2) ^ 4) (PJN νL νR (NC ι κ K)) ∧
      ∫ q, Mask.Wt (P.inst V q.1.1 q.1.2).core (θs s q.2) ^ 4 ∂(PJN νL νR (NC ι κ K)) ≤ P.MW4 V Q := by
  have := P.pL; have := P.pR
  set μL := Measure.pi νL
  set μR := Measure.pi νR
  set μW := μL.prod μR
  set γ := gaussPi (NC ι κ K + 1)
  have hWc : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      Mask.Wt (P.inst V q.1.1 q.1.2).core (θs s q.2) ^ 4 :=
    ((P.continuous_WtJ V).comp (continuous_const.prodMk continuous_id)).pow 4
  obtain ⟨iDL, eL'⟩ := int_avg_ni νL (f := fun ξ => g0sq P.FL ξ ^ 4) (hL ▸ m4L)
  obtain ⟨iDR, eR'⟩ := int_avg_ni νR (f := fun ς => g0sq P.FR ς ^ 4) (hR ▸ m4R)
  rw [← hL] at eL'
  rw [← hR] at eR'
  obtain ⟨jL, eL⟩ := int_comp_eval_fst μL μR iDL
  obtain ⟨jR, eR⟩ := int_comp_eval_snd μL μR iDR
  set fL : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ 4
  set fR : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ 4
  set a0 := momC (P.A0 V) (P.G0 V) 0 P.α kR S.YL.m + 2 ^ 16
  set b0 := (2 : ℝ) ^ 16 * 8
  set D : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => a0 + b0 * (fL w + Q.α⁻¹ ^ 4 * fR w)
  have i1 : Integrable (fun w => fL w + Q.α⁻¹ ^ 4 * fR w) μW := jL.add (jR.const_mul _)
  have i2 : Integrable (fun w => b0 * (fL w + Q.α⁻¹ ^ 4 * fR w)) μW := i1.const_mul b0
  have iD : Integrable D μW := (integrable_const a0).add i2
  have eD : ∫ w, D w ∂μW = P.MW4 V Q := by
    simp only [D]
    rw [integral_add (integrable_const a0) i2, integral_const_mul b0,
      integral_add jL (jR.const_mul _), integral_const_mul (Q.α⁻¹ ^ 4)]
    simp only [fL, fR]
    rw [eL, eR, eL', eR']
    simp only [MW4, a0, b0, probReal_univ, integral_const, smul_eq_mul, one_mul]
  have hpt : ∀ w, ∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 4 ∂γ ≤ D w := fun w => by
    have h1 := P.moment_w V H.hα w hs
    have hc0 : 0 ≤ P.c0w V w := by unfold c0w; positivity
    have h2 := momC_le (P.A0 V) (P.G0 V) (P.c0w V w) P.α kR S.YL.m hc0
    have h3 := P.c0w_pow8_le V (Q := Q) w
    simp only [D, a0, b0]; linarith
  have hi : Integrable (fun q => Mask.Wt (P.inst V q.1.1 q.1.2).core (θs s q.2) ^ 4) (PJN νL νR (NC ι κ K)) := by
    refine (integrable_prod_iff hWc.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun w =>
      (Mask.pg_Wt_s (P.inst V w.1 w.2).core s 4).integrable
        (Mask.continuous_Wt_s (P.inst V w.1 w.2).core s 4).aestronglyMeasurable, ?_⟩
    refine iD.mono' hWc.norm.aestronglyMeasurable.integral_prod_right' (Filter.Eventually.of_forall fun w => ?_)
    have hnn : ∀ g, 0 ≤ Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 4 := fun _ => by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
    have e1 : ∀ g, ‖Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 4‖ =
        Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 4 := fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn g)]
    simp_rw [e1]
    exact hpt w
  refine ⟨hi, ?_⟩
  rw [show PJN νL νR (NC ι κ K) = μW.prod γ from rfl, integral_prod _ hi, ← eD]
  exact integral_mono hi.integral_prod_left iD hpt

/-- Constant for `E eχC² ≤ Cχ2N / n` (non-identically distributed rows). -/
noncomputable def Cχ2N (Q : Consts ι κ) (M4L M4R : ℝ) : ℝ :=
  2 * (∑ a : K, ∑ b : K, P.CL2N V Q (3, a, b) M4L M4R) + 2 * Q.α ^ 2 * (∑ a : K, ∑ b : K, P.CL2N V Q (2, a, b) M4L M4R)

/-- Constant for `E eΔC² ≤ CΔ2N / n` (non-identically distributed rows). -/
noncomputable def CΔ2N (Q : Consts ι κ) (M4L M4R : ℝ) : ℝ :=
  2 * (∑ a : K, ∑ b : K, P.CL2N V Q (1, a, b) M4L M4R) + 2 * Q.α ^ 2 * (∑ a : K, ∑ b : K, P.CL2N V Q (0, a, b) M4L M4R)

/-- **Annealed `L²` bound on `eχC`**: `E_{w,g} eχC² ≤ Cχ2 / n`. -/
theorem eχC_L2_ann_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (hL : P.PL = mixM νL) (hR : P.PR = mixM νR) (hA : S.A.Nonempty)
    (hV : P.Φ V = V) (m8L : Integrable (fun ξ => g0sq P.FL ξ ^ 8) P.PL)
    (m8R : Integrable (fun ς => g0sq P.FR ς ^ 8) P.PR)
    {M4L M4R : ℝ}
    (h4L : ∀ i, ∫ x, (g0sq P.FL x - ∫ y, g0sq P.FL y ∂P.PL) ^ 4 ∂(νL i) ≤ M4L)
    (h4R : ∀ j, ∫ x, (g0sq P.FR x - ∫ y, g0sq P.FR y ∂P.PR) ^ 4 ∂(νR j) ≤ M4R) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun q => Mask.eχC (P.inst V q.1.1 q.1.2).coords
        (Mask.Gcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2)) ^ 2) (PJN νL νR (NC ι κ K)) ∧
      ∫ q, Mask.eχC (P.inst V q.1.1 q.1.2).coords
        (Mask.Gcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2)) ^ 2 ∂(PJN νL νR (NC ι κ K)) ≤ P.Cχ2N V Q M4L M4R / nR := by
  have hL2 := fun i => P.order_L2_ann_ni V νL νR H hL hR hA hV m8L m8R h4L h4R i hs
  have i3 : Integrable (fun q => ∑ a : K, ∑ b : K,
      (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (3, a, b) (θs s q.2) - tgtV V (3, a, b)) ^ 2) (PJN νL νR (NC ι κ K)) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hL2 (3, a, b)).1
  have i2 : Integrable (fun q => ∑ a : K, ∑ b : K,
      (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (2, a, b) (θs s q.2) - tgtV V (2, a, b)) ^ 2) (PJN νL νR (NC ι κ K)) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hL2 (2, a, b)).1
  have idom := (i3.const_mul 2).add (i2.const_mul (2 * Q.α ^ 2))
  have hc : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      Mask.eχC (P.inst V q.1.1 q.1.2).coords (Mask.Gcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2)) ^ 2 :=
    ((P.continuous_eχCJ V).comp (continuous_const.prodMk continuous_id)).pow 2
  have hi : Integrable (fun q => Mask.eχC (P.inst V q.1.1 q.1.2).coords
      (Mask.Gcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2)) ^ 2) (PJN νL νR (NC ι κ K)) :=
    idom.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact P.eχC_sq_le V Q H q.1 (θs s q.2))
  refine ⟨hi, (integral_mono hi idom fun q => P.eχC_sq_le V Q H q.1 (θs s q.2)).trans ?_⟩
  change ∫ q, (2 * ∑ a : K, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (3, a, b) (θs s q.2) - tgtV V (3, a, b)) ^ 2 +
      2 * Q.α ^ 2 * ∑ a : K, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (2, a, b) (θs s q.2) - tgtV V (2, a, b)) ^ 2) ∂(PJN νL νR (NC ι κ K)) ≤ _
  have eadd : ∫ q, (2 * ∑ a : K, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (3, a, b) (θs s q.2) - tgtV V (3, a, b)) ^ 2 +
      2 * Q.α ^ 2 * ∑ a : K, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (2, a, b) (θs s q.2) - tgtV V (2, a, b)) ^ 2) ∂(PJN νL νR (NC ι κ K)) =
      2 * (∑ a : K, ∫ q, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (3, a, b) (θs s q.2) - tgtV V (3, a, b)) ^ 2 ∂(PJN νL νR (NC ι κ K))) +
      2 * Q.α ^ 2 * (∑ a : K, ∫ q, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (2, a, b) (θs s q.2) - tgtV V (2, a, b)) ^ 2 ∂(PJN νL νR (NC ι κ K))) := by
    rw [integral_add (i3.const_mul 2) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hL2 (3, a, b)).1,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hL2 (2, a, b)).1]
  rw [eadd]
  have s3 : ∑ a : K, ∫ q, ∑ b : K,
      (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (3, a, b) (θs s q.2) - tgtV V (3, a, b)) ^ 2 ∂(PJN νL νR (NC ι κ K)) ≤
      (∑ a : K, ∑ b : K, P.CL2N V Q (3, a, b) M4L M4R) / nR := by
    rw [Finset.sum_div]
    refine sum_le_sum fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hL2 (3, a, b)).1, Finset.sum_div]
    exact sum_le_sum fun b _ => (hL2 (3, a, b)).2
  have s2 : ∑ a : K, ∫ q, ∑ b : K,
      (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (2, a, b) (θs s q.2) - tgtV V (2, a, b)) ^ 2 ∂(PJN νL νR (NC ι κ K)) ≤
      (∑ a : K, ∑ b : K, P.CL2N V Q (2, a, b) M4L M4R) / nR := by
    rw [Finset.sum_div]
    refine sum_le_sum fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hL2 (2, a, b)).1, Finset.sum_div]
    exact sum_le_sum fun b _ => (hL2 (2, a, b)).2
  unfold Cχ2N
  have hq : 0 ≤ 2 * Q.α ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left s2 hq
  linarith [show (2 * ∑ a : K, ∑ b : K, P.CL2N V Q (3, a, b) M4L M4R +
      2 * Q.α ^ 2 * ∑ a : K, ∑ b : K, P.CL2N V Q (2, a, b) M4L M4R) / nR =
      2 * ((∑ a : K, ∑ b : K, P.CL2N V Q (3, a, b) M4L M4R) / nR) +
      2 * Q.α ^ 2 * ((∑ a : K, ∑ b : K, P.CL2N V Q (2, a, b) M4L M4R) / nR) by ring]

/-- **Annealed `L²` bound on `eΔC`**: `E_{w,g} eΔC² ≤ CΔ2 / n`. -/
theorem eΔC_L2_ann_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (hL : P.PL = mixM νL) (hR : P.PR = mixM νR) (hA : S.A.Nonempty)
    (hV : P.Φ V = V) (m8L : Integrable (fun ξ => g0sq P.FL ξ ^ 8) P.PL)
    (m8R : Integrable (fun ς => g0sq P.FR ς ^ 8) P.PR)
    {M4L M4R : ℝ}
    (h4L : ∀ i, ∫ x, (g0sq P.FL x - ∫ y, g0sq P.FL y ∂P.PL) ^ 4 ∂(νL i) ≤ M4L)
    (h4R : ∀ j, ∫ x, (g0sq P.FR x - ∫ y, g0sq P.FR y ∂P.PR) ^ 4 ∂(νR j) ≤ M4R) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun q => Mask.eΔC (P.inst V q.1.1 q.1.2).coords
        (Mask.xcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2)) ^ 2) (PJN νL νR (NC ι κ K)) ∧
      ∫ q, Mask.eΔC (P.inst V q.1.1 q.1.2).coords
        (Mask.xcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2)) ^ 2 ∂(PJN νL νR (NC ι κ K)) ≤ P.CΔ2N V Q M4L M4R / nR := by
  have hL2 := fun i => P.order_L2_ann_ni V νL νR H hL hR hA hV m8L m8R h4L h4R i hs
  have i1 : Integrable (fun q => ∑ a : K, ∑ b : K,
      (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (1, a, b) (θs s q.2) - tgtV V (1, a, b)) ^ 2) (PJN νL νR (NC ι κ K)) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hL2 (1, a, b)).1
  have i0 : Integrable (fun q => ∑ a : K, ∑ b : K,
      (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (0, a, b) (θs s q.2) - tgtV V (0, a, b)) ^ 2) (PJN νL νR (NC ι κ K)) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hL2 (0, a, b)).1
  have idom := (i1.const_mul 2).add (i0.const_mul (2 * Q.α ^ 2))
  have hc : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      Mask.eΔC (P.inst V q.1.1 q.1.2).coords (Mask.xcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2)) ^ 2 :=
    ((P.continuous_eΔCJ V).comp (continuous_const.prodMk continuous_id)).pow 2
  have hi : Integrable (fun q => Mask.eΔC (P.inst V q.1.1 q.1.2).coords
      (Mask.xcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2)) ^ 2) (PJN νL νR (NC ι κ K)) :=
    idom.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact P.eΔC_sq_le V Q H q.1 (θs s q.2))
  refine ⟨hi, (integral_mono hi idom fun q => P.eΔC_sq_le V Q H q.1 (θs s q.2)).trans ?_⟩
  change ∫ q, (2 * ∑ a : K, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (1, a, b) (θs s q.2) - tgtV V (1, a, b)) ^ 2 +
      2 * Q.α ^ 2 * ∑ a : K, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (0, a, b) (θs s q.2) - tgtV V (0, a, b)) ^ 2) ∂(PJN νL νR (NC ι κ K)) ≤ _
  have eadd : ∫ q, (2 * ∑ a : K, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (1, a, b) (θs s q.2) - tgtV V (1, a, b)) ^ 2 +
      2 * Q.α ^ 2 * ∑ a : K, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (0, a, b) (θs s q.2) - tgtV V (0, a, b)) ^ 2) ∂(PJN νL νR (NC ι κ K)) =
      2 * (∑ a : K, ∫ q, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (1, a, b) (θs s q.2) - tgtV V (1, a, b)) ^ 2 ∂(PJN νL νR (NC ι κ K))) +
      2 * Q.α ^ 2 * (∑ a : K, ∫ q, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (0, a, b) (θs s q.2) - tgtV V (0, a, b)) ^ 2 ∂(PJN νL νR (NC ι κ K))) := by
    rw [integral_add (i1.const_mul 2) (i0.const_mul _), integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hL2 (1, a, b)).1,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hL2 (0, a, b)).1]
  rw [eadd]
  have s1 : ∑ a : K, ∫ q, ∑ b : K,
      (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (1, a, b) (θs s q.2) - tgtV V (1, a, b)) ^ 2 ∂(PJN νL νR (NC ι κ K)) ≤
      (∑ a : K, ∑ b : K, P.CL2N V Q (1, a, b) M4L M4R) / nR := by
    rw [Finset.sum_div]
    refine sum_le_sum fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hL2 (1, a, b)).1, Finset.sum_div]
    exact sum_le_sum fun b _ => (hL2 (1, a, b)).2
  have s0 : ∑ a : K, ∫ q, ∑ b : K,
      (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (0, a, b) (θs s q.2) - tgtV V (0, a, b)) ^ 2 ∂(PJN νL νR (NC ι κ K)) ≤
      (∑ a : K, ∑ b : K, P.CL2N V Q (0, a, b) M4L M4R) / nR := by
    rw [Finset.sum_div]
    refine sum_le_sum fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hL2 (0, a, b)).1, Finset.sum_div]
    exact sum_le_sum fun b _ => (hL2 (0, a, b)).2
  unfold CΔ2N
  have hq : 0 ≤ 2 * Q.α ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left s0 hq
  linarith [show (2 * ∑ a : K, ∑ b : K, P.CL2N V Q (1, a, b) M4L M4R +
      2 * Q.α ^ 2 * ∑ a : K, ∑ b : K, P.CL2N V Q (0, a, b) M4L M4R) / nR =
      2 * ((∑ a : K, ∑ b : K, P.CL2N V Q (1, a, b) M4L M4R) / nR) +
      2 * Q.α ^ 2 * ((∑ a : K, ∑ b : K, P.CL2N V Q (0, a, b) M4L M4R) / nR) by ring]

/-! ### Annealed `L²` bound on `W · eΔC` (`E_{w,g}[(W · eΔC)²] ≤ C_WB / n`) -/

/-- **The constant of `WeΔC_L2_ann_ni`.** Independent of `n` and `s`. -/
noncomputable def CWBN (Q : Consts ι κ) (M4L M4R : ℝ) : ℝ :=
  Real.sqrt (P.Mo V 1) * Real.sqrt (64 * kR ^ 4 * (1 + Q.α ^ 4)) *
    (Real.sqrt (18 * (((4 * Q.α + P.G0 V) * Q.φ₁ ^ 2) ^ 2 * P.MoR V 1 2)) +
      2 * (Real.exp (P.Ko V Q 1) + 1) ^ 2 * (2 * (vS2 P.FL P.PL V.QR (-V.χR) +
        Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) + 1)) +
    Real.sqrt (48 * (M4L + Q.α ^ 2 * M4R)) * Real.sqrt (P.DWB V Q)

/-- **Annealed `L²` bound on `W · eΔC`**: `E_{w,g}[(W · eΔC)²] ≤ CWB / n`, for every `s ∈ [0, 1]`. -/
theorem WeΔC_L2_ann_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (hL : P.PL = mixM νL) (hR : P.PR = mixM νR) (hA : S.A.Nonempty)
    (hV : P.Φ V = V) (m16L : Integrable (fun ξ => g0sq P.FL ξ ^ 16) P.PL)
    (m16R : Integrable (fun ς => g0sq P.FR ς ^ 16) P.PR)
    {M4L M4R : ℝ}
    (h4L : ∀ i, ∫ x, (g0sq P.FL x - ∫ y, g0sq P.FL y ∂P.PL) ^ 4 ∂(νL i) ≤ M4L)
    (h4R : ∀ j, ∫ x, (g0sq P.FR x - ∫ y, g0sq P.FR y ∂P.PR) ^ 4 ∂(νR j) ≤ M4R) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun q => (Mask.Wt (P.inst V q.1.1 q.1.2).core (θs s q.2) *
        Mask.eΔC (P.inst V q.1.1 q.1.2).coords (Mask.xcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2))) ^ 2)
        (PJN νL νR (NC ι κ K)) ∧
      ∫ q, (Mask.Wt (P.inst V q.1.1 q.1.2).core (θs s q.2) *
        Mask.eΔC (P.inst V q.1.1 q.1.2).coords (Mask.xcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2))) ^ 2
        ∂(PJN νL νR (NC ι κ K)) ≤ P.CWBN V Q M4L M4R / nR := by
  have := P.pL; have := P.pR
  have hn := nR_pos Q; have hp := pR_pos Q; have hα := Q.hα
  have hpn : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
  set μL := Measure.pi νL
  set μR := Measure.pi νR
  set μW := μL.prod μR
  set γ := gaussPi (NC ι κ K + 1)
  set f : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) → ℝ := fun q =>
    (Mask.Wt (P.inst V q.1.1 q.1.2).core (θs s q.2) *
      Mask.eΔC (P.inst V q.1.1 q.1.2).coords (Mask.xcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2))) ^ 2
  have hfc : Continuous f := (((P.continuous_WtJ V).comp (continuous_const.prodMk continuous_id)).mul
    ((P.continuous_eΔCJ V).comp (continuous_const.prodMk continuous_id))).pow 2
  -- row moments
  have g0L : ∀ ξ, 0 ≤ g0sq P.FL ξ := fun _ => sq_nonneg _
  have g0R : ∀ ς, 0 ≤ g0sq P.FR ς := fun _ => sq_nonneg _
  have cL := (continuous_g0sq P.FL).aestronglyMeasurable (μ := P.PL)
  have cR := (continuous_g0sq P.FR).aestronglyMeasurable (μ := P.PR)
  have mL : MemLp (g0sq P.FL) 2 P.PL := memLp_two_of_pow cL g0L (by norm_num) m16L
  have mR : MemLp (g0sq P.FR) 2 P.PR := memLp_two_of_pow cR g0R (by norm_num) m16R
  have mL4 : MemLp (g0sq P.FL) 4 P.PL := memLp_four_of cL (integrable_pow_of_le cL g0L (by norm_num) m16L)
  have mR4 : MemLp (g0sq P.FR) 4 P.PR := memLp_four_of cR (integrable_pow_of_le cR g0R (by norm_num) m16R)
  -- crude bound `B(w) = AWB * Mw 1 w` in `L²`
  set B : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => AWB (K := K) V Q * P.Mw V 1 w
  have hBc : Continuous B := continuous_const.mul (P.continuous_Mw V 1)
  have hB0 : ∀ w, 0 ≤ B w := fun w => mul_nonneg (AWB_nonneg (K := K) V Q) (P.Mw_nonneg V H 1 w)
  obtain ⟨iDL, eL'⟩ := int_avg_ni νL (f := fun ξ => g0sq P.FL ξ ^ 16) (hL ▸ m16L)
  obtain ⟨iDR, eR'⟩ := int_avg_ni νR (f := fun ς => g0sq P.FR ς ^ 16) (hR ▸ m16R)
  rw [← hL] at eL'
  rw [← hR] at eR'
  obtain ⟨jL, eL⟩ := int_comp_eval_fst μL μR iDL
  obtain ⟨jR, eR⟩ := int_comp_eval_snd μL μR iDR
  set fL16 : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ 16
  set fR16 : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ 16
  set D : (ι → ΞL) × (κ → ΞR) → ℝ := fun w =>
    AWB (K := K) V Q ^ 2 * (2 * P.aM V 1 ^ 2 + 2 * bM 1 ^ 2 * 2 ^ 16 * (fL16 w + Q.α⁻¹ ^ 16 * fR16 w))
  have iD1 : Integrable (fun w => fL16 w + Q.α⁻¹ ^ 16 * fR16 w) μW := jL.add (jR.const_mul _)
  have iD2 : Integrable (fun w => 2 * bM 1 ^ 2 * 2 ^ 16 * (fL16 w + Q.α⁻¹ ^ 16 * fR16 w)) μW := iD1.const_mul _
  have iD3 : Integrable (fun w => 2 * P.aM V 1 ^ 2 + 2 * bM 1 ^ 2 * 2 ^ 16 * (fL16 w + Q.α⁻¹ ^ 16 * fR16 w)) μW :=
    (integrable_const _).add iD2
  have iD : Integrable D μW := iD3.const_mul _
  have eD : ∫ w, D w ∂μW = P.DWB V Q := by
    simp only [D]
    rw [integral_const_mul (AWB (K := K) V Q ^ 2), integral_add (integrable_const _) iD2,
      integral_const_mul (2 * bM 1 ^ 2 * 2 ^ 16), integral_add jL (jR.const_mul _),
      integral_const_mul (Q.α⁻¹ ^ 16)]
    simp only [fL16, fR16]
    rw [eL, eR, eL', eR']
    simp only [DWB, probReal_univ, integral_const, smul_eq_mul, one_mul]
  have hBsq : ∀ w, B w ^ 2 ≤ D w := fun w => by
    have hM0 := P.Mw_nonneg V H 1 w
    have hM := P.Mw_le V (Q := Q) 1 w
    have hc := P.c0w_pow_le V (Q := Q) 16 w
    have e16 : (P.c0w V w ^ 16) ^ 2 = P.c0w V w ^ (2 * 16) := by ring
    have hM2 : P.Mw V 1 w ^ 2 ≤ 2 * P.aM V 1 ^ 2 + 2 * bM 1 ^ 2 * (P.c0w V w ^ 16) ^ 2 := by
      have h := pow_le_pow_left₀ hM0 hM 2
      have hsq : (P.aM V 1 + bM 1 * P.c0w V w ^ (8 * (1 + 1))) ^ 2 ≤
          2 * P.aM V 1 ^ 2 + 2 * (bM 1 * P.c0w V w ^ (8 * (1 + 1))) ^ 2 := by
        nlinarith [sq_nonneg (P.aM V 1 - bM 1 * P.c0w V w ^ (8 * (1 + 1)))]
      have h2 := h.trans hsq
      rw [show (8 * (1 + 1) : ℕ) = 16 from rfl, mul_pow] at h2
      linarith
    have hc2 : (P.c0w V w ^ 16) ^ 2 ≤ 2 ^ 16 * (fL16 w + Q.α⁻¹ ^ 16 * fR16 w) := by
      rw [e16]; exact hc
    have h3 : P.Mw V 1 w ^ 2 ≤ 2 * P.aM V 1 ^ 2 + 2 * bM 1 ^ 2 * 2 ^ 16 * (fL16 w + Q.α⁻¹ ^ 16 * fR16 w) := by
      have := mul_le_mul_of_nonneg_left hc2 (by positivity : (0:ℝ) ≤ 2 * bM 1 ^ 2)
      linarith
    simp only [B, D, mul_pow]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have hB2 : MemLp B 2 μW :=
    (memLp_two_iff_integrable_sq hBc.aestronglyMeasurable).2 (iD.mono' (hBc.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hBsq w))
  have hBi : Integrable B μW := hB2.integrable (by norm_num)
  have hBB : ∫ w, B w ^ 2 ∂μW ≤ P.DWB V Q := by
    rw [← eD]
    exact integral_mono ((memLp_two_iff_integrable_sq hBc.aestronglyMeasurable).1 hB2) iD hBsq
  -- integrability of `f` on the product space
  have hfi : Integrable f (PJN νL νR (NC ι κ K)) := by
    refine (integrable_prod_iff hfc.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun w => ?_, ?_⟩
    · have iW8 : Integrable (fun g => Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 8) γ :=
        (Mask.pg_Wt_s (P.inst V w.1 w.2).core s 8).integrable
          (Mask.continuous_Wt_s (P.inst V w.1 w.2).core s 8).aestronglyMeasurable
      exact (iW8.const_mul (AWB (K := K) V Q)).mono'
        (hfc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun g => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact P.WeΔC_sq_le V H w (θs s g))
    · refine hBi.mono' hfc.norm.aestronglyMeasurable.integral_prod_right' (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
      have e1 : ∀ g, ‖f (w, g)‖ = f (w, g) := fun g => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp_rw [e1]
      exact P.WeΔC_crude V H w hs
  refine ⟨hfi, ?_⟩
  -- `E δ² ≤ 2 (vS2_L + α vS2_R) / n`
  obtain ⟨dL, dL'⟩ := int_devSum_sq_ni P.FL νL V.QR (-V.χR) V.sokL (hL ▸ mL)
  obtain ⟨dR, dR'⟩ := int_devSum_sq_ni P.FR νR (P.α • V.QL) (-(P.α • V.χL)) (V.sokR P.α) (hR ▸ mR)
  rw [← hL] at dL dL'
  rw [← hR] at dR dR'
  obtain ⟨k1, k1'⟩ := int_comp_eval_fst μL μR dL
  obtain ⟨k2, k2'⟩ := int_comp_eval_snd μL μR dR
  have hδm : AEStronglyMeasurable (P.δw V) μW := by
    have aL := integrable_devSum_ni P.FL νL V.QR (-V.χR) V.sokL (hL ▸ mL)
    have aR := integrable_devSum_ni P.FR νR (P.α • V.QL) (-(P.α • V.χL)) (V.sokR P.α) (hR ▸ mR)
    rw [← hL] at aL
    rw [← hR] at aR
    exact (int_comp_eval_fst μL μR aL).1.aestronglyMeasurable.add (int_comp_eval_snd μL μR aR).1.aestronglyMeasurable
  have hδ2i : Integrable (fun w => P.δw V w ^ 2) μW := by
    have h2 : Integrable (fun w => 2 * devSum P.FL P.PL V.QR (-V.χR) w.1 ^ 2 +
        2 * devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ^ 2) μW := (k1.const_mul 2).add (k2.const_mul 2)
    exact h2.mono' (hδm.pow 2) (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      unfold δw
      nlinarith [sq_nonneg (devSum P.FL P.PL V.QR (-V.χR) w.1 - devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2)])
  have hδ2 : ∫ w, P.δw V w ^ 2 ∂μW ≤
      2 * (vS2 P.FL P.PL V.QR (-V.χR) + Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) / nR := by
    have h2 : Integrable (fun w => 2 * devSum P.FL P.PL V.QR (-V.χR) w.1 ^ 2 +
        2 * devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ^ 2) μW := (k1.const_mul 2).add (k2.const_mul 2)
    refine (integral_mono hδ2i h2 fun w => by
      unfold δw
      nlinarith [sq_nonneg (devSum P.FL P.PL V.QR (-V.χR) w.1 -
        devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2)]).trans ?_
    rw [integral_add (k1.const_mul 2) (k2.const_mul 2), integral_const_mul, integral_const_mul, k1', k2']
    have a2 : vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) / pR =
        Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) / nR := by rw [hpn]; field_simp
    have hR' := dR'.trans_eq a2
    have e : 2 * (vS2 P.FL P.PL V.QR (-V.χR) / nR) +
        2 * (Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) / nR) =
        2 * (vS2 P.FL P.PL V.QR (-V.χR) + Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) / nR := by ring
    linarith
  -- bad event `E` with `μW.real E ≤ C_4 / n²`
  set E : Set ((ι → ΞL) × (κ → ΞR)) := {w | 1 ≤ |dev P.PL (g0sq P.FL) w.1|} ∪ {w | 1 ≤ |dev P.PR (g0sq P.FR) w.2|}
  have hEm : MeasurableSet E := by
    have c1 : Continuous fun w : (ι → ΞL) × (κ → ΞR) => |dev P.PL (g0sq P.FL) w.1| := by
      unfold dev
      exact ((continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_g0sq P.FL).comp
        ((continuous_apply i).comp continuous_fst))).sub continuous_const).abs
    have c2 : Continuous fun w : (ι → ΞL) × (κ → ΞR) => |dev P.PR (g0sq P.FR) w.2| := by
      unfold dev
      exact ((continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_g0sq P.FR).comp
        ((continuous_apply i).comp continuous_snd))).sub continuous_const).abs
    exact (measurableSet_le measurable_const c1.measurable).union (measurableSet_le measurable_const c2.measurable)
  set m4L := M4L
  set m4R := M4R
  set μ4 := 48 * (m4L + Q.α ^ 2 * m4R)
  have hμ4 : 0 ≤ μ4 := by
    have h1 : 0 ≤ m4L :=
      (integral_nonneg fun _ => (even_two_mul 2).pow_nonneg _).trans (h4L (Classical.arbitrary ι))
    have h2 : 0 ≤ m4R :=
      (integral_nonneg fun _ => (even_two_mul 2).pow_nonneg _).trans (h4R (Classical.arbitrary κ))
    simp only [μ4]; positivity
  have f4L : ∫ ξ, dev P.PL (g0sq P.FL) ξ ^ 4 ∂μL ≤ 48 * m4L / nR ^ 2 := by
    have h := dev_four_le_ni νL (continuous_g0sq P.FL).measurable (fun i => memLp_of_mixM νL (hL ▸ mL4) i)
      (hL ▸ mL4.integrable (by norm_num)) (M4 := M4L) (by rw [← hL]; exact h4L)
    rw [← hL] at h; exact h
  have f4R : ∫ ς, dev P.PR (g0sq P.FR) ς ^ 4 ∂μR ≤ 48 * m4R / pR ^ 2 := by
    have h := dev_four_le_ni νR (continuous_g0sq P.FR).measurable (fun i => memLp_of_mixM νR (hR ▸ mR4) i)
      (hR ▸ mR4.integrable (by norm_num)) (M4 := M4R) (by rw [← hR]; exact h4R)
    rw [← hR] at h; exact h
  have iL4 : Integrable (fun ξ => dev P.PL (g0sq P.FL) ξ ^ 4) μL :=
    Frozen.integrable_pow4 (memLp_dev4_ni νL P.PL (fun i => memLp_of_mixM νL (hL ▸ mL4) i))
  have iR4 : Integrable (fun ς => dev P.PR (g0sq P.FR) ς ^ 4) μR :=
    Frozen.integrable_pow4 (memLp_dev4_ni νR P.PR (fun i => memLp_of_mixM νR (hR ▸ mR4) i))
  obtain ⟨n1, n1'⟩ := int_comp_eval_fst μL μR iL4
  obtain ⟨n2, n2'⟩ := int_comp_eval_snd μL μR iR4
  have hE : μW.real E ≤ μ4 / nR ^ 2 := by
    rw [← integral_indicator_one hEm]
    have hptE : ∀ w, E.indicator (fun _ => (1:ℝ)) w ≤
        dev P.PL (g0sq P.FL) w.1 ^ 4 + dev P.PR (g0sq P.FR) w.2 ^ 4 := fun w => by
      have a : 0 ≤ dev P.PL (g0sq P.FL) w.1 ^ 4 := (even_two_mul 2).pow_nonneg _
      have b : 0 ≤ dev P.PR (g0sq P.FR) w.2 ^ 4 := (even_two_mul 2).pow_nonneg _
      have aa : |dev P.PL (g0sq P.FL) w.1| ^ 4 = dev P.PL (g0sq P.FL) w.1 ^ 4 := (even_two_mul 2).pow_abs _
      have bb : |dev P.PR (g0sq P.FR) w.2| ^ 4 = dev P.PR (g0sq P.FR) w.2 ^ 4 := (even_two_mul 2).pow_abs _
      by_cases hw : w ∈ E
      · rw [Set.indicator_of_mem hw]
        rcases hw with h | h
        · have h' : (1:ℝ) ≤ |dev P.PL (g0sq P.FL) w.1| ^ 4 := one_le_pow₀ h; linarith
        · have h' : (1:ℝ) ≤ |dev P.PR (g0sq P.FR) w.2| ^ 4 := one_le_pow₀ h; linarith
      · rw [Set.indicator_of_notMem hw]; linarith
    refine (integral_mono ((integrable_const (1:ℝ)).indicator hEm) (n1.add n2) hptE).trans ?_
    change ∫ w, (dev P.PL (g0sq P.FL) w.1 ^ 4 + dev P.PR (g0sq P.FR) w.2 ^ 4) ∂μW ≤ μ4 / nR ^ 2
    rw [integral_add n1 n2, n1', n2']
    have eR4 : 48 * m4R / pR ^ 2 = 48 * Q.α ^ 2 * m4R / nR ^ 2 := by rw [hpn]; field_simp
    have eS : 48 * m4L / nR ^ 2 + 48 * Q.α ^ 2 * m4R / nR ^ 2 = μ4 / nR ^ 2 := by simp only [μ4]; ring
    linarith [f4R.trans_eq eR4]
  -- assemble good + bad
  set A0 := Real.sqrt (P.Mo V 1) * Real.sqrt (64 * kR ^ 4 * (1 + Q.α ^ 4))
  set C0 := Real.sqrt (18 * (((4 * Q.α + P.G0 V) * Q.φ₁ ^ 2) ^ 2 * P.MoR V 1 2))
  set K1 := P.Ko V Q 1
  have hA0 : 0 ≤ A0 := by simp only [A0]; positivity
  set G : (ι → ΞL) × (κ → ΞR) → ℝ := fun w =>
    A0 * (C0 / nR + 2 * (Real.exp K1 + 1) ^ 2 * (P.δw V w ^ 2 + nR⁻¹))
  have hG0 : ∀ w, 0 ≤ G w := fun w => by simp only [G]; positivity
  have hGi : Integrable G μW :=
    ((integrable_const _).add ((hδ2i.add (integrable_const _)).const_mul _)).const_mul _
  have hind : Integrable (E.indicator B) μW := hBi.indicator hEm
  have hpt : ∀ w, (∫ g, f (w, g) ∂γ) ≤ G w + E.indicator B w := fun w => by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      linarith [hG0 w, P.WeΔC_crude V H w hs]
    · rw [Set.indicator_of_notMem hw, add_zero]
      simp only [E, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hw
      exact P.WeΔC_good V H hA hV ⟨hw.1.le, hw.2.le⟩ hs
  rw [show PJN νL νR (NC ι κ K) = μW.prod γ from rfl, integral_prod _ hfi]
  refine (integral_mono hfi.integral_prod_left (hGi.add hind) hpt).trans ?_
  change ∫ w, (G w + E.indicator B w) ∂μW ≤ P.CWBN V Q M4L M4R / nR
  rw [integral_add hGi hind]
  have iG2 : Integrable (fun w => 2 * (Real.exp K1 + 1) ^ 2 * (P.δw V w ^ 2 + nR⁻¹)) μW :=
    (hδ2i.add (integrable_const _)).const_mul _
  have hGint : ∫ w, G w ∂μW ≤ A0 * (C0 + 2 * (Real.exp K1 + 1) ^ 2 *
      (2 * (vS2 P.FL P.PL V.QR (-V.χR) + Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) + 1)) / nR := by
    simp only [G]
    rw [integral_const_mul A0, integral_add (integrable_const _) iG2,
      integral_const_mul (2 * (Real.exp K1 + 1) ^ 2), integral_add hδ2i (integrable_const _)]
    simp only [probReal_univ, integral_const, smul_eq_mul, one_mul]
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hδ2 (le_refl nR⁻¹)) (by positivity : 0 ≤ 2 * (Real.exp K1 + 1) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (C0 / nR)) h1) hA0
    refine h2.trans (le_of_eq ?_); field_simp
  have hCS := integral_indicator_le_sqrt μW hEm hB0 hB2
  have hE' : Real.sqrt (μW.real E) ≤ Real.sqrt μ4 / nR := by
    rw [← Real.sqrt_sq hn.le, ← Real.sqrt_div hμ4]
    exact Real.sqrt_le_sqrt hE
  have hB' : Real.sqrt (∫ w, B w ^ 2 ∂μW) ≤ Real.sqrt (P.DWB V Q) := Real.sqrt_le_sqrt hBB
  have t2 := mul_le_mul hE' hB' (Real.sqrt_nonneg _) (by positivity)
  unfold CWBN
  have eC : A0 * (C0 + 2 * (Real.exp K1 + 1) ^ 2 *
      (2 * (vS2 P.FL P.PL V.QR (-V.χR) + Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) + 1)) / nR +
      Real.sqrt μ4 / nR * Real.sqrt (P.DWB V Q) =
      (A0 * (C0 + 2 * (Real.exp K1 + 1) ^ 2 *
        (2 * (vS2 P.FL P.PL V.QR (-V.χR) + Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) + 1)) +
        Real.sqrt μ4 * Real.sqrt (P.DWB V Q)) / nR := by ring
  linarith

/-- **The constant of `obs_gen_ann`.** Independent of `n`, `s₁`, and the observable `o`. -/
noncomputable def CObsGenNI (Q : Consts ι κ) (M4L M4R : ℝ) : ℝ :=
  let MW := Real.sqrt (Real.sqrt (P.MW4 V Q))
  cO1 Q.base K * MW ^ 2 +
    cO2 Q.base K * (MW * Real.sqrt (P.Cχ2N V Q M4L M4R) + Real.sqrt (P.CWBN V Q M4L M4R) + MW * Real.sqrt (P.CΔ2N V Q M4L M4R))

lemma CObsGenNI_nonneg (Q : Consts ι κ) (M4L M4R : ℝ) : 0 ≤ P.CObsGenNI V Q M4L M4R := by
  have h1 := cO1_nonneg (K := K) Q.base
  have h2 := cO2_nonneg (K := K) Q.base
  unfold CObsGenNI; positivity

/-- **`thm:nonconvex`, `thm:obs` with general `M₁, M₂` in expectation over the row inputs and `X` jointly**,
for every `s₁ ∈ [0, 1]`: for any observable `o` (possibly depending on the row inputs, jointly measurable with its
first two derivatives, `Annealed.MeasObs o`) with `E_{w,g}‖∇ζ_w(x_t)‖⁴ ≤ M₁⁴` and `E_{w,g}‖∇²ζ_w(x_t)‖² ≤ M₂²` for
every `t ∈ (0, 1)`,

  `|E ζ(x_{s₁}) − E ζ(x₀)| ≤ C (M₁ + √n M₂)`,

with `C = CObsGenNI` independent of `n`, `s₁`, and `o`. The row inputs are independent with laws `ν_i`, `ν'_j`
(not identically distributed: `thm:sgd` given the masks), the fixed point being that of the mixtures. -/
theorem obs_gen_ann_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (hL : P.PL = mixM νL) (hR : P.PR = mixM νR) (hA : S.A.Nonempty)
    (hV : P.Φ V = V)
    (m16L : Integrable (fun ξ => g0sq P.FL ξ ^ 16) P.PL)
    (m16R : Integrable (fun ς => g0sq P.FR ς ^ 16) P.PR)
    {M4L M4R : ℝ}
    (h4L : ∀ i, ∫ x, (g0sq P.FL x - ∫ y, g0sq P.FL y ∂P.PL) ^ 4 ∂(νL i) ≤ M4L)
    (h4R : ∀ j, ∫ x, (g0sq P.FR x - ∫ y, g0sq P.FR y ∂P.PR) ^ 4 ∂(νR j) ≤ M4R)
    {o : ((ι → ΞL) × (κ → ΞR)) → Frozen.Obs Sp} (ho : Annealed.MeasObs o)
    {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) {M₁ M₂ : ℝ} (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (iΦs : Integrable (fun q => (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (θs s₁ q.2))) (PJN νL νR (NC ι κ K)))
    (iΦ0 : Integrable (fun q => (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (θs 0 q.2))) (PJN νL νR (NC ι κ K)))
    (ig : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      Integrable (fun q => ‖(o q.1).gΦ ((P.inst V q.1.1 q.1.2).core.X (θs t q.2))‖ ^ 4) (PJN νL νR (NC ι κ K)))
    (ih : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      Integrable (fun q => ‖fderiv ℝ (o q.1).gΦ ((P.inst V q.1.1 q.1.2).core.X (θs t q.2))‖ ^ 2) (PJN νL νR (NC ι κ K)))
    (h1 : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ∫ q, ‖(o q.1).gΦ ((P.inst V q.1.1 q.1.2).core.X (θs t q.2))‖ ^ 4 ∂(PJN νL νR (NC ι κ K)) ≤ M₁ ^ 4)
    (h2 : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ∫ q, ‖fderiv ℝ (o q.1).gΦ ((P.inst V q.1.1 q.1.2).core.X (θs t q.2))‖ ^ 2 ∂(PJN νL νR (NC ι κ K)) ≤ M₂ ^ 2) :
    |∫ q, (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (θs s₁ q.2)) ∂(PJN νL νR (NC ι κ K)) -
      ∫ q, (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (θs 0 q.2)) ∂(PJN νL νR (NC ι κ K))| ≤
      P.CObsGenNI V Q M4L M4R * (M₁ + Q.s * M₂) := by
  have := P.pL; have := P.pR
  have hn := nR_pos Q; have hs0 := Q.s_pos; have hs1 := Q.s_one
  set μL := Measure.pi νL
  set μR := Measure.pi νR
  set μW := μL.prod μR
  set γ := gaussPi (NC ι κ K + 1)
  -- lower-order row moments from `m16L, m16R`
  have cL := (continuous_g0sq P.FL).aestronglyMeasurable (μ := P.PL)
  have cR := (continuous_g0sq P.FR).aestronglyMeasurable (μ := P.PR)
  have m8L : Integrable (fun ξ => g0sq P.FL ξ ^ 8) P.PL :=
    integrable_pow_of_le cL (fun _ => sq_nonneg _) (by norm_num) m16L
  have m8R : Integrable (fun ς => g0sq P.FR ς ^ 8) P.PR :=
    integrable_pow_of_le cR (fun _ => sq_nonneg _) (by norm_num) m16R
  have m4L : Integrable (fun ξ => g0sq P.FL ξ ^ 4) P.PL :=
    integrable_pow_of_le cL (fun _ => sq_nonneg _) (by norm_num) m16L
  have m4R : Integrable (fun ς => g0sq P.FR ς ^ 4) P.PR :=
    integrable_pow_of_le cR (fun _ => sq_nonneg _) (by norm_num) m16R
  -- Fubini on the LHS
  set d : (ι → ΞL) × (κ → ΞR) → ℝ := fun w =>
    (∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs s₁ g)) ∂γ) -
      (∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂γ)
  have e0 : ∫ q, (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (θs s₁ q.2)) ∂(PJN νL νR (NC ι κ K)) -
      ∫ q, (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (θs 0 q.2)) ∂(PJN νL νR (NC ι κ K)) = ∫ w, d w ∂μW := by
    rw [show PJN νL νR (NC ι κ K) = μW.prod γ from rfl, integral_prod _ iΦs, integral_prod _ iΦ0,
      integral_sub iΦs.integral_prod_left iΦ0.integral_prod_left]
  rw [e0]
  -- Tonelli + FTC + `abs_rhs_locC`
  refine Annealed.tonelli_step μW γ (b := fun t p => ENNReal.ofReal (P.bndM V Q o t p))
    (ENNReal.measurable_ofReal.comp (P.meas_bndM V Q ho)) hs₁.2
    (mul_nonneg (P.CObsGenNI_nonneg V Q M4L M4R) (by positivity)) ?_ ?_
  · intro w
    set m := (P.inst V w.1 w.2).core
    have hB := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
    set f : ℝ → ℝ := fun t => ∫ g, (o w).Φ (m.X (θs t g)) ∂γ
    set f' : ℝ → ℝ := fun t => ∫ g, m.RHS (o w) (θs t g) ∂γ
    have hΦc : Continuous (o w).Φ := continuous_iff_continuousAt.2 fun z => ((o w).hΦ z).continuousAt
    obtain ⟨C, k, hC⟩ := (o w).p0
    have hC0 : 0 ≤ C := by have := (abs_nonneg _).trans (hC 0); simpa using this
    have hc : ContinuousOn f (Set.Icc 0 s₁) :=
      (m.continuousOn_E (F := fun _ _ x => (o w).Φ x) (k := k) (hΦc.comp continuous_snd.snd)
        (fun _ _ g x => (hC x).trans (by
          have : 1 ≤ (1 + ‖g‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg g])
          calc C * (1 + ‖x‖) ^ k = C * 1 * (1 + ‖x‖) ^ k := by ring
            _ ≤ C * (1 + ‖g‖) ^ k * (1 + ‖x‖) ^ k := by gcongr))).mono (Set.Icc_subset_Icc_right hs₁.2)
    have hd : ∀ t ∈ Set.Ioo 0 s₁, HasDerivAt f (f' t) t := fun t ht =>
      m.prop_O1 (o w) ht.1 (ht.2.trans_le hs₁.2)
    refine (Annealed.ftc_lint hs₁.1 hc hd).trans (setLIntegral_mono' measurableSet_Ioo fun t _ => ?_)
    calc ‖f' t‖ₑ ≤ ∫⁻ g, ‖m.RHS (o w) (θs t g)‖ₑ ∂γ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ g, ENNReal.ofReal (P.bndM V Q o t (w, g)) ∂γ := lintegral_mono fun g => by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (Mask.abs_rhs_locC hB (o w) (θs t g))
  · intro t ht
    have htI : t ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self ht
    obtain ⟨iW, eW⟩ := P.Wt_L4_ann_ni V νL νR H hL hR m4L m4R htI
    obtain ⟨ia, ea⟩ := P.eχC_L2_ann_ni V νL νR H hL hR hA hV m8L m8R h4L h4R htI
    obtain ⟨ib, eb⟩ := P.eΔC_L2_ann_ni V νL νR H hL hR hA hV m8L m8R h4L h4R htI
    obtain ⟨iwb, ewb⟩ := P.WeΔC_L2_ann_ni V νL νR H hL hR hA hV m16L m16R h4L h4R htI
    have hMW4 : 0 ≤ P.MW4 V Q := P.MW4_nonneg V H
    have hCχ0 : 0 ≤ P.Cχ2N V Q M4L M4R := by
      have : 0 ≤ P.Cχ2N V Q M4L M4R / nR := (integral_nonneg fun _ => sq_nonneg _).trans ea
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hn))
    have hCΔ0 : 0 ≤ P.CΔ2N V Q M4L M4R := by
      have : 0 ≤ P.CΔ2N V Q M4L M4R / nR := (integral_nonneg fun _ => sq_nonneg _).trans eb
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hn))
    have hCWB0 : 0 ≤ P.CWBN V Q M4L M4R := by
      have : 0 ≤ P.CWBN V Q M4L M4R / nR := (integral_nonneg fun _ => sq_nonneg _).trans ewb
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hn))
    set MW := Real.sqrt (Real.sqrt (P.MW4 V Q))
    have hMW4_eq : MW ^ 4 = P.MW4 V Q := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hMW4]
    have hDa_eq : (Real.sqrt (P.Cχ2N V Q M4L M4R) * Q.s⁻¹) ^ 2 = P.Cχ2N V Q M4L M4R / nR := by
      rw [mul_pow, Real.sq_sqrt hCχ0, sq_s_inv Q, div_eq_mul_inv]
    have hDb_eq : (Real.sqrt (P.CΔ2N V Q M4L M4R) * Q.s⁻¹) ^ 2 = P.CΔ2N V Q M4L M4R / nR := by
      rw [mul_pow, Real.sq_sqrt hCΔ0, sq_s_inv Q, div_eq_mul_inv]
    have hDwb_eq : (Real.sqrt (P.CWBN V Q M4L M4R) * Q.s⁻¹) ^ 2 = P.CWBN V Q M4L M4R / nR := by
      rw [mul_pow, Real.sq_sqrt hCWB0, sq_s_inv Q, div_eq_mul_inv]
    have mwx : Measurable fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        (p.1, (P.inst V p.1.1 p.1.2).core.X (θs t p.2)) :=
      measurable_fst.prodMk ((P.continuous_XJ V).comp (continuous_const.prodMk continuous_id)).measurable
    have mg : AEStronglyMeasurable (fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        ‖(o p.1).gΦ ((P.inst V p.1.1 p.1.2).core.X (θs t p.2))‖) (PJN νL νR (NC ι κ K)) :=
      (ho.mg.comp mwx).aestronglyMeasurable
    have mh : AEStronglyMeasurable (fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        ‖fderiv ℝ (o p.1).gΦ ((P.inst V p.1.1 p.1.2).core.X (θs t p.2))‖) (PJN νL νR (NC ι κ K)) :=
      (ho.mH.comp mwx).aestronglyMeasurable
    have mW : AEStronglyMeasurable (fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        Mask.Wt (P.inst V p.1.1 p.1.2).core (θs t p.2)) (PJN νL νR (NC ι κ K)) :=
      ((P.continuous_WtJ V).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have ma : AEStronglyMeasurable (fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        Mask.eχC (P.inst V p.1.1 p.1.2).coords (Mask.Gcp (P.inst V p.1.1 p.1.2).core S.A (θs t p.2))) (PJN νL νR (NC ι κ K)) :=
      ((P.continuous_eχCJ V).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have mb : AEStronglyMeasurable (fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        Mask.eΔC (P.inst V p.1.1 p.1.2).coords (Mask.xcp (P.inst V p.1.1 p.1.2).core S.A (θs t p.2))) (PJN νL νR (NC ι κ K)) :=
      ((P.continuous_eΔCJ V).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hW0 : ∀ p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ),
        0 ≤ Mask.Wt (P.inst V p.1.1 p.1.2).core (θs t p.2) := fun p =>
      zero_le_one.trans (Mask.one_le_Wt ((P.inst V p.1.1 p.1.2).bhyps H.h3 H.h4 H.hQ) _)
    obtain ⟨ibnd, ebnd⟩ := holder_causal_ann (μ := PJN νL νR (NC ι κ K)) mg mh mW ma mb
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hW0
      (fun p => Mask.eχC_nonneg _ _) (fun p => Mask.eΔC_nonneg _ _)
      hM1 hM2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (cO1_nonneg (K := K) Q.base) (cO2_nonneg (K := K) Q.base) hs1
      (ig t ht) (h1 t ht) (ih t ht) (h2 t ht) iW (by rwa [hMW4_eq])
      ia (by rwa [hDa_eq]) ib (by rwa [hDb_eq]) iwb (by rwa [hDwb_eq])
    change Integrable (fun p => P.bndM V Q o t p) (PJN νL νR (NC ι κ K)) at ibnd
    change ∫ p, P.bndM V Q o t p ∂(PJN νL νR (NC ι κ K)) ≤ P.CObsGenNI V Q M4L M4R * (M₁ + Q.s * M₂) at ebnd
    rw [show μW.prod γ = PJN νL νR (NC ι κ K) from rfl,
      ← ofReal_integral_eq_lintegral_ofReal ibnd (Filter.Eventually.of_forall fun p => P.bndM_nonneg V Q o t p)]
    exact ENNReal.ofReal_le_ofReal ebnd

end PopProb

end FrozenCGMT.MSR
