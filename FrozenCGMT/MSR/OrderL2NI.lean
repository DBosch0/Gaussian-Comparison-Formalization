/-
**`thm:sgd` conditionally on the masks: the order parameters in `L²`** (annealed over independent, non-identically
distributed row inputs and `X`).

`order_L2_ann_ni` is `order_L2_ann` (`MSR/OrderL2`) for row inputs that are independent with laws `ν_i` (rows of `L`)
and `ν'_j` (rows of `R`), the population problem being that of the mixtures `P.PL = mixM νL`, `P.PR = mixM νR`. For
masks: `ν_i = μ_y ⊗ δ_{s_i}`, so the fixed point is that of the empirical pattern laws. The fourth moments enter row by
row (`M4L`, `M4R`, `dev_four_le_ni`), hence the constant `48` in place of `3`. Consequences: `order_L1_ann_ni`, and the
joint order-parameter bound in probability `order_tail_ann_ni` (Chebyshev).
-/
import FrozenCGMT.MSR.ObsVarNI

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (fro Consts)

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)
local notation "θs" => Frozen.Core.thS

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

/-- The joint law of the row inputs and the Gaussian variables, for independent rows with laws `νL i`, `νR j`. -/
noncomputable abbrev PJN (νL : ι → Measure ΞL) (νR : κ → Measure ΞR) (N : ℕ) :
    Measure (((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ)) :=
  ((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (N + 1))

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S) (νL : ι → Measure ΞL) (νR : κ → Measure ΞR)
  [∀ i, IsProbabilityMeasure (νL i)] [∀ j, IsProbabilityMeasure (νR j)]

/-- **The constant of `order_L2_ann_ni`.** It does not depend on `n` or on the row laws beyond `M4L`, `M4R` and the
mixtures. -/
noncomputable def CL2N (Q : Consts ι κ) (i : Fin 4 × K × K) (M4L M4R : ℝ) : ℝ :=
  P.Vb V Q 1 + 2 * Real.exp (P.Ko V Q 1) ^ 2 * (2 * (vS2 P.FL P.PL V.QR (-V.χR) +
      Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) + 1) +
    Real.sqrt (48 * (M4L + Q.α ^ 2 * M4R)) * Real.sqrt (P.DCB V Q i)

/-- **`thm:sgd` (given the masks), `lem:var` for the order parameters**: for independent row inputs with laws `ν_i`,
`ν'_j` (not identically distributed), every entry `i` of `(Γ_L, Γ_R, χ_L, χ_R)` at every `s ∈ [0, 1]` satisfies
`E(ent_i − target_i)² ≤ C/n`, the target being the fixed point of the mixtures. -/
theorem order_L2_ann_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hL : P.PL = mixM νL) (hR : P.PR = mixM νR) (hA : S.A.Nonempty)
    (hV : P.Φ V = V) (m8L : Integrable (fun ξ => g0sq P.FL ξ ^ 8) P.PL)
    (m8R : Integrable (fun ς => g0sq P.FR ς ^ 8) P.PR) {M4L M4R : ℝ}
    (h4L : ∀ i, ∫ x, (g0sq P.FL x - ∫ y, g0sq P.FL y ∂P.PL) ^ 4 ∂(νL i) ≤ M4L)
    (h4R : ∀ j, ∫ x, (g0sq P.FR x - ∫ y, g0sq P.FR y ∂P.PR) ^ 4 ∂(νR j) ≤ M4R)
    (i : Fin 4 × K × K) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun q => (Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs s q.2) - tgtV V i) ^ 2) (PJN νL νR (NC ι κ K)) ∧
    ∫ q, (Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs s q.2) - tgtV V i) ^ 2 ∂(PJN νL νR (NC ι κ K)) ≤
      P.CL2N V Q i M4L M4R / nR := by
  have := P.pL
  have := P.pR
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hsi : 0 ≤ Q.s⁻¹ := inv_nonneg.2 Q.s_pos.le
  have hs2 : Q.s⁻¹ ^ 2 = nR⁻¹ := sq_s_inv Q
  have hpn : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
  set μL := Measure.pi νL
  set μR := Measure.pi νR
  set μW := μL.prod μR
  set γ := gaussPi (NC ι κ K + 1)
  set f : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun q => (Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs s q.2) - tgtV V i) ^ 2
  have hfc : Continuous f := ((P.continuous_order_s V s i).sub continuous_const).pow 2
  set K1 := P.Ko V Q 1
  -- row moments
  have g0L : ∀ ξ, 0 ≤ g0sq P.FL ξ := fun ξ => sq_nonneg _
  have g0R : ∀ ς, 0 ≤ g0sq P.FR ς := fun ς => sq_nonneg _
  have cL := (continuous_g0sq P.FL).aestronglyMeasurable (μ := P.PL)
  have cR := (continuous_g0sq P.FR).aestronglyMeasurable (μ := P.PR)
  have mL : MemLp (g0sq P.FL) 2 P.PL := memLp_two_of_pow cL g0L (by norm_num) m8L
  have mR : MemLp (g0sq P.FR) 2 P.PR := memLp_two_of_pow cR g0R (by norm_num) m8R
  have mL4 : MemLp (g0sq P.FL) 4 P.PL := memLp_four_of cL (integrable_pow_of_le cL g0L (by norm_num) m8L)
  have mR4 : MemLp (g0sq P.FR) 4 P.PR := memLp_four_of cR (integrable_pow_of_le cR g0R (by norm_num) m8R)
  -- `D_B`
  obtain ⟨iDL, eL'⟩ := int_avg_ni νL (f := fun ξ => g0sq P.FL ξ ^ 8) (hL ▸ m8L)
  obtain ⟨iDR, eR'⟩ := int_avg_ni νR (f := fun ς => g0sq P.FR ς ^ 8) (hR ▸ m8R)
  rw [← hL] at eL'
  rw [← hR] at eR'
  obtain ⟨jL, eL⟩ := int_comp_eval_fst μL μR iDL
  obtain ⟨jR, eR⟩ := int_comp_eval_snd μL μR iDR
  set fL : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ 8
  set fR : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ 8
  set a0 := 2 * P.a1 V Q i ^ 2
  set b0 := 4 * b1 Q ^ 2
  have eDw : ∀ w, P.DB V Q i w = a0 + b0 * (fL w + Q.α⁻¹ ^ 8 * fR w) := fun w => rfl
  have i1 : Integrable (fun w => fL w + Q.α⁻¹ ^ 8 * fR w) μW := jL.add (jR.const_mul _)
  have i2 : Integrable (fun w => b0 * (fL w + Q.α⁻¹ ^ 8 * fR w)) μW := i1.const_mul b0
  have i3 : Integrable (fun w => a0 + b0 * (fL w + Q.α⁻¹ ^ 8 * fR w)) μW := (integrable_const a0).add i2
  have iD : Integrable (P.DB V Q i) μW := i3.congr (Filter.Eventually.of_forall fun w => (eDw w).symm)
  have eD : ∫ w, P.DB V Q i w ∂μW = P.DCB V Q i := by
    rw [integral_congr_ae (Filter.Eventually.of_forall eDw), integral_add (integrable_const _) i2,
      integral_const_mul b0, integral_add jL (jR.const_mul _), integral_const_mul (Q.α⁻¹ ^ 8)]
    simp only [fL, fR]
    rw [eL, eR, eL', eR']
    simp only [DCB, a0, b0, probReal_univ, integral_const, smul_eq_mul, one_mul]
  have hBc := P.continuous_CB V Q i
  have hB2 : MemLp (P.CB V Q i) 2 μW :=
    (memLp_two_iff_integrable_sq hBc.aestronglyMeasurable).2 (iD.mono' (hBc.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact P.CB_sq_le V H i w))
  have hBi : Integrable (P.CB V Q i) μW := hB2.integrable (by norm_num)
  have hBB : ∫ w, P.CB V Q i w ^ 2 ∂μW ≤ P.DCB V Q i := by
    rw [← eD]
    exact integral_mono ((memLp_two_iff_integrable_sq hBc.aestronglyMeasurable).1 hB2) iD
      fun w => P.CB_sq_le V H i w
  -- Fubini
  have hint : Integrable f (PJN νL νR (NC ι κ K)) := by
    refine (integrable_prod_iff hfc.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun w =>
      P.integrable_entsq_w V (Q := Q) w i _ s, ?_⟩
    refine hBi.mono' (hfc.norm.aestronglyMeasurable.integral_prod_right')
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
    have e : ∫ g, ‖f (w, g)‖ ∂γ = ∫ g, f (w, g) ∂γ :=
      integral_congr_ae (Filter.Eventually.of_forall fun g => by
        show ‖f (w, g)‖ = f (w, g)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
    rw [e]
    exact P.L_crude V H w i hs
  set L : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => ∫ g, f (w, g) ∂γ
  have hLi : Integrable L μW := hint.integral_prod_left
  have e0 : ∫ q, f q ∂(PJN νL νR (NC ι κ K)) = ∫ w, L w ∂μW := integral_prod _ hint
  -- `δ²`
  have dL := integrable_devSum_ni P.FL νL V.QR (-V.χR) V.sokL (hL ▸ mL)
  have dR := integrable_devSum_ni P.FR νR (P.α • V.QL) (-(P.α • V.χL)) (V.sokR P.α) (hR ▸ mR)
  rw [← hL] at dL
  rw [← hR] at dR
  obtain ⟨k1, _⟩ := int_comp_eval_fst μL μR dL
  obtain ⟨k2, _⟩ := int_comp_eval_snd μL μR dR
  have hδi : Integrable (P.δw V) μW := k1.add k2
  obtain ⟨sL, sL'⟩ := int_devSum_sq_ni P.FL νL V.QR (-V.χR) V.sokL (hL ▸ mL)
  obtain ⟨sR, sR'⟩ := int_devSum_sq_ni P.FR νR (P.α • V.QL) (-(P.α • V.χL)) (V.sokR P.α) (hR ▸ mR)
  rw [← hL] at sL sL'
  rw [← hR] at sR sR'
  obtain ⟨l1, l1'⟩ := int_comp_eval_fst μL μR sL
  obtain ⟨l2, l2'⟩ := int_comp_eval_snd μL μR sR
  set vL := vS2 P.FL P.PL V.QR (-V.χR)
  set vR := vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))
  have key : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by nlinarith [sq_nonneg (a - b)]
  set DL : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => devSum P.FL P.PL V.QR (-V.χR) w.1
  set DR : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2
  have hδ2b : ∀ w, P.δw V w ^ 2 ≤ 2 * DL w ^ 2 + 2 * DR w ^ 2 := fun w => key _ _
  have l1c : Integrable (fun w => 2 * DL w ^ 2) μW := l1.const_mul 2
  have l2c : Integrable (fun w => 2 * DR w ^ 2) μW := l2.const_mul 2
  have j12 : Integrable (fun w => 2 * DL w ^ 2 + 2 * DR w ^ 2) μW := l1c.add l2c
  have am : AEStronglyMeasurable (fun w => P.δw V w ^ 2) μW := hδi.aestronglyMeasurable.pow 2
  have hδ2i : Integrable (fun w => P.δw V w ^ 2) μW :=
    j12.mono' am (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hδ2b w)
  have hδ2 : ∫ w, P.δw V w ^ 2 ∂μW ≤ 2 * (vL + Q.α * vR) * nR⁻¹ := by
    have e1 : ∫ w, DL w ^ 2 ∂μW ≤ vL / nR := l1'.trans_le sL'
    have e2 : ∫ w, DR w ^ 2 ∂μW ≤ vR / pR := l2'.trans_le sR'
    calc ∫ w, P.δw V w ^ 2 ∂μW ≤ ∫ w, (2 * DL w ^ 2 + 2 * DR w ^ 2) ∂μW := integral_mono hδ2i j12 hδ2b
      _ = 2 * ∫ w, DL w ^ 2 ∂μW + 2 * ∫ w, DR w ^ 2 ∂μW := by
          rw [integral_add l1c l2c, integral_const_mul, integral_const_mul]
      _ ≤ 2 * (vL / nR) + 2 * (vR / pR) := by linarith
      _ = 2 * (vL + Q.α * vR) * nR⁻¹ := by rw [hpn]; field_simp
  -- the bad event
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
  have hm4L : 0 ≤ m4L :=
    (integral_nonneg fun _ => (even_two_mul 2).pow_nonneg _).trans (h4L (Classical.arbitrary ι))
  have hm4R : 0 ≤ m4R :=
    (integral_nonneg fun _ => (even_two_mul 2).pow_nonneg _).trans (h4R (Classical.arbitrary κ))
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
  have hE : μW.real E ≤ 48 * (m4L + Q.α ^ 2 * m4R) * nR⁻¹ ^ 2 := by
    rw [← integral_indicator_one hEm]
    have hpt : ∀ w, E.indicator (fun _ => (1:ℝ)) w ≤
        dev P.PL (g0sq P.FL) w.1 ^ 4 + dev P.PR (g0sq P.FR) w.2 ^ 4 := fun w => by
      have a : 0 ≤ dev P.PL (g0sq P.FL) w.1 ^ 4 := (even_two_mul 2).pow_nonneg _
      have b : 0 ≤ dev P.PR (g0sq P.FR) w.2 ^ 4 := (even_two_mul 2).pow_nonneg _
      have aa : |dev P.PL (g0sq P.FL) w.1| ^ 4 = dev P.PL (g0sq P.FL) w.1 ^ 4 := (even_two_mul 2).pow_abs _
      have bb : |dev P.PR (g0sq P.FR) w.2| ^ 4 = dev P.PR (g0sq P.FR) w.2 ^ 4 := (even_two_mul 2).pow_abs _
      by_cases hw : w ∈ E
      · rw [Set.indicator_of_mem hw]
        rcases hw with h | h
        · have h' : (1:ℝ) ≤ |dev P.PL (g0sq P.FL) w.1| ^ 4 := one_le_pow₀ h
          linarith
        · have h' : (1:ℝ) ≤ |dev P.PR (g0sq P.FR) w.2| ^ 4 := one_le_pow₀ h
          linarith
      · rw [Set.indicator_of_notMem hw]; linarith
    have n12 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) =>
      dev P.PL (g0sq P.FL) w.1 ^ 4 + dev P.PR (g0sq P.FR) w.2 ^ 4) μW := n1.add n2
    refine (integral_mono ((integrable_const (1:ℝ)).indicator hEm) n12 hpt).trans ?_
    rw [integral_add n1 n2, n1', n2']
    have : 48 * m4R / pR ^ 2 = 48 * Q.α ^ 2 * m4R * nR⁻¹ ^ 2 := by rw [hpn]; field_simp
    rw [this] at f4R
    have : 48 * m4L / nR ^ 2 = 48 * m4L * nR⁻¹ ^ 2 := by field_simp
    linarith
  -- pointwise
  have hVb := P.Vb_nonneg V H
  set G : (ι → ΞL) × (κ → ΞR) → ℝ := fun w =>
    P.Vb V Q 1 / nR + 2 * Real.exp K1 ^ 2 * (P.δw V w ^ 2 + Q.s⁻¹ ^ 2)
  have hG0 : ∀ w, 0 ≤ G w := fun w => by simp only [G]; positivity
  have hpt : ∀ w, L w ≤ G w + E.indicator (P.CB V Q i) w := fun w => by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      have := hG0 w
      have := P.L_crude V H w i hs
      simp only [L, f]
      linarith
    · rw [Set.indicator_of_notMem hw, add_zero]
      simp only [E, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hw
      exact P.L_good V H hA hV ⟨hw.1.le, hw.2.le⟩ i hs
  have hGi : Integrable G μW := (integrable_const _).add ((hδ2i.add (integrable_const _)).const_mul _)
  have hind : Integrable (E.indicator (P.CB V Q i)) μW := hBi.indicator hEm
  have hCS := integral_indicator_le_sqrt μW hEm (P.CB_nonneg V H i) hB2
  have hrhs : Integrable (fun w => G w + E.indicator (P.CB V Q i) w) μW := hGi.add hind
  refine ⟨hint, ?_⟩
  rw [e0]
  refine (integral_mono hLi hrhs hpt).trans ?_
  rw [integral_add hGi hind]
  have eG : ∫ w, G w ∂μW = P.Vb V Q 1 / nR + 2 * Real.exp K1 ^ 2 * (∫ w, P.δw V w ^ 2 ∂μW + Q.s⁻¹ ^ 2) := by
    have q1 : Integrable (fun w => P.δw V w ^ 2 + Q.s⁻¹ ^ 2) μW := hδ2i.add (integrable_const _)
    have q2 : Integrable (fun w => 2 * Real.exp K1 ^ 2 * (P.δw V w ^ 2 + Q.s⁻¹ ^ 2)) μW := q1.const_mul _
    simp only [G]
    rw [integral_add (integrable_const _) q2, integral_const_mul,
      integral_add hδ2i (integrable_const _), integral_const, integral_const]
    simp only [probReal_univ, one_smul]
  rw [eG]
  have hE' : Real.sqrt (μW.real E) ≤ Real.sqrt (48 * (m4L + Q.α ^ 2 * m4R)) * nR⁻¹ := by
    have hv : 0 ≤ 48 * (m4L + Q.α ^ 2 * m4R) := by positivity
    rw [← Real.sqrt_sq (inv_nonneg.2 hn.le), ← Real.sqrt_mul hv]
    exact Real.sqrt_le_sqrt hE
  have hD' : Real.sqrt (∫ w, P.CB V Q i w ^ 2 ∂μW) ≤ Real.sqrt (P.DCB V Q i) := Real.sqrt_le_sqrt hBB
  have t2 := mul_le_mul hE' hD' (Real.sqrt_nonneg _) (by positivity)
  have hK := Real.exp_pos K1
  have t1 := mul_le_mul_of_nonneg_left (add_le_add_right hδ2 (Q.s⁻¹ ^ 2)) (by positivity :
    (0:ℝ) ≤ 2 * Real.exp K1 ^ 2)
  have eC : P.Vb V Q 1 / nR + 2 * Real.exp K1 ^ 2 * (2 * (vL + Q.α * vR) * nR⁻¹ + Q.s⁻¹ ^ 2) +
      Real.sqrt (48 * (m4L + Q.α ^ 2 * m4R)) * nR⁻¹ * Real.sqrt (P.DCB V Q i) = P.CL2N V Q i M4L M4R / nR := by
    rw [hs2]
    simp only [CL2N, K1, vL, vR, m4L, m4R]
    field_simp
  linarith

/-- **`E|ent_i − target_i| ≤ √C/√n`** for independent, non-identically distributed row inputs. -/
theorem order_L1_ann_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hL : P.PL = mixM νL) (hR : P.PR = mixM νR) (hA : S.A.Nonempty)
    (hV : P.Φ V = V) (m8L : Integrable (fun ξ => g0sq P.FL ξ ^ 8) P.PL)
    (m8R : Integrable (fun ς => g0sq P.FR ς ^ 8) P.PR) {M4L M4R : ℝ}
    (h4L : ∀ i, ∫ x, (g0sq P.FL x - ∫ y, g0sq P.FL y ∂P.PL) ^ 4 ∂(νL i) ≤ M4L)
    (h4R : ∀ j, ∫ x, (g0sq P.FR x - ∫ y, g0sq P.FR y ∂P.PR) ^ 4 ∂(νR j) ≤ M4R)
    (i : Fin 4 × K × K) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ q, |Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs s q.2) - tgtV V i| ∂(PJN νL νR (NC ι κ K)) ≤
      Real.sqrt (P.CL2N V Q i M4L M4R) * Q.s⁻¹ := by
  obtain ⟨hi, hb⟩ := P.order_L2_ann_ni V νL νR H hL hR hA hV m8L m8R h4L h4R i hs
  set μ := PJN νL νR (NC ι κ K)
  set h := fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
    Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs s q.2) - tgtV V i
  have hc : Continuous h := (P.continuous_order_s V s i).sub continuous_const
  have hm : MemLp (fun q => |h q|) 2 μ :=
    (memLp_two_iff_integrable_sq hc.abs.aestronglyMeasurable).2
      (hi.congr (Filter.Eventually.of_forall fun q => (sq_abs (h q)).symm))
  have hv := variance_nonneg (fun q => |h q|) μ
  rw [variance_eq_sub hm] at hv
  have e : ∫ q, ((fun q => |h q|) ^ 2) q ∂μ = ∫ q, h q ^ 2 ∂μ := by
    congr 1; ext q; simp only [Pi.pow_apply, sq_abs]
  rw [e] at hv
  have h1 : (∫ q, |h q| ∂μ) ^ 2 ≤ P.CL2N V Q i M4L M4R / nR := by linarith
  have h0 : 0 ≤ ∫ q, |h q| ∂μ := integral_nonneg fun q => abs_nonneg _
  calc ∫ q, |h q| ∂μ = Real.sqrt ((∫ q, |h q| ∂μ) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (P.CL2N V Q i M4L M4R / nR) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (P.CL2N V Q i M4L M4R) * Q.s⁻¹ := by
        rw [Real.sqrt_div' _ (Nat.cast_nonneg _), div_eq_mul_inv]; rfl

/-- **The joint order-parameter bound in probability**, for independent, non-identically distributed row inputs
(`thm:sgd` given the masks): `P(|ent_i − target_i| ≥ t/√n) ≤ C/t²` for every `t > 0`, with `P` over the row inputs and
the Gaussian variables jointly and `C = CL2N` independent of `n`. -/
theorem order_tail_ann_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hL : P.PL = mixM νL) (hR : P.PR = mixM νR) (hA : S.A.Nonempty)
    (hV : P.Φ V = V) (m8L : Integrable (fun ξ => g0sq P.FL ξ ^ 8) P.PL)
    (m8R : Integrable (fun ς => g0sq P.FR ς ^ 8) P.PR) {M4L M4R : ℝ}
    (h4L : ∀ i, ∫ x, (g0sq P.FL x - ∫ y, g0sq P.FL y ∂P.PL) ^ 4 ∂(νL i) ≤ M4L)
    (h4R : ∀ j, ∫ x, (g0sq P.FR x - ∫ y, g0sq P.FR y ∂P.PR) ^ 4 ∂(νR j) ≤ M4R)
    (i : Fin 4 × K × K) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) {t : ℝ} (ht : 0 < t) :
    (PJN νL νR (NC ι κ K)).real {q | t / Q.s ≤ |Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs s q.2) - tgtV V i|} ≤
      P.CL2N V Q i M4L M4R / t ^ 2 := by
  obtain ⟨hi, hb⟩ := P.order_L2_ann_ni V νL νR H hL hR hA hV m8L m8R h4L h4R i hs
  set μ := PJN νL νR (NC ι κ K)
  set h := fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
    Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs s q.2) - tgtV V i
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have hε : 0 < (t / Q.s) ^ 2 := by positivity
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Filter.Eventually.of_forall fun q => sq_nonneg (h q)) hi
    ((t / Q.s) ^ 2)
  have sub : {q | t / Q.s ≤ |h q|} ⊆ {q | (t / Q.s) ^ 2 ≤ h q ^ 2} := fun q hq => by
    simp only [Set.mem_setOf_eq] at hq ⊢
    rw [← sq_abs (h q)]
    exact pow_le_pow_left₀ (by positivity) hq 2
  have m1 : μ.real {q | t / Q.s ≤ |h q|} ≤ μ.real {q | (t / Q.s) ^ 2 ≤ h q ^ 2} :=
    measureReal_mono sub
  have e : (t / Q.s) ^ 2 = t ^ 2 / nR := by rw [div_pow, Q.s_sq]
  rw [e] at mk hε m1
  have h2 : t ^ 2 / nR * μ.real {q | t / Q.s ≤ |h q|} ≤ P.CL2N V Q i M4L M4R / nR :=
    (mul_le_mul_of_nonneg_left m1 hε.le).trans (mk.trans hb)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < t ^ 2)]
  have : t ^ 2 / nR * μ.real {q | t / Q.s ≤ |h q|} = μ.real {q | t / Q.s ≤ |h q|} * t ^ 2 / nR := by ring
  rw [this, div_le_div_iff_of_pos_right hn] at h2
  exact h2

end PopProb

end FrozenCGMT.MSR
