/-
**`thm:obs-w2`(i)–(ii) with row inputs and `cor:chaos` (joint `L`- and `R`-tuples, with row inputs,
and subquadratic test functions) for arbitrary non-i.i.d. / exchangeable row inputs and SGD masks.**

Extends `MSR/Quenched` (`P.Inputs R`, `InvL R`, `InvR R`) and `MSR/ChaosJoint`:
* `convJL'`, `convJR'`, `weakJL'`, `weakJR'`, `w2JL'`, `w2JR'`: convergence of the joint empirical laws
  of `(j(ξ_i), ℓ_i)` and `(j'(ς_j), ρ_j)` under arbitrary non-i.i.d. row-input laws `R n` satisfying
  `P.Inputs R` (covering deterministic masks, sampling without replacement, random reshuffling).
* `exch2_rows'`, `exch2_pairE'`: two-sided exchangeability under `InvL R ∧ InvR R`.
* `rowL_sq'`, `rowR_sq'`, `pairEL_sq'`, `pairER_sq'`: uniform second-moment bounds under `InvL R ∧ InvR R`.
* **`chaosLR_weak'`, `chaosLR_aecont'`, `chaosLR_subquad'`**: `cor:chaos` jointly for `m` `L`-rows
  and `m'` `R`-rows under `InvL R ∧ InvR R`.
* **`chaosJ_weak'`, `chaosJ_aecont'`, `chaosJ_subquad'`**: `cor:chaos` jointly for `(j(ξ_i), ℓ_i)` and
  `(j'(ς_j), ρ_j)`, including bounded a.e.-continuous and continuous subquadratic test functions, under
  `InvL R ∧ InvR R`.
-/
import FrozenCGMT.MSR.ChaosJoint
import FrozenCGMT.W2.Mollify

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts)
open W2 (pi2Law Exch2 ConvP)

/-! ### Part 1: `Mask.OHyps` for per-row `RowFn` families -/

section FamObs

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

/-- View a `RowFn K` as a `RowFn2 K` with `k₂ = 0`. -/
def rowFnToRowFn2 (F : RowFn K) : RowFn2 K where
  φ := F.φ
  gφ := F.gφ
  hφ := F.hφ
  hgφ := F.hgφ
  g₁ := F.h₁
  g₂ := F.h₂
  k₁ := F.h₂
  k₂ := 0
  hg₂ := F.h₂_nonneg
  hk₂ := le_rfl
  hg y := by
    have hdiff := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => F.hgφ.differentiable one_ne_zero z)
      (fun z _ => F.hb2 z) convex_univ (Set.mem_univ 0) (Set.mem_univ y)
    rw [sub_zero] at hdiff
    calc ‖F.gφ y‖ = ‖F.gφ 0 + (F.gφ y - F.gφ 0)‖ := by congr 1; abel
      _ ≤ ‖F.gφ 0‖ + ‖F.gφ y - F.gφ 0‖ := norm_add_le _ _
      _ ≤ F.h₁ + F.h₂ * ‖y‖ := add_le_add F.hb1 hdiff
  hk y := by simpa using F.hb2 y

/-- Zero `RowFn2 K`. -/
def zeroRowFn2 : RowFn2 K where
  φ _ := 0
  gφ _ := 0
  hφ y := by simpa using hasFDerivAt_const (0 : ℝ) y
  hgφ := contDiff_const
  g₁ := 0
  g₂ := 0
  k₁ := 0
  k₂ := 0
  hg₂ := le_rfl
  hk₂ := le_rfl
  hg _ := by simp
  hk _ := by simp

/-- Per-row `L`-side observable `n⁻¹ ∑_i (F i).φ (rowL (inl i) z)`. -/
noncomputable def famObsL (F : ι → RowFn K) : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K)) :=
  rowObsF (Sum.elim (fun i => rowFnToRowFn2 (F i)) (fun _ => zeroRowFn2)) (wL (ι := ι) (κ := κ))

/-- Per-row `R`-side observable `p⁻¹ ∑_j (F j).φ (rowL (inr j) z)`. -/
noncomputable def famObsR (F : κ → RowFn K) : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K)) :=
  rowObsF (Sum.elim (fun _ => zeroRowFn2) (fun j => rowFnToRowFn2 (F j))) (wR (ι := ι) (κ := κ))

lemma famObsL_Φ (F : ι → RowFn K) (z : EuclideanSpace ℝ ((ι ⊕ κ) × K)) :
    (famObsL (κ := κ) F).Φ z = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (F i).φ (rowL (Sum.inl i) z) := by
  simp only [famObsL, rowObsF, fΦ, Fintype.sum_sum_type, wL, Sum.elim_inl, Sum.elim_inr,
    rowFnToRowFn2, zeroRowFn2, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]

lemma famObsR_Φ (F : κ → RowFn K) (z : EuclideanSpace ℝ ((ι ⊕ κ) × K)) :
    (famObsR (ι := ι) F).Φ z = (Fintype.card κ : ℝ)⁻¹ * ∑ j, (F j).φ (rowL (Sum.inr j) z) := by
  simp only [famObsR, rowObsF, fΦ, Fintype.sum_sum_type, wR, Sum.elim_inl, Sum.elim_inr,
    rowFnToRowFn2, zeroRowFn2, zero_mul, Finset.sum_const_zero, zero_add, Finset.mul_sum]

/-- `Mask.OHyps` for `famObsL` with uniform `h₁, h₂` bounds. -/
lemma ohyps_famL (Q : Consts ι κ) (F : ι → RowFn K) {H₁ H₂ : ℝ} (hH1 : 0 ≤ H₁) (hH2 : 0 ≤ H₂)
    (h1 : ∀ i, (F i).h₁ ≤ H₁) (h2 : ∀ i, (F i).h₂ ≤ H₂)
    (hQ1 : Real.sqrt 2 * H₁ ≤ Q.φ₁) (hQ2 : Real.sqrt 2 * H₂ ≤ Q.φ₁) (hQ3 : H₂ ≤ Q.φ₂) :
    Mask.OHyps Q (famObsL F) := by
  set G : ι ⊕ κ → RowFn2 K := Sum.elim (fun i => rowFnToRowFn2 (F i)) (fun _ => zeroRowFn2)
  have hn : (0 : ℝ) < Fintype.card ι := lt_of_lt_of_le one_pos Q.hn
  have hw : ∀ r, 0 ≤ wL (ι := ι) (κ := κ) r := fun r => by
    rcases r with i | j <;> simp [wL]
  have hgm : ∀ r, wL (ι := ι) (κ := κ) r * (G r).g₂ ≤ (Fintype.card ι : ℝ)⁻¹ * H₂ := fun r => by
    rcases r with i | j
    · simp only [G, Sum.elim_inl, wL, rowFnToRowFn2]
      exact mul_le_mul_of_nonneg_left (h2 i) (by positivity)
    · simp only [G, Sum.elim_inr, wL, zeroRowFn2, zero_mul]; positivity
  have hkm : ∀ r, wL (ι := ι) (κ := κ) r * (G r).k₁ ≤ (Fintype.card ι : ℝ)⁻¹ * H₂ := fun r => by
    rcases r with i | j
    · simp only [G, Sum.elim_inl, wL, rowFnToRowFn2]
      exact mul_le_mul_of_nonneg_left (h2 i) (by positivity)
    · simp only [G, Sum.elim_inr, wL, zeroRowFn2, zero_mul]; positivity
  have hk2 : ∀ r, wL (ι := ι) (κ := κ) r * (G r).k₂ ≤ 0 := fun r => by
    rcases r with i | j <;> simp [G, rowFnToRowFn2, zeroRowFn2]
  have hS : ∑ r, wL (ι := ι) (κ := κ) r ^ 2 * (G r).g₁ ^ 2 ≤ (Fintype.card ι : ℝ)⁻¹ * H₁ ^ 2 := by
    rw [Fintype.sum_sum_type]
    have hR0 : ∑ j : κ, wL (ι := ι) (κ := κ) (Sum.inr j) ^ 2 * (G (Sum.inr j)).g₁ ^ 2 = 0 := by
      simp [wL]
    rw [hR0, add_zero]
    calc ∑ i : ι, wL (ι := ι) (κ := κ) (Sum.inl i) ^ 2 * (G (Sum.inl i)).g₁ ^ 2
        = ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ ^ 2 * (F i).h₁ ^ 2 := by
          refine sum_congr rfl fun i _ => ?_; simp [G, wL, rowFnToRowFn2]
      _ ≤ ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ ^ 2 * H₁ ^ 2 :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (F i).h₁_nonneg (h1 i) 2) (sq_nonneg _)
      _ = (Fintype.card ι : ℝ)⁻¹ * H₁ ^ 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [vn_ofLp, vn_ofLp]
    refine (rowObsF_hg hw (by positivity) hgm z).trans ?_
    have hs1 : Real.sqrt (∑ r, wL (ι := ι) (κ := κ) r ^ 2 * (G r).g₁ ^ 2) ≤
        H₁ * (Real.sqrt (Fintype.card ι) / Fintype.card ι) := by
      refine (Real.sqrt_le_sqrt hS).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hH1, Real.sqrt_inv]
      have : (Real.sqrt (Fintype.card ι))⁻¹ = Real.sqrt (Fintype.card ι) / Fintype.card ι := by
        rw [eq_div_iff hn.ne', inv_mul_eq_div, div_eq_iff (Real.sqrt_ne_zero'.2 hn)]
        exact (Real.mul_self_sqrt hn.le).symm
      rw [this, mul_comm]
    have hz := norm_nonneg z
    have hsn := Real.sqrt_nonneg (Fintype.card ι : ℝ)
    calc Real.sqrt 2 * (Real.sqrt (∑ r, wL (ι := ι) (κ := κ) r ^ 2 * (G r).g₁ ^ 2) +
            (Fintype.card ι : ℝ)⁻¹ * H₂ * ‖z‖)
        ≤ Real.sqrt 2 * (H₁ * (Real.sqrt (Fintype.card ι) / Fintype.card ι) +
            (Fintype.card ι : ℝ)⁻¹ * H₂ * ‖z‖) := by gcongr
      _ = (Real.sqrt 2 * H₁ * Real.sqrt (Fintype.card ι) + Real.sqrt 2 * H₂ * ‖z‖) / Fintype.card ι := by
          field_simp
      _ ≤ (Q.φ₁ * Real.sqrt (Fintype.card ι) + Q.φ₁ * ‖z‖) / Fintype.card ι := by gcongr
      _ = _ := by ring
  · refine opLe_mat ((rowObsF_op hw (by positivity) le_rfl hkm hk2 z).trans ?_)
    have e0 : (Fintype.card ι : ℝ)⁻¹ * H₂ + 0 * ‖z‖ = (Fintype.card ι : ℝ)⁻¹ * H₂ := by ring
    rw [e0, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hQ3 (by positivity)

/-- `Mask.OHyps` for `famObsR` with uniform `h₁, h₂` bounds. -/
lemma ohyps_famR (Q : Consts ι κ) (F : κ → RowFn K) {H₁ H₂ : ℝ} (hH1 : 0 ≤ H₁) (hH2 : 0 ≤ H₂)
    (h1 : ∀ j, (F j).h₁ ≤ H₁) (h2 : ∀ j, (F j).h₂ ≤ H₂)
    (hQ1 : Real.sqrt 2 * Real.sqrt Q.α * H₁ ≤ Q.φ₁) (hQ2 : Real.sqrt 2 * Q.α * H₂ ≤ Q.φ₁)
    (hQ3 : Q.α * H₂ ≤ Q.φ₂) :
    Mask.OHyps Q (famObsR F) := by
  set G : ι ⊕ κ → RowFn2 K := Sum.elim (fun _ => zeroRowFn2) (fun j => rowFnToRowFn2 (F j))
  have hn : (0 : ℝ) < Fintype.card ι := lt_of_lt_of_le one_pos Q.hn
  have hα := Q.hα
  have hp : (0 : ℝ) < Fintype.card κ := by
    have := Q.hnp
    nlinarith
  have hpi : (Fintype.card κ : ℝ)⁻¹ = Q.α / Fintype.card ι := by
    rw [Q.hnp]; field_simp
  have hw : ∀ r, 0 ≤ wR (ι := ι) (κ := κ) r := fun r => by
    rcases r with i | j <;> simp [wR]
  have hgm : ∀ r, wR (ι := ι) (κ := κ) r * (G r).g₂ ≤ (Fintype.card κ : ℝ)⁻¹ * H₂ := fun r => by
    rcases r with i | j
    · simp only [G, Sum.elim_inl, wR, zeroRowFn2, zero_mul]; positivity
    · simp only [G, Sum.elim_inr, wR, rowFnToRowFn2]
      exact mul_le_mul_of_nonneg_left (h2 j) (by positivity)
  have hkm : ∀ r, wR (ι := ι) (κ := κ) r * (G r).k₁ ≤ (Fintype.card κ : ℝ)⁻¹ * H₂ := fun r => by
    rcases r with i | j
    · simp only [G, Sum.elim_inl, wR, zeroRowFn2, zero_mul]; positivity
    · simp only [G, Sum.elim_inr, wR, rowFnToRowFn2]
      exact mul_le_mul_of_nonneg_left (h2 j) (by positivity)
  have hk2 : ∀ r, wR (ι := ι) (κ := κ) r * (G r).k₂ ≤ 0 := fun r => by
    rcases r with i | j <;> simp [G, rowFnToRowFn2, zeroRowFn2]
  have hS : ∑ r, wR (ι := ι) (κ := κ) r ^ 2 * (G r).g₁ ^ 2 ≤ (Fintype.card κ : ℝ)⁻¹ * H₁ ^ 2 := by
    rw [Fintype.sum_sum_type]
    have hL0 : ∑ i : ι, wR (ι := ι) (κ := κ) (Sum.inl i) ^ 2 * (G (Sum.inl i)).g₁ ^ 2 = 0 := by
      simp [wR]
    rw [hL0, zero_add]
    calc ∑ j : κ, wR (ι := ι) (κ := κ) (Sum.inr j) ^ 2 * (G (Sum.inr j)).g₁ ^ 2
        = ∑ j : κ, (Fintype.card κ : ℝ)⁻¹ ^ 2 * (F j).h₁ ^ 2 := by
          refine sum_congr rfl fun j _ => ?_; simp [G, wR, rowFnToRowFn2]
      _ ≤ ∑ _j : κ, (Fintype.card κ : ℝ)⁻¹ ^ 2 * H₁ ^ 2 :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (F j).h₁_nonneg (h1 j) 2) (sq_nonneg _)
      _ = (Fintype.card κ : ℝ)⁻¹ * H₁ ^ 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [vn_ofLp, vn_ofLp]
    refine (rowObsF_hg hw (by positivity) hgm z).trans ?_
    have hs1 : Real.sqrt (∑ r, wR (ι := ι) (κ := κ) r ^ 2 * (G r).g₁ ^ 2) ≤
        H₁ * (Real.sqrt Q.α * Real.sqrt (Fintype.card ι) / Fintype.card ι) := by
      refine (Real.sqrt_le_sqrt hS).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hH1, hpi, Real.sqrt_div hα.le]
      have : Real.sqrt Q.α / Real.sqrt (Fintype.card ι) =
          Real.sqrt Q.α * Real.sqrt (Fintype.card ι) / Fintype.card ι := by
        rw [div_eq_div_iff (Real.sqrt_ne_zero'.2 hn) hn.ne', mul_assoc, Real.mul_self_sqrt hn.le]
      rw [this, mul_comm]
    have hz := norm_nonneg z
    have hsn := Real.sqrt_nonneg (Fintype.card ι : ℝ)
    calc Real.sqrt 2 * (Real.sqrt (∑ r, wR (ι := ι) (κ := κ) r ^ 2 * (G r).g₁ ^ 2) +
            (Fintype.card κ : ℝ)⁻¹ * H₂ * ‖z‖)
        ≤ Real.sqrt 2 * (H₁ * (Real.sqrt Q.α * Real.sqrt (Fintype.card ι) / Fintype.card ι) +
            (Q.α / Fintype.card ι) * H₂ * ‖z‖) := by rw [hpi]; gcongr
      _ = (Real.sqrt 2 * Real.sqrt Q.α * H₁ * Real.sqrt (Fintype.card ι) +
            Real.sqrt 2 * Q.α * H₂ * ‖z‖) / Fintype.card ι := by field_simp
      _ ≤ (Q.φ₁ * Real.sqrt (Fintype.card ι) + Q.φ₁ * ‖z‖) / Fintype.card ι := by gcongr
      _ = _ := by ring
  · refine opLe_mat ((rowObsF_op hw (by positivity) le_rfl hkm hk2 z).trans ?_)
    have e0 : (Fintype.card κ : ℝ)⁻¹ * H₂ + 0 * ‖z‖ = (Fintype.card κ : ℝ)⁻¹ * H₂ := by ring
    rw [e0, hpi]
    calc Q.α / Fintype.card ι * H₂ = Q.α * H₂ / Fintype.card ι := by ring
      _ ≤ Q.φ₂ / Fintype.card ι := div_le_div_of_nonneg_right hQ3 hn.le

end FamObs

/-! ### Part 2: `thm:obs-w2`(i)–(ii) jointly with row inputs under arbitrary `P.Inputs R` -/

namespace PopProb

variable {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K]
variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]
variable {S : Cols K} {P : PopProb S τ ΞL ΞR}
variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
variable {R : ∀ n, Measure ((ι n → ΞL) × (κ n → ΞR))} [∀ n, IsProbabilityMeasure (R n)]

local notation "θs" => Frozen.Core.thS

/-- Convergence of a row-input-dependent family of `C²` observables under `PR' R`. -/
lemma conv_obs_fam (Z : P.Sizes ι κ) (I : P.Inputs R) (D c : ℝ)
    (o : ∀ n, ((ι n → ΞL) × (κ n → ΞR)) → Frozen.Obs (EuclideanSpace ℝ ((ι n ⊕ κ n) × K)))
    (hm : ∀ n, Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
      (o n q.1).Φ ((P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)))
    (O : ∀ n w, Mask.OHyps (P.cst Z.hα D (Z.hnp n) (one_le_card (ι n))) (o n w))
    (hc : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => R n {w | ¬ |∫ g, (o n w).Φ ((P.inst P.fp w.1 w.2).core.X (θs 0 g))
      ∂(gaussPi (NC (ι n) (κ n) K + 1)) - c| ≤ δ}) atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => PR' (K := K) R n {q | t ≤ |(o n q.1).Φ ((P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)) - c|})
      atTop (𝓝 0) := by
  set Q := fun n => P.cst Z.hα D (Z.hnp n) (one_le_card (ι n)) with hQ
  have hsc : ∀ n, SameScalars (Q n) (Q 0) := fun n => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hs : Tendsto (fun n => (Q n).s) atTop atTop := by
    simp only [Est.Consts.s]; exact Real.tendsto_sqrt_atTop.comp Z.hn
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨u, hu1, hu0⟩ := (((tendsto_ofReal_div_sq (P.KFb P.fp (Q 0) 1)).eventually
    (ge_mem_nhds hε2)).and (eventually_gt_atTop 0)).exists
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * (1 + P.KB P.fp (Q 0)) ≤ t / 2 := by
    set b := |1 + P.KB P.fp (Q 0)| + 1 with hb
    have hb0 : 0 < b := by positivity
    refine ⟨min 1 (t / 2 / b), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have h1 : 1 + P.KB P.fp (Q 0) ≤ b := by rw [hb]; linarith [le_abs_self (1 + P.KB P.fp (Q 0))]
    have h0 : 0 ≤ min 1 (t / 2 / b) := le_min zero_le_one (by positivity)
    calc min 1 (t / 2 / b) * (1 + P.KB P.fp (Q 0)) ≤ min 1 (t / 2 / b) * b := mul_le_mul_of_nonneg_left h1 h0
      _ ≤ t / 2 / b * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb0.le
      _ = t / 2 := by field_simp
  have hbad := ((good_of_avg P.FL P.fp.QR I.hL P.fp.sokL hδ0).add
    (good_of_avg P.FR (P.α • P.fp.QL) I.hR (P.fp.sokR P.α) hδ0)).add (hc δ hδ0)
  simp only [add_zero] at hbad
  have hlim : Tendsto (fun n => (P.KA P.fp (Q 0) + P.KB P.fp (Q 0) + u) / (Q n).s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  filter_upwards [hbad.eventually (ge_mem_nhds hε2), hlim.eventually (gt_mem_nhds (half_pos ht))] with n h1 h2
  have hms : MeasurableSet {q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) |
      t ≤ |(o n q.1).Φ ((P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)) - c|} :=
    measurableSet_le measurable_const ((hm n).sub measurable_const).abs
  set BL : Set ((ι n → ΞL) × (κ n → ΞR)) := {w | ¬ Good P.FL P.PL P.fp.QR (-P.fp.χR) δ w.1} with hBL
  set BR : Set ((ι n → ΞL) × (κ n → ΞR)) :=
    {w | ¬ Good P.FR P.PR (P.α • P.fp.QL) (-(P.α • P.fp.χL)) δ w.2} with hBR
  set BC : Set ((ι n → ΞL) × (κ n → ΞR)) := {w | ¬ |∫ g, (o n w).Φ ((P.inst P.fp w.1 w.2).core.X (θs 0 g))
      ∂(gaussPi (NC (ι n) (κ n) K + 1)) - c| ≤ δ} with hBC
  refine (prod_le_of_sections (R n) (gaussPi (NC (ι n) (κ n) K + 1)) hms ((BL ∪ BR) ∪ BC)ᶜ
    (ε := ε / 2) fun w hw => ?_).trans ?_
  · simp only [Set.mem_compl_iff, Set.mem_union, not_or, hBL, hBR, hBC, Set.mem_setOf_eq, not_not] at hw
    refine le_trans (measure_mono fun g hg => ?_) ((P.fluctδ P.fp (P.cst_hyps Z.hα D (Z.hnp n)
      (one_le_card (ι n))) Z.hA P.fp_spec hδ0.le hδ1 hw.1.1 hw.1.2 (O n w) hw.2 hu0).trans ?_)
    · simp only [Set.mem_setOf_eq] at hg ⊢
      refine le_trans ?_ hg
      have e1 := P.KA_congr P.fp (hsc n)
      have e2 := P.KB_congr P.fp (hsc n)
      simp only [hQ] at e1 e2 h2 hδ2 ⊢
      rw [e1, e2]
      linarith
    · have e3 := P.KFb_congr P.fp (hsc n) 1
      simp only [hQ] at e3 hu1 ⊢
      rw [e3]
      exact hu1
  · rw [compl_compl]
    calc _ ≤ ε / 2 + ε / 2 := by
          refine add_le_add ?_ le_rfl
          exact ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans h1
      _ = ε := ENNReal.add_halves ε

private lemma tri3 {a aη c c' : ℝ} : |a - c| ≤ |aη - c'| + |aη - a| + |c' - c| := by
  have h := abs_add_three (aη - c') (a - aη) (c' - c)
  rw [abs_sub_comm a aη] at h
  have e : aη - c' + (a - aη) + (c' - c) = a - c := by ring
  rwa [e] at h

/-- Joint continuity and boundedness of the mollification `g_η(ξ, a) = molF (g(ξ, ·)) η a`. -/
private lemma continuous_molF_param {Ξ : Type*} [TopologicalSpace Ξ] [FirstCountableTopology Ξ]
    {g : Ξ × EuclideanSpace ℝ K → ℝ} (hg : Continuous g) {B L η : ℝ} (hB : ∀ q, |g q| ≤ B)
    (hη : 0 < η) (hL0 : 0 ≤ L) (hL : ∀ ξ a b, |g (ξ, a) - g (ξ, b)| ≤ L * ‖a - b‖) :
    Continuous (fun q : Ξ × EuclideanSpace ℝ K => molF (fun b => g (q.1, b)) η q.2) ∧
    (∀ q : Ξ × EuclideanSpace ℝ K, |molF (fun b => g (q.1, b)) η q.2| ≤ B) ∧
    (∀ q : Ξ × EuclideanSpace ℝ K, |molF (fun b => g (q.1, b)) η q.2 - g q| ≤ L * η) := by
  have hrho_c : Continuous (rhoD (K := K) η) := (contDiff_rhoD (n := 0)).continuous
  have hrho_int : Integrable (rhoD (K := K) η) volume := hrho_c.integrable_of_hasCompactSupport (hcs_rhoD hη)
  have happrox : ∀ q : Ξ × EuclideanSpace ℝ K, |molF (fun b => g (q.1, b)) η q.2 - g q| ≤ L * η := fun q =>
    molF_approx (φ := fun b => g (q.1, b)) hη hL0 (hL q.1) q.2
  have hbd : ∀ q : Ξ × EuclideanSpace ℝ K, |molF (fun b => g (q.1, b)) η q.2| ≤ B := fun q => by
    rw [molF_eq, ← Real.norm_eq_abs]
    have hi : Integrable (fun z : EuclideanSpace ℝ K => rhoD (K := K) η z * B) volume := hrho_int.mul_const B
    refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun z => ?_)).trans (le_of_eq ?_)
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (rhoD_nonneg hη z), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB _) (rhoD_nonneg hη z)
    · rw [integral_mul_const, integral_rhoD hη, one_mul]
  refine ⟨?_, hbd, happrox⟩
  have heq : (fun q : Ξ × EuclideanSpace ℝ K => molF (fun b => g (q.1, b)) η q.2) =
      fun q => ∫ z : EuclideanSpace ℝ K, rhoD (K := K) η z * g (q.1, q.2 - z) :=
    funext fun q => molF_eq _ _
  rw [heq]
  refine continuous_iff_continuousAt.2 fun q0 =>
    continuousAt_of_dominated (bound := fun z : EuclideanSpace ℝ K => rhoD (K := K) η z * B)
      (Eventually.of_forall fun q =>
        (hrho_c.mul (hg.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable)
      (Eventually.of_forall fun q => ae_of_all _ fun z => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (rhoD_nonneg hη z), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB _) (rhoD_nonneg hη z))
      (hrho_int.mul_const B)
      (ae_of_all _ fun z =>
        (continuous_const.mul (hg.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)))).continuousAt)

/-- **Joint row averages for arbitrary `P.Inputs R`, `L`-rows**: `g(ξ, a)` continuous, bounded, and
`L`-Lipschitz in `a` uniformly in `ξ`. -/
theorem convJL' (Z : P.Sizes ι κ) (I : P.Inputs R) {g : ΞL × EuclideanSpace ℝ K → ℝ}
    (hg : Continuous g) {B L : ℝ} (hB : ∀ q, |g q| ≤ B) (hL0 : 0 ≤ L)
    (hL : ∀ ξ a b, |g (ξ, a) - g (ξ, b)| ≤ L * ‖a - b‖) :
    W2.ConvP (PR' (K := K) R) (fun n q => empM (P.pairL q)) P.limJL g := by
  have := P.pL
  intro t ht
  set η : ℝ := t / (4 * (L + 1))
  have hη : 0 < η := by positivity
  have hLη : L * η ≤ t / 4 := by
    have h1 : L ≤ L + 1 := by linarith
    have h2 : L * (t / (4 * (L + 1))) ≤ (L + 1) * (t / (4 * (L + 1))) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    refine h2.trans (le_of_eq ?_); field_simp
  set gη : ΞL × EuclideanSpace ℝ K → ℝ := fun q => molF (fun b => g (q.1, b)) η q.2
  obtain ⟨hgη_c, hgη_B, hgη_a⟩ := continuous_molF_param hg hB hη hL0 hL
  set H₁ : ℝ := L
  set H₂ : ℝ := cK K * L / η
  have hH₂ : 0 ≤ H₂ := by have := cK_nonneg (K := K); positivity
  set D : ℝ := Real.sqrt 2 * (H₁ + H₂) + H₂
  have hD : D ≤ |D| := le_abs_self D
  have hα := Z.hα
  have hQ1 : ∀ n, Real.sqrt 2 * H₁ ≤ (P.cst Z.hα D (Z.hnp n) (one_le_card (ι n))).φ₁ := fun n => by
    simp only [cst]; nlinarith [Real.sqrt_nonneg 2]
  have hQ2 : ∀ n, Real.sqrt 2 * H₂ ≤ (P.cst Z.hα D (Z.hnp n) (one_le_card (ι n))).φ₁ := fun n => by
    simp only [cst]; nlinarith [Real.sqrt_nonneg 2]
  have hQ3 : ∀ n, H₂ ≤ (P.cst Z.hα D (Z.hnp n) (one_le_card (ι n))).φ₂ := fun n => by
    simp only [cst]; nlinarith [Real.sqrt_nonneg 2]
  set o : ∀ n, ((ι n → ΞL) × (κ n → ΞR)) → Frozen.Obs (EuclideanSpace ℝ ((ι n ⊕ κ n) × K)) :=
    fun n w => famObsL (κ := κ n) fun i => mollify (fun b => g (w.1 i, b)) hη hL0 (hL (w.1 i))
  have hoΦ : ∀ n w z, (o n w).Φ z = (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, gη (w.1 i, rowL (Sum.inl i) z) :=
    fun n w z => by rw [famObsL_Φ]; rfl
  have hm : ∀ n, Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
      (o n q.1).Φ ((P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)) := fun n => by
    have e : (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
        (o n q.1).Φ ((P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2))) =
        fun q => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, gη (P.pairL q i) :=
      funext fun q => hoΦ n q.1 _
    rw [e]
    exact (continuous_const.mul (continuous_finsetSum _ fun i _ => hgη_c.comp (continuous_pairL i))).measurable
  have htest : Test P.FL (barJ P.FL P.fp.QR (-P.fp.χR) gη) :=
    test_rE P.FL P.fp.QR (cont_gsol P.FL (-P.fp.χR) hgη_c) le_rfl le_rfl
      fun ξ z => by simpa using hgη_B (ξ, P.FL.sol ξ (-P.fp.χR) z)
  have hmean : ∀ n w, ∫ z, (o n w).Φ ((P.inst P.fp w.1 w.2).core.X (θs 0 z)) ∂(gaussPi (NC (ι n) (κ n) K + 1)) =
      (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, barJ P.FL P.fp.QR (-P.fp.χR) gη (w.1 i) := fun n w => by
    simp_rw [hoΦ, P.xL_eq P.fp w.1 w.2]
    exact mean_sideJ P.FL P.fp.QR (-P.fp.χR) w.1 (P.inst P.fp w.1 w.2) Sum.inl
      (fun i => (P.inst P.fp w.1 w.2).noiseCov_ur (Sum.inl i)) hgη_c hgη_B
  have hconv := conv_obs_fam Z I D (∫ x, barJ P.FL P.fp.QR (-P.fp.χR) gη x ∂P.PL) o hm
    (fun n w => ohyps_famL _ _ hL0 hH₂ (fun _ => le_rfl) (fun _ => le_rfl) (hQ1 n) (hQ2 n) (hQ3 n))
    (fun δ hδ => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (I.hL _ htest δ hδ)
      (fun _ => bot_le) fun n => measure_mono fun w hw => by
        simp only [Set.mem_setOf_eq, not_le] at hw ⊢
        rw [hmean] at hw; exact hw.le) (half_pos ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => bot_le) fun n =>
    measure_mono fun q hq => ?_
  simp only [Set.mem_setOf_eq, integral_empM' _ hg.measurable] at hq ⊢
  rw [hoΦ]
  change t / 2 ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, gη (P.pairL q i) - _|
  have h1 : |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, gη (P.pairL q i) -
      (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, g (P.pairL q i)| ≤ L * η := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact abs_avg_le fun i => hgη_a (P.pairL q i)
  have h2 : |∫ x, barJ P.FL P.fp.QR (-P.fp.χR) gη x ∂P.PL - ∫ y, g y ∂P.limJL| ≤ L * η := by
    rw [← integral_lawJ P.FL P.fp.QR (-P.fp.χR) P.PL hgη_c hgη_B]
    change |∫ y, gη y ∂P.limJL - ∫ y, g y ∂P.limJL| ≤ L * η
    have i1 : Integrable gη P.limJL := (integrable_const B).mono' hgη_c.aestronglyMeasurable
      (ae_of_all _ fun y => hgη_B y)
    have i2 : Integrable g P.limJL := (integrable_const B).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun y => hB y)
    rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (L * η)) (ae_of_all _ fun y => hgη_a y)).trans ?_
    simp
  have htri : |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, g (P.pairL q i) - ∫ y, g y ∂P.limJL| ≤
      |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, gη (P.pairL q i) - ∫ x, barJ P.FL P.fp.QR (-P.fp.χR) gη x ∂P.PL| +
      |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, gη (P.pairL q i) - (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, g (P.pairL q i)| +
      |∫ x, barJ P.FL P.fp.QR (-P.fp.χR) gη x ∂P.PL - ∫ y, g y ∂P.limJL| := by
    exact tri3
  linarith

/-- **Joint row averages for arbitrary `P.Inputs R`, `R`-rows.** -/
theorem convJR' (Z : P.Sizes ι κ) (I : P.Inputs R) {g : ΞR × EuclideanSpace ℝ K → ℝ}
    (hg : Continuous g) {B L : ℝ} (hB : ∀ q, |g q| ≤ B) (hL0 : 0 ≤ L)
    (hL : ∀ ξ a b, |g (ξ, a) - g (ξ, b)| ≤ L * ‖a - b‖) :
    W2.ConvP (PR' (K := K) R) (fun n q => empM (P.pairR q)) P.limJR g := by
  have := P.pR
  intro t ht
  set Sg := P.α • P.fp.QL with hSg
  set T := -(P.α • P.fp.χL) with hT
  set η : ℝ := t / (4 * (L + 1))
  have hη : 0 < η := by positivity
  have hLη : L * η ≤ t / 4 := by
    have h1 : L ≤ L + 1 := by linarith
    have h2 : L * (t / (4 * (L + 1))) ≤ (L + 1) * (t / (4 * (L + 1))) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    refine h2.trans (le_of_eq ?_); field_simp
  set gη : ΞR × EuclideanSpace ℝ K → ℝ := fun q => molF (fun b => g (q.1, b)) η q.2
  obtain ⟨hgη_c, hgη_B, hgη_a⟩ := continuous_molF_param hg hB hη hL0 hL
  set H₁ : ℝ := L
  set H₂ : ℝ := cK K * L / η
  have hH₂ : 0 ≤ H₂ := by have := cK_nonneg (K := K); positivity
  have hα := Z.hα
  set D : ℝ := Real.sqrt 2 * Real.sqrt P.α * H₁ + Real.sqrt 2 * P.α * H₂ + P.α * H₂
  have hD : D ≤ |D| := le_abs_self D
  have m1 : 0 ≤ Real.sqrt 2 * Real.sqrt P.α * H₁ := by positivity
  have m2 : 0 ≤ Real.sqrt 2 * P.α * H₂ := by positivity
  have m3 : 0 ≤ P.α * H₂ := by positivity
  have hQ1 : ∀ n, Real.sqrt 2 * Real.sqrt P.α * H₁ ≤ (P.cst Z.hα D (Z.hnp n) (one_le_card (ι n))).φ₁ := fun n => by
    simp only [cst]; linarith
  have hQ2 : ∀ n, Real.sqrt 2 * P.α * H₂ ≤ (P.cst Z.hα D (Z.hnp n) (one_le_card (ι n))).φ₁ := fun n => by
    simp only [cst]; linarith
  have hQ3 : ∀ n, P.α * H₂ ≤ (P.cst Z.hα D (Z.hnp n) (one_le_card (ι n))).φ₂ := fun n => by
    simp only [cst]; linarith
  set o : ∀ n, ((ι n → ΞL) × (κ n → ΞR)) → Frozen.Obs (EuclideanSpace ℝ ((ι n ⊕ κ n) × K)) :=
    fun n w => famObsR (ι := ι n) fun j => mollify (fun b => g (w.2 j, b)) hη hL0 (hL (w.2 j))
  have hoΦ : ∀ n w z, (o n w).Φ z = (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, gη (w.2 j, rowL (Sum.inr j) z) :=
    fun n w z => by rw [famObsR_Φ]; rfl
  have hm : ∀ n, Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
      (o n q.1).Φ ((P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)) := fun n => by
    have e : (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
        (o n q.1).Φ ((P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2))) =
        fun q => (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, gη (P.pairR q j) :=
      funext fun q => hoΦ n q.1 _
    rw [e]
    exact (continuous_const.mul (continuous_finsetSum _ fun j _ => hgη_c.comp (continuous_pairR j))).measurable
  have htest : Test P.FR (barJ P.FR Sg T gη) :=
    test_rE P.FR Sg (cont_gsol P.FR T hgη_c) le_rfl le_rfl
      fun ξ z => by simpa using hgη_B (ξ, P.FR.sol ξ T z)
  have hmean : ∀ n w, ∫ z, (o n w).Φ ((P.inst P.fp w.1 w.2).core.X (θs 0 z)) ∂(gaussPi (NC (ι n) (κ n) K + 1)) =
      (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, barJ P.FR Sg T gη (w.2 j) := fun n w => by
    have hr : (Fintype.card (ι n) : ℝ) / (Fintype.card (κ n) : ℝ) = P.α :=
      np_ratio (P.cst Z.hα D (Z.hnp n) (one_le_card (ι n)))
    simp_rw [hoΦ, P.xR_eq P.fp w.1 w.2 hr]
    exact mean_sideJ P.FR Sg T w.2 (P.inst P.fp w.1 w.2) Sum.inr
      (fun j => by rw [(P.inst P.fp w.1 w.2).noiseCov_ur (Sum.inr j), hr]; rfl) hgη_c hgη_B
  have hconv := conv_obs_fam Z I D (∫ x, barJ P.FR Sg T gη x ∂P.PR) o hm
    (fun n w => ohyps_famR _ _ hL0 hH₂ (fun _ => le_rfl) (fun _ => le_rfl) (hQ1 n) (hQ2 n) (hQ3 n))
    (fun δ hδ => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (I.hR _ htest δ hδ)
      (fun _ => bot_le) fun n => measure_mono fun w hw => by
        simp only [Set.mem_setOf_eq, not_le] at hw ⊢
        rw [hmean] at hw; exact hw.le) (half_pos ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => bot_le) fun n =>
    measure_mono fun q hq => ?_
  simp only [Set.mem_setOf_eq, integral_empM' _ hg.measurable] at hq ⊢
  rw [hoΦ]
  change t / 2 ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, gη (P.pairR q j) - _|
  have h1 : |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, gη (P.pairR q j) -
      (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, g (P.pairR q j)| ≤ L * η := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact abs_avg_le fun j => hgη_a (P.pairR q j)
  have h2 : |∫ x, barJ P.FR Sg T gη x ∂P.PR - ∫ y, g y ∂P.limJR| ≤ L * η := by
    rw [← integral_lawJ P.FR Sg T P.PR hgη_c hgη_B]
    change |∫ y, gη y ∂P.limJR - ∫ y, g y ∂P.limJR| ≤ L * η
    have i1 : Integrable gη P.limJR := (integrable_const B).mono' hgη_c.aestronglyMeasurable
      (ae_of_all _ fun y => hgη_B y)
    have i2 : Integrable g P.limJR := (integrable_const B).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun y => hB y)
    rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (L * η)) (ae_of_all _ fun y => hgη_a y)).trans ?_
    simp
  have htri : |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, g (P.pairR q j) - ∫ y, g y ∂P.limJR| ≤
      |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, gη (P.pairR q j) - ∫ x, barJ P.FR Sg T gη x ∂P.PR| +
      |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, gη (P.pairR q j) - (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, g (P.pairR q j)| +
      |∫ x, barJ P.FR Sg T gη x ∂P.PR - ∫ y, g y ∂P.limJR| := by
    exact tri3
  linarith

/-- **`thm:obs-w2`(ii) jointly with a continuous readout `j(ξ)` under arbitrary `P.Inputs R`, `L`-rows**
(bounded a.e.-continuous test functions, and quadratic-growth test functions when `‖j ·‖²` is a `Test`). -/
theorem weakJL' {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (Z : P.Sizes ι κ) (I : P.Inputs R) {j : ΞL → E} (hj : Continuous j) :
    (∀ (f : E × EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ q, |f q| ≤ M) →
      (∀ᵐ q ∂(P.limJLj j), ContinuousAt f q) →
      W2.ConvP (PR' (K := K) R) (fun n q => empM (P.pairJL j q)) (P.limJLj j) f) ∧
    (Test P.FL (fun x => ‖j x‖ ^ 2) → Integrable (fun x => ‖j x‖ ^ 2) P.PL →
      ∀ (f : E × EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C →
        (∀ q, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) →
        W2.ConvP (PR' (K := K) R) (fun n q => empM (P.pairJL j q)) (P.limJLj j) f) := by
  have := P.pL
  have := limJLj_prob (P := P) hj
  have hae : ∀ (f : E × EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ q, |f q| ≤ M) →
      (∀ᵐ q ∂(P.limJLj j), ContinuousAt f q) →
      W2.ConvP (PR' (K := K) R) (fun n q => empM (P.pairJL j q)) (P.limJLj j) f :=
    fun f M hfm hM hc => W2.convP_aecont (fun n ω => empM_prob _) (fun Kg g M hg hM => by
      have hgj : Continuous fun q : ΞL × EuclideanSpace ℝ K => g (j q.1, q.2) :=
        hg.continuous.comp (cont_jL (K := K) hj)
      refine convP_congr (f := fun q : ΞL × EuclideanSpace ℝ K => g (j q.1, q.2)) (fun n ω => ?_) ?_
        (convJL' Z I (g := fun q => g (j q.1, q.2)) hgj (fun q => hM _) Kg.2 fun ξ a b => ?_)
      · rw [integral_empM' _ hg.continuous.measurable, integral_empM' _ hgj.measurable]; rfl
      · rw [limJLj, integral_map (cont_jL hj).measurable.aemeasurable hg.continuous.aestronglyMeasurable]
      · have h := hg.dist_le_mul (j ξ, a) (j ξ, b)
        rwa [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h) hfm hM hc
  refine ⟨hae, fun htest hj2 f C hf hC hfw => ?_⟩
  have e1 := limJLj_fst (P := P) hj
  have e2 := limJLj_snd (P := P) hj
  have eI : ∫ x, ‖x‖ ^ 2 ∂(P.PL.map j) = ∫ x, ‖j x‖ ^ 2 ∂P.PL :=
    integral_map hj.measurable.aemeasurable (cont_nsq _).aestronglyMeasurable
  refine quad_pair (fun n q => P.pairJL j q) (fun g M hg hM => hae g M hg.measurable hM
    (ae_of_all _ fun x => hg.continuousAt)) ?_ ?_ ?_ ?_ hf hC hfw
  · rw [e1]; exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable hj.measurable.aemeasurable).2 hj2
  · rw [e2]; exact sq_of_one (integrable_sq_lawF P.FL P.fp.QR P.PL P.fp.sokL Z.mL)
  · rw [e1]
    intro t ht
    rw [eI]
    have hp : ∀ n, {q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) |
        t ≤ |∫ x, ‖x‖ ^ 2 ∂(empM fun i => (P.pairJL j q i).1) - ∫ x, ‖j x‖ ^ 2 ∂P.PL|} =
        {q | q.1 ∈ {w : (ι n → ΞL) × (κ n → ΞR) | t ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖j (w.1 i)‖ ^ 2 -
          ∫ x, ‖j x‖ ^ 2 ∂P.PL|}} := fun n => by
      ext q; simp only [Set.mem_setOf_eq, integral_empM]; rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (I.hL _ htest t ht) (fun _ => bot_le) fun n => ?_
    simp only [hp]
    exact prod_fst_le _ _ _
  · rw [e2]; exact (weakL' Z I).2.1

/-- **`thm:obs-w2`(ii) jointly with a continuous readout `j(ς)` under arbitrary `P.Inputs R`, `R`-rows.** -/
theorem weakJR' {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (Z : P.Sizes ι κ) (I : P.Inputs R) {j : ΞR → E} (hj : Continuous j) :
    (∀ (f : E × EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ q, |f q| ≤ M) →
      (∀ᵐ q ∂(P.limJRj j), ContinuousAt f q) →
      W2.ConvP (PR' (K := K) R) (fun n q => empM (P.pairJR j q)) (P.limJRj j) f) ∧
    (Test P.FR (fun x => ‖j x‖ ^ 2) → Integrable (fun x => ‖j x‖ ^ 2) P.PR →
      ∀ (f : E × EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C →
        (∀ q, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) →
        W2.ConvP (PR' (K := K) R) (fun n q => empM (P.pairJR j q)) (P.limJRj j) f) := by
  have := P.pR
  have := limJRj_prob (P := P) hj
  have hae : ∀ (f : E × EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ q, |f q| ≤ M) →
      (∀ᵐ q ∂(P.limJRj j), ContinuousAt f q) →
      W2.ConvP (PR' (K := K) R) (fun n q => empM (P.pairJR j q)) (P.limJRj j) f :=
    fun f M hfm hM hc => W2.convP_aecont (fun n ω => empM_prob _) (fun Kg g M hg hM => by
      have hgj : Continuous fun q : ΞR × EuclideanSpace ℝ K => g (j q.1, q.2) :=
        hg.continuous.comp (cont_jR (K := K) hj)
      refine convP_congr (f := fun q : ΞR × EuclideanSpace ℝ K => g (j q.1, q.2)) (fun n ω => ?_) ?_
        (convJR' Z I (g := fun q => g (j q.1, q.2)) hgj (fun q => hM _) Kg.2 fun ξ a b => ?_)
      · rw [integral_empM' _ hg.continuous.measurable, integral_empM' _ hgj.measurable]; rfl
      · rw [limJRj, integral_map (cont_jR hj).measurable.aemeasurable hg.continuous.aestronglyMeasurable]
      · have h := hg.dist_le_mul (j ξ, a) (j ξ, b)
        rwa [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h) hfm hM hc
  refine ⟨hae, fun htest hj2 f C hf hC hfw => ?_⟩
  have e1 := limJRj_fst (P := P) hj
  have e2 := limJRj_snd (P := P) hj
  have eI : ∫ x, ‖x‖ ^ 2 ∂(P.PR.map j) = ∫ x, ‖j x‖ ^ 2 ∂P.PR :=
    integral_map hj.measurable.aemeasurable (cont_nsq _).aestronglyMeasurable
  refine quad_pair (fun n q => P.pairJR j q) (fun g M hg hM => hae g M hg.measurable hM
    (ae_of_all _ fun x => hg.continuousAt)) ?_ ?_ ?_ ?_ hf hC hfw
  · rw [e1]; exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable hj.measurable.aemeasurable).2 hj2
  · rw [e2]; exact sq_of_one (integrable_sq_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) Z.mR)
  · rw [e1]
    intro t ht
    rw [eI]
    have hp : ∀ n, {q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) |
        t ≤ |∫ x, ‖x‖ ^ 2 ∂(empM fun j' => (P.pairJR j q j').1) - ∫ x, ‖j x‖ ^ 2 ∂P.PR|} =
        {q | q.1 ∈ {w : (ι n → ΞL) × (κ n → ΞR) | t ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ j', ‖j (w.2 j')‖ ^ 2 -
          ∫ x, ‖j x‖ ^ 2 ∂P.PR|}} := fun n => by
      ext q; simp only [Set.mem_setOf_eq, integral_empM]; rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (I.hR _ htest t ht) (fun _ => bot_le) fun n => ?_
    simp only [hp]
    exact prod_fst_le _ _ _
  · rw [e2]; exact (weakR' Z I).2.1

/-- **`thm:obs-w2`(i) jointly with a continuous readout `j(ξ)` under arbitrary `P.Inputs R`, `L`-rows.** -/
theorem w2JL' {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [ProperSpace E] (Z : P.Sizes ι κ) (I : P.Inputs R)
    {j : ΞL → E} (hj : Continuous j) (htest : Test P.FL (fun x => ‖j x‖ ^ 2))
    (hj2 : Integrable (fun x => ‖j x‖ ^ 2) P.PL) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => PR' (K := K) R n
      {q | ENNReal.ofReal ε ≤ W2.W2sq (empM (P.pairJL j q)) (P.limJLj j)}) atTop (𝓝 0) := by
  have := P.pL
  have := limJLj_prob (P := P) hj
  refine W2.w2_of_convP (fun n q => empM_prob _) (fun n q => integrable_empM _ _) (integrable_prodSq ?_ ?_)
    fun f hf hb => (weakJL' Z I hj).2 htest hj2 f 1 hf zero_le_one fun q => by
      rw [one_mul]; exact (hb q).trans (by linarith [norm_prod_sq q])
  · rw [limJLj_fst hj]
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable hj.measurable.aemeasurable).2 hj2
  · rw [limJLj_snd hj]
    exact sq_of_one (integrable_sq_lawF P.FL P.fp.QR P.PL P.fp.sokL Z.mL)

/-- **`thm:obs-w2`(i) jointly with a continuous readout `j(ς)` under arbitrary `P.Inputs R`, `R`-rows.** -/
theorem w2JR' {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [ProperSpace E] (Z : P.Sizes ι κ) (I : P.Inputs R)
    {j : ΞR → E} (hj : Continuous j) (htest : Test P.FR (fun x => ‖j x‖ ^ 2))
    (hj2 : Integrable (fun x => ‖j x‖ ^ 2) P.PR) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => PR' (K := K) R n
      {q | ENNReal.ofReal ε ≤ W2.W2sq (empM (P.pairJR j q)) (P.limJRj j)}) atTop (𝓝 0) := by
  have := P.pR
  have := limJRj_prob (P := P) hj
  refine W2.w2_of_convP (fun n q => empM_prob _) (fun n q => integrable_empM _ _) (integrable_prodSq ?_ ?_)
    fun f hf hb => (weakJR' Z I hj).2 htest hj2 f 1 hf zero_le_one fun q => by
      rw [one_mul]; exact (hb q).trans (by linarith [norm_prod_sq q])
  · rw [limJRj_fst hj]
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable hj.measurable.aemeasurable).2 hj2
  · rw [limJRj_snd hj]
    exact sq_of_one (integrable_sq_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) Z.mR)

/-! ### Part 3: Two-sided exchangeability & uniform second-moment bounds under `InvL R ∧ InvR R` -/

lemma mp_permΩ' (hL : InvL R) (hR : InvR R) (n : ℕ) (σ : Equiv.Perm (ι n)) (ρ : Equiv.Perm (κ n)) :
    MeasurePreserving (permΩ (K := K) σ ρ) (PR' (K := K) R n) (PR' (K := K) R n) := by
  have h1 : MeasurePreserving (fun w : (ι n → ΞL) × (κ n → ΞR) => (w.1 ∘ σ, w.2 ∘ ρ)) (R n) (R n) := by
    have hcomp : (fun w : (ι n → ΞL) × (κ n → ΞR) => (w.1 ∘ σ, w.2 ∘ ρ)) =
        (fun w : (ι n → ΞL) × (κ n → ΞR) => (w.1, w.2 ∘ ρ)) ∘
        (fun w : (ι n → ΞL) × (κ n → ΞR) => (w.1 ∘ σ, w.2)) := rfl
    rw [hcomp]
    exact (hR n ρ).comp (hL n σ)
  exact h1.prod (mp_comp_perm _ (permC σ ρ))

/-- Two-sided exchangeability of the rows under `InvL R ∧ InvR R`. -/
lemma exch2_rows' (hL : InvL R) (hR : InvR R) (n : ℕ) :
    Exch2 (PR' (K := K) R n) (fun q (i : ι n) => P.rows q (Sum.inl i))
      (fun q (j : κ n) => P.rows q (Sum.inr j)) := fun σ ρ =>
  exch2_of_mp (mp_permΩ' hL hR n σ ρ) (measurable_pi_iff.2 fun i => (P.continuous_rows _).measurable)
    (measurable_pi_iff.2 fun j => (P.continuous_rows _).measurable) σ ρ
    (fun q => funext fun i => P.rows_perm σ ρ q (Sum.inl i))
    (fun q => funext fun j => P.rows_perm σ ρ q (Sum.inr j))

/-- Two-sided exchangeability of `(j(ξ_i), ℓ_i)` and `(j'(ς_j), ρ_j)` under `InvL R ∧ InvR R`. -/
lemma exch2_pairE' {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    (hL : InvL R) (hR : InvR R) {j : ΞL → E₁} (hj : Continuous j) {j' : ΞR → E₂} (hj' : Continuous j') (n : ℕ) :
    Exch2 (PR' (K := K) R n) (P.pairEL j) (P.pairER j') := fun σ ρ =>
  exch2_of_mp (mp_permΩ' hL hR n σ ρ) (measurable_pi_iff.2 fun i => measurable_pairEL hj i)
    (measurable_pi_iff.2 fun k => measurable_pairER hj' k) σ ρ
    (fun q => funext fun i => by simp only [pairEL, pairJL, pairL, P.rows_perm σ ρ q, Function.comp]; rfl)
    (fun q => funext fun k => by simp only [pairER, pairJR, pairR, P.rows_perm σ ρ q, Function.comp]; rfl)

/-- Uniform second-moment bound on `‖x₁‖²` under `PR' R n`. -/
lemma row_sq_total' (Z : P.Sizes ι κ) {HL HR : ℝ}
    (h1 : ∀ n i, Integrable (fun w => g0sq P.FL (w.1 i)) (R n) ∧ ∫ w, g0sq P.FL (w.1 i) ∂(R n) ≤ HL)
    (h2 : ∀ n j, Integrable (fun w => g0sq P.FR (w.2 j)) (R n) ∧ ∫ w, g0sq P.FR (w.2 j) ∂(R n) ≤ HR)
    (n : ℕ) :
    Integrable (fun q => ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)‖ ^ 2) (PR' (K := K) R n) ∧
    ∫ q, ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)‖ ^ 2 ∂(PR' (K := K) R n) ≤
      κC (P.A0 P.fp) P.α (Fintype.card K) S.YL.m * (HL + HR / P.α) * (Fintype.card (ι n) : ℝ) := by
  let hQ := P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n))
  have hα := Z.hα
  have hnp : (Fintype.card (ι n) : ℝ) / (Fintype.card (κ n) : ℝ) = P.α := np_ratio hQ
  obtain ⟨ig, mg⟩ := P.Bx_moment P.fp (Q := hQ) rfl
  have iw : Integrable (fun w : (ι n → ΞL) × (κ n → ΞR) =>
      ∑ i, g0sq P.FL (w.1 i) + ∑ j, g0sq P.FR (w.2 j)) (R n) :=
    (integrable_finsetSum _ fun i _ => (h1 n i).1).add (integrable_finsetSum _ fun j _ => (h2 n j).1)
  have hprod : Integrable (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
      (P.Bx P.fp q.2 ^ (S.YL.m - 1)) ^ 2 * (∑ i, g0sq P.FL (q.1.1 i) + ∑ j, g0sq P.FR (q.1.2 j)))
      (PR' (K := K) R n) := by
    have := iw.mul_prod ig
    refine this.congr (Eventually.of_forall fun q => mul_comm _ _)
  have hcont : Continuous fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
      ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)‖ ^ 2 := (P.continuous_X P.fp).norm.pow 2
  have hint : Integrable (fun q => ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)‖ ^ 2) (PR' (K := K) R n) :=
    hprod.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact P.normX_sq_le P.fp hnp q.1.1 q.1.2 q.2)
  refine ⟨hint, ?_⟩
  have hle : ∫ q, ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)‖ ^ 2 ∂(PR' (K := K) R n) ≤
      ∫ q, (P.Bx P.fp q.2 ^ (S.YL.m - 1)) ^ 2 * (∑ i, g0sq P.FL (q.1.1 i) + ∑ j, g0sq P.FR (q.1.2 j))
        ∂(PR' (K := K) R n) :=
    integral_mono hint hprod fun q => P.normX_sq_le P.fp hnp q.1.1 q.1.2 q.2
  have heq : ∫ q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ),
      (P.Bx P.fp q.2 ^ (S.YL.m - 1)) ^ 2 * (∑ i, g0sq P.FL (q.1.1 i) + ∑ j, g0sq P.FR (q.1.2 j))
      ∂(PR' (K := K) R n) =
      (∫ w, (∑ i, g0sq P.FL (w.1 i) + ∑ j, g0sq P.FR (w.2 j)) ∂(R n)) *
      (∫ g, (P.Bx (ι := ι n) (κ := κ n) P.fp g ^ (S.YL.m - 1)) ^ 2 ∂(gaussPi (NC (ι n) (κ n) K + 1))) := by
    have e : (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
        (P.Bx P.fp q.2 ^ (S.YL.m - 1)) ^ 2 * (∑ i, g0sq P.FL (q.1.1 i) + ∑ j, g0sq P.FR (q.1.2 j))) =
        fun q => (∑ i, g0sq P.FL (q.1.1 i) + ∑ j, g0sq P.FR (q.1.2 j)) * (P.Bx P.fp q.2 ^ (S.YL.m - 1)) ^ 2 :=
      funext fun q => mul_comm _ _
    rw [e]
    exact integral_prod_mul (fun w : (ι n → ΞL) × (κ n → ΞR) => ∑ i, g0sq P.FL (w.1 i) + ∑ j, g0sq P.FR (w.2 j))
      (fun g => (P.Bx (ι := ι n) (κ := κ n) P.fp g ^ (S.YL.m - 1)) ^ 2)
  have hw_le : ∫ w, (∑ i, g0sq P.FL (w.1 i) + ∑ j, g0sq P.FR (w.2 j)) ∂(R n) ≤
      (HL + HR / P.α) * (Fintype.card (ι n) : ℝ) := by
    rw [integral_add (integrable_finsetSum _ fun i _ => (h1 n i).1)
      (integrable_finsetSum _ fun j _ => (h2 n j).1),
      integral_finsetSum _ fun i _ => (h1 n i).1,
      integral_finsetSum _ fun j _ => (h2 n j).1]
    have s1 : ∑ i : ι n, ∫ w, g0sq P.FL (w.1 i) ∂(R n) ≤ (Fintype.card (ι n) : ℝ) * HL :=
      (sum_le_sum fun i _ => (h1 n i).2).trans (by simp)
    have s2 : ∑ j : κ n, ∫ w, g0sq P.FR (w.2 j) ∂(R n) ≤ (Fintype.card (κ n) : ℝ) * HR :=
      (sum_le_sum fun j _ => (h2 n j).2).trans (by simp)
    have hp_eq : (Fintype.card (κ n) : ℝ) = (Fintype.card (ι n) : ℝ) / P.α := by
      rw [Z.hnp n]; field_simp
    rw [hp_eq] at s2
    have hnn : (Fintype.card (ι n) : ℝ) * HL + (Fintype.card (ι n) : ℝ) / P.α * HR =
        (HL + HR / P.α) * (Fintype.card (ι n) : ℝ) := by ring
    linarith
  have hw_nn : 0 ≤ ∫ w, (∑ i, g0sq P.FL (w.1 i) + ∑ j, g0sq P.FR (w.2 j)) ∂(R n) :=
    integral_nonneg fun w => add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hg_nn : 0 ≤ ∫ g, (P.Bx (ι := ι n) (κ := κ n) P.fp g ^ (S.YL.m - 1)) ^ 2 ∂(gaussPi (NC (ι n) (κ n) K + 1)) :=
    integral_nonneg fun _ => sq_nonneg _
  have hκ_nn : 0 ≤ κC (P.A0 P.fp) P.α (Fintype.card K) S.YL.m := hg_nn.trans mg
  refine hle.trans ?_
  rw [heq]
  calc _ ≤ ((HL + HR / P.α) * (Fintype.card (ι n) : ℝ)) * κC (P.A0 P.fp) P.α (Fintype.card K) S.YL.m :=
        mul_le_mul hw_le mg hg_nn (hw_nn.trans hw_le)
    _ = _ := by ring

/-- Uniform second moment of each `L`-row under `InvL R ∧ InvR R`. -/
lemma rowL_sq' (Z : P.Sizes ι κ) (hL : InvL R) (hR : InvR R) {HL HR : ℝ}
    (h1 : ∀ n i, Integrable (fun w => g0sq P.FL (w.1 i)) (R n) ∧ ∫ w, g0sq P.FL (w.1 i) ∂(R n) ≤ HL)
    (h2 : ∀ n j, Integrable (fun w => g0sq P.FR (w.2 j)) (R n) ∧ ∫ w, g0sq P.FR (w.2 j) ∂(R n) ≤ HR)
    (n : ℕ) (i : ι n) :
    Integrable (fun q => ‖P.rows q (Sum.inl i)‖ ^ 2) (PR' (K := K) R n) ∧
    ∫ q, ‖P.rows q (Sum.inl i)‖ ^ 2 ∂(PR' (K := K) R n) ≤
      κC (P.A0 P.fp) P.α (Fintype.card K) S.YL.m * (HL + HR / P.α) := by
  obtain ⟨htot, hle⟩ := row_sq_total' Z h1 h2 n
  have hint : ∀ i' : ι n, Integrable (fun q => ‖P.rows q (Sum.inl i')‖ ^ 2) (PR' (K := K) R n) := fun i' =>
    htot.mono' ((P.continuous_rows (Sum.inl i')).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun q => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_rowL_le (Sum.inl i') _) 2)
  refine ⟨hint i, ?_⟩
  have hsame : ∀ i' : ι n, ∫ q, ‖P.rows q (Sum.inl i')‖ ^ 2 ∂(PR' (K := K) R n) =
      ∫ q, ‖P.rows q (Sum.inl i)‖ ^ 2 ∂(PR' (K := K) R n) := fun i' => by
    let σ : Equiv.Perm (ι n) := Equiv.swap i' i
    have hmp := mp_permΩ' (K := K) hL hR n σ (1 : Equiv.Perm (κ n))
    have hcomp : (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
        ‖P.rows q (Sum.inl i')‖ ^ 2) ∘ permΩ (K := K) σ (1 : Equiv.Perm (κ n)) =
        fun q => ‖P.rows q (Sum.inl i)‖ ^ 2 := funext fun q => by
      simp only [Function.comp, P.rows_perm σ (1 : Equiv.Perm (κ n)) q (Sum.inl i'), σ, Sum.map_inl, Equiv.swap_apply_left]
    have h := integral_map (μ := PR' (K := K) R n) hmp.measurable.aemeasurable
      (f := fun q => ‖P.rows q (Sum.inl i')‖ ^ 2)
      ((P.continuous_rows (Sum.inl i')).norm.pow 2).aestronglyMeasurable
    rw [hmp.map_eq] at h
    rw [h]
    exact integral_congr_ae (ae_of_all _ fun q => congrFun hcomp q)
  have hsum : (Fintype.card (ι n) : ℝ) * ∫ q, ‖P.rows q (Sum.inl i)‖ ^ 2 ∂(PR' (K := K) R n) ≤
      ∫ q, ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)‖ ^ 2 ∂(PR' (K := K) R n) := by
    have e : (Fintype.card (ι n) : ℝ) * ∫ q, ‖P.rows q (Sum.inl i)‖ ^ 2 ∂(PR' (K := K) R n) =
        ∑ i' : ι n, ∫ q, ‖P.rows q (Sum.inl i')‖ ^ 2 ∂(PR' (K := K) R n) := by
      simp_rw [hsame]; simp
    rw [e, ← integral_finsetSum _ fun i' _ => hint i']
    refine integral_mono (integrable_finsetSum _ fun i' _ => hint i') htot fun q => ?_
    rw [← sum_norm_rowL_sq ((P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)), Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have hn : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.2 Fintype.card_pos
  have hcomb : (Fintype.card (ι n) : ℝ) * ∫ q, ‖P.rows q (Sum.inl i)‖ ^ 2 ∂(PR' (K := K) R n) ≤
      (Fintype.card (ι n) : ℝ) * (κC (P.A0 P.fp) P.α (Fintype.card K) S.YL.m * (HL + HR / P.α)) := by
    linarith [hsum.trans hle]
  exact le_of_mul_le_mul_left hcomb hn

/-- Uniform second moment of each `R`-row under `InvL R ∧ InvR R`. -/
lemma rowR_sq' (Z : P.Sizes ι κ) (hL : InvL R) (hR : InvR R) {HL HR : ℝ}
    (h1 : ∀ n i, Integrable (fun w => g0sq P.FL (w.1 i)) (R n) ∧ ∫ w, g0sq P.FL (w.1 i) ∂(R n) ≤ HL)
    (h2 : ∀ n j, Integrable (fun w => g0sq P.FR (w.2 j)) (R n) ∧ ∫ w, g0sq P.FR (w.2 j) ∂(R n) ≤ HR)
    (n : ℕ) (j : κ n) :
    Integrable (fun q => ‖P.rows q (Sum.inr j)‖ ^ 2) (PR' (K := K) R n) ∧
    ∫ q, ‖P.rows q (Sum.inr j)‖ ^ 2 ∂(PR' (K := K) R n) ≤
      P.α * (κC (P.A0 P.fp) P.α (Fintype.card K) S.YL.m * (HL + HR / P.α)) := by
  obtain ⟨htot, hle⟩ := row_sq_total' Z h1 h2 n
  have hint : ∀ j' : κ n, Integrable (fun q => ‖P.rows q (Sum.inr j')‖ ^ 2) (PR' (K := K) R n) := fun j' =>
    htot.mono' ((P.continuous_rows (Sum.inr j')).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun q => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_rowL_le (Sum.inr j') _) 2)
  refine ⟨hint j, ?_⟩
  have hsame : ∀ j' : κ n, ∫ q, ‖P.rows q (Sum.inr j')‖ ^ 2 ∂(PR' (K := K) R n) =
      ∫ q, ‖P.rows q (Sum.inr j)‖ ^ 2 ∂(PR' (K := K) R n) := fun j' => by
    let ρ : Equiv.Perm (κ n) := Equiv.swap j' j
    have hmp := mp_permΩ' (K := K) hL hR n (1 : Equiv.Perm (ι n)) ρ
    have hcomp : (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
        ‖P.rows q (Sum.inr j')‖ ^ 2) ∘ permΩ (K := K) (1 : Equiv.Perm (ι n)) ρ =
        fun q => ‖P.rows q (Sum.inr j)‖ ^ 2 := funext fun q => by
      simp only [Function.comp, P.rows_perm (1 : Equiv.Perm (ι n)) ρ q (Sum.inr j'), ρ, Sum.map_inr, Equiv.swap_apply_left]
    have h := integral_map (μ := PR' (K := K) R n) hmp.measurable.aemeasurable
      (f := fun q => ‖P.rows q (Sum.inr j')‖ ^ 2)
      ((P.continuous_rows (Sum.inr j')).norm.pow 2).aestronglyMeasurable
    rw [hmp.map_eq] at h
    rw [h]
    exact integral_congr_ae (ae_of_all _ fun q => congrFun hcomp q)
  have hsum : (Fintype.card (κ n) : ℝ) * ∫ q, ‖P.rows q (Sum.inr j)‖ ^ 2 ∂(PR' (K := K) R n) ≤
      ∫ q, ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)‖ ^ 2 ∂(PR' (K := K) R n) := by
    have e : (Fintype.card (κ n) : ℝ) * ∫ q, ‖P.rows q (Sum.inr j)‖ ^ 2 ∂(PR' (K := K) R n) =
        ∑ j' : κ n, ∫ q, ‖P.rows q (Sum.inr j')‖ ^ 2 ∂(PR' (K := K) R n) := by
      simp_rw [hsame]; simp
    rw [e, ← integral_finsetSum _ fun j' _ => hint j']
    refine integral_mono (integrable_finsetSum _ fun j' _ => hint j') htot fun q => ?_
    rw [← sum_norm_rowL_sq ((P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)), Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
  have hp : (0 : ℝ) < Fintype.card (κ n) := Nat.cast_pos.2 Fintype.card_pos
  have hcomb : (Fintype.card (κ n) : ℝ) * ∫ q, ‖P.rows q (Sum.inr j)‖ ^ 2 ∂(PR' (K := K) R n) ≤
      (Fintype.card (κ n) : ℝ) * (P.α * (κC (P.A0 P.fp) P.α (Fintype.card K) S.YL.m * (HL + HR / P.α))) := by
    have hnp := Z.hnp n
    rw [hnp] at hle
    linarith [hsum.trans hle]
  exact le_of_mul_le_mul_left hcomb hp

/-! ### Part 4: `cor:chaos` for joint `L`/`R`-tuples under `InvL R ∧ InvR R` -/

/-- **`cor:chaos` for exchangeable non-i.i.d. inputs (`InvL R ∧ InvR R`), jointly for `L`- and
`R`-rows, weak convergence.** -/
theorem chaosLR_weak' (Z : P.Sizes ι κ) (I : P.Inputs R) (hL : InvL R) (hR : InvR R)
    {m m' : ℕ} (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n)) :
    Tendsto (fun n => W2.tup2PM (PR' (K := K) R n) (fun q i => P.rows q (Sum.inl (e n i)))
      (fun q k => P.rows q (Sum.inr (e' n k)))) atTop (𝓝 (W2.pi2PM P.limL P.limR m m')) := by
  have hP : ∀ n, IsProbabilityMeasure (PR' (K := K) R n) := fun n => inferInstance
  have hmL : ∀ n (i : ι n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.rows q (Sum.inl i) := fun n i => (P.continuous_rows _).measurable
  have hmR : ∀ n (j : κ n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.rows q (Sum.inr j) := fun n j => (P.continuous_rows _).measurable
  exact chaos2_aux hP _ _ hmL hmR (exch2_rows' hL hR) Z.hn Z.hp (weakL' Z I).1 (weakR' Z I).1 e he e' he'

/-- **`cor:chaos` for exchangeable non-i.i.d. inputs (`InvL R ∧ InvR R`), jointly for `L`- and
`R`-rows: bounded a.e.-continuous test functions.** -/
theorem chaosLR_aecont' (Z : P.Sizes ι κ) (I : P.Inputs R) (hL : InvL R) (hR : InvR R)
    {m m' : ℕ} (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => EuclideanSpace ℝ K) × (PiLp 2 fun _ : Fin m' => EuclideanSpace ℝ K)) → ℝ)
    (hΦm : Measurable Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M)
    (hc : ∀ᵐ x ∂(pi2Law P.limL P.limR m m'), ContinuousAt Φ x) :
    Tendsto (fun n => ∫ q, Φ (toLp 2 (toLp 2 fun i => P.rows q (Sum.inl (e n i)),
      toLp 2 fun k => P.rows q (Sum.inr (e' n k)))) ∂(PR' (K := K) R n))
      atTop (𝓝 (∫ x, Φ x ∂(pi2Law P.limL P.limR m m'))) := by
  have hP : ∀ n, IsProbabilityMeasure (PR' (K := K) R n) := fun n => inferInstance
  have hmL : ∀ n (i : ι n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.rows q (Sum.inl i) := fun n i => (P.continuous_rows _).measurable
  have hmR : ∀ n (j : κ n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.rows q (Sum.inr j) := fun n j => (P.continuous_rows _).measurable
  exact W2.chaos2_aecont hP _ _ hmL hmR (exch2_rows' hL hR) Z.hn Z.hp (weakL' Z I).1 (weakR' Z I).1
    e he e' he' Φ hΦm hM hc

/-- **`cor:chaos` for exchangeable non-i.i.d. inputs (`InvL R ∧ InvR R`), jointly for `L`- and
`R`-rows: continuous test functions of subquadratic growth.** -/
theorem chaosLR_subquad' (Z : P.Sizes ι κ) (I : P.Inputs R) (hL : InvL R) (hR : InvR R)
    {HL HR : ℝ}
    (h1 : ∀ n i, Integrable (fun w => g0sq P.FL (w.1 i)) (R n) ∧ ∫ w, g0sq P.FL (w.1 i) ∂(R n) ≤ HL)
    (h2 : ∀ n j, Integrable (fun w => g0sq P.FR (w.2 j)) (R n) ∧ ∫ w, g0sq P.FR (w.2 j) ∂(R n) ≤ HR)
    {m m' : ℕ} (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => EuclideanSpace ℝ K) × (PiLp 2 fun _ : Fin m' => EuclideanSpace ℝ K)) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ q, Φ (toLp 2 (toLp 2 fun i => P.rows q (Sum.inl (e n i)),
      toLp 2 fun k => P.rows q (Sum.inr (e' n k)))) ∂(PR' (K := K) R n))
      atTop (𝓝 (∫ x, Φ x ∂(pi2Law P.limL P.limR m m'))) := by
  have := P.pL; have := P.pR
  exact chaos2_subquad (Pr := PR' (K := K) R)
    (y := fun n q i => P.rows q (Sum.inl (e n i))) (z := fun n q k => P.rows q (Sum.inr (e' n k)))
    (fun n => measurable_pi_iff.2 fun i => (P.continuous_rows _).measurable)
    (fun n => measurable_pi_iff.2 fun k => (P.continuous_rows _).measurable)
    (chaosLR_weak' Z I hL hR e he e' he')
    (fun n i => rowL_sq' Z hL hR h1 h2 n (e n i))
    (fun n k => rowR_sq' Z hL hR h1 h2 n (e' n k))
    (sq_of_one (integrable_sq_lawF P.FL P.fp.QR P.PL P.fp.sokL Z.mL))
    (sq_of_one (integrable_sq_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) Z.mR)) Φ hΦ hsq

/-! ### Part 5: `cor:chaos` for joint `L`/`R`-tuples WITH row inputs under `InvL R ∧ InvR R` -/

section WithInputs

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]

private lemma convEL' (Z : P.Sizes ι κ) (I : P.Inputs R) {j : ΞL → E₁} (hj : Continuous j)
    (g : WithLp 2 (E₁ × EuclideanSpace ℝ K) → ℝ) (M : ℝ) (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) :
    ConvP (PR' (K := K) R) (fun n q => empM (P.pairEL j q)) (P.limEL j) g := by
  have hgc : Continuous (g ∘ toLp 2) := hg.comp (WithLp.prod_continuous_toLp 2 _ _)
  refine convP_congr (f := g ∘ toLp 2) (fun n q => ?_) ?_ ((weakJL' Z I hj).1 _ M hgc.measurable
    (fun q => hM _) (ae_of_all _ fun q => hgc.continuousAt))
  · rw [integral_empM, integral_empM]; rfl
  · rw [limEL, integral_map (WithLp.measurable_toLp 2 _).aemeasurable hg.aestronglyMeasurable]; rfl

private lemma convER' (Z : P.Sizes ι κ) (I : P.Inputs R) {j : ΞR → E₂} (hj : Continuous j)
    (g : WithLp 2 (E₂ × EuclideanSpace ℝ K) → ℝ) (M : ℝ) (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) :
    ConvP (PR' (K := K) R) (fun n q => empM (P.pairER j q)) (P.limER j) g := by
  have hgc : Continuous (g ∘ toLp 2) := hg.comp (WithLp.prod_continuous_toLp 2 _ _)
  refine convP_congr (f := g ∘ toLp 2) (fun n q => ?_) ?_ ((weakJR' Z I hj).1 _ M hgc.measurable
    (fun q => hM _) (ae_of_all _ fun q => hgc.continuousAt))
  · rw [integral_empM, integral_empM]; rfl
  · rw [limER, integral_map (WithLp.measurable_toLp 2 _).aemeasurable hg.aestronglyMeasurable]; rfl

private lemma pairEL_sq' (Z : P.Sizes ι κ) (hL : InvL R) (hR : InvR R)
    {j : ΞL → E₁} (hj : Continuous j) {HL HR JL : ℝ}
    (h1 : ∀ n i, Integrable (fun w => g0sq P.FL (w.1 i)) (R n) ∧ ∫ w, g0sq P.FL (w.1 i) ∂(R n) ≤ HL)
    (h2 : ∀ n k, Integrable (fun w => g0sq P.FR (w.2 k)) (R n) ∧ ∫ w, g0sq P.FR (w.2 k) ∂(R n) ≤ HR)
    (hjL : ∀ n i, Integrable (fun w => ‖j (w.1 i)‖ ^ 2) (R n) ∧ ∫ w, ‖j (w.1 i)‖ ^ 2 ∂(R n) ≤ JL)
    (n : ℕ) (i : ι n) :
    Integrable (fun q => ‖P.pairEL j q i‖ ^ 2) (PR' (K := K) R n) ∧
    ∫ q, ‖P.pairEL j q i‖ ^ 2 ∂(PR' (K := K) R n) ≤
      JL + κC (P.A0 P.fp) P.α (Fintype.card K) S.YL.m * (HL + HR / P.α) := by
  have e : (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) => ‖P.pairEL j q i‖ ^ 2) =
      fun q => ‖j (q.1.1 i)‖ ^ 2 + ‖P.rows q (Sum.inl i)‖ ^ 2 :=
    funext fun q => by rw [pairEL, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hmp : MeasurePreserving (Prod.fst : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) → _)
      (PR' (K := K) R n) (R n) := measurePreserving_fst
  have hi1 : Integrable (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
      ‖j (q.1.1 i)‖ ^ 2) (PR' (K := K) R n) := hmp.integrable_comp_of_integrable (hjL n i).1
  have he1 : ∫ q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ),
      ‖j (q.1.1 i)‖ ^ 2 ∂(PR' (K := K) R n) = ∫ w, ‖j (w.1 i)‖ ^ 2 ∂(R n) :=
    (integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact (hjL n i).1.aestronglyMeasurable)).symm.trans
      (congrArg (fun ν => ∫ w, ‖j (w.1 i)‖ ^ 2 ∂ν) hmp.map_eq)
  obtain ⟨hi2, hle2⟩ := rowL_sq' Z hL hR h1 h2 n i
  rw [e]
  refine ⟨hi1.add hi2, ?_⟩
  rw [integral_add hi1 hi2, he1]
  linarith [(hjL n i).2]

private lemma pairER_sq' (Z : P.Sizes ι κ) (hL : InvL R) (hR : InvR R)
    {j' : ΞR → E₂} (hj' : Continuous j') {HL HR JR : ℝ}
    (h1 : ∀ n i, Integrable (fun w => g0sq P.FL (w.1 i)) (R n) ∧ ∫ w, g0sq P.FL (w.1 i) ∂(R n) ≤ HL)
    (h2 : ∀ n k, Integrable (fun w => g0sq P.FR (w.2 k)) (R n) ∧ ∫ w, g0sq P.FR (w.2 k) ∂(R n) ≤ HR)
    (hjR : ∀ n k, Integrable (fun w => ‖j' (w.2 k)‖ ^ 2) (R n) ∧ ∫ w, ‖j' (w.2 k)‖ ^ 2 ∂(R n) ≤ JR)
    (n : ℕ) (k : κ n) :
    Integrable (fun q => ‖P.pairER j' q k‖ ^ 2) (PR' (K := K) R n) ∧
    ∫ q, ‖P.pairER j' q k‖ ^ 2 ∂(PR' (K := K) R n) ≤
      JR + P.α * (κC (P.A0 P.fp) P.α (Fintype.card K) S.YL.m * (HL + HR / P.α)) := by
  have e : (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) => ‖P.pairER j' q k‖ ^ 2) =
      fun q => ‖j' (q.1.2 k)‖ ^ 2 + ‖P.rows q (Sum.inr k)‖ ^ 2 :=
    funext fun q => by rw [pairER, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hmp : MeasurePreserving (Prod.fst : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) → _)
      (PR' (K := K) R n) (R n) := measurePreserving_fst
  have hi1 : Integrable (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
      ‖j' (q.1.2 k)‖ ^ 2) (PR' (K := K) R n) := hmp.integrable_comp_of_integrable (hjR n k).1
  have he1 : ∫ q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ),
      ‖j' (q.1.2 k)‖ ^ 2 ∂(PR' (K := K) R n) = ∫ w, ‖j' (w.2 k)‖ ^ 2 ∂(R n) :=
    (integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact (hjR n k).1.aestronglyMeasurable)).symm.trans
      (congrArg (fun ν => ∫ w, ‖j' (w.2 k)‖ ^ 2 ∂ν) hmp.map_eq)
  obtain ⟨hi2, hle2⟩ := rowR_sq' Z hL hR h1 h2 n k
  rw [e]
  refine ⟨hi1.add hi2, ?_⟩
  rw [integral_add hi1 hi2, he1]
  linarith [(hjR n k).2]

/-- **`cor:chaos` for exchangeable non-i.i.d. inputs (`InvL R ∧ InvR R`) WITH row inputs, jointly
for `L`- and `R`-rows, weak convergence.** -/
theorem chaosJ_weak' (Z : P.Sizes ι κ) (I : P.Inputs R) (hL : InvL R) (hR : InvR R)
    {j : ΞL → E₁} (hj : Continuous j) {j' : ΞR → E₂} (hj' : Continuous j')
    {m m' : ℕ} (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n)) :
    haveI := limEL_prob (P := P) hj
    haveI := limER_prob (P := P) hj'
    Tendsto (fun n => W2.tup2PM (PR' (K := K) R n) (fun q i => P.pairEL j q (e n i))
      (fun q k => P.pairER j' q (e' n k))) atTop (𝓝 (W2.pi2PM (P.limEL j) (P.limER j') m m')) := by
  have hP : ∀ n, IsProbabilityMeasure (PR' (K := K) R n) := fun n => inferInstance
  have := limEL_prob (P := P) hj
  have := limER_prob (P := P) hj'
  have hmL : ∀ n (i : ι n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.pairEL j q i := fun n i => measurable_pairEL hj i
  have hmR : ∀ n (k : κ n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.pairER j' q k := fun n k => measurable_pairER hj' k
  exact chaos2_aux hP _ _ hmL hmR (exch2_pairE' hL hR hj hj') Z.hn Z.hp
    (convEL' Z I hj) (convER' Z I hj') e he e' he'

/-- **`cor:chaos` for exchangeable non-i.i.d. inputs (`InvL R ∧ InvR R`) WITH row inputs, jointly
for `L`- and `R`-rows: bounded a.e.-continuous test functions.** -/
theorem chaosJ_aecont' (Z : P.Sizes ι κ) (I : P.Inputs R) (hL : InvL R) (hR : InvR R)
    {j : ΞL → E₁} (hj : Continuous j) {j' : ΞR → E₂} (hj' : Continuous j')
    {m m' : ℕ} (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (E₁ × EuclideanSpace ℝ K)) ×
      (PiLp 2 fun _ : Fin m' => WithLp 2 (E₂ × EuclideanSpace ℝ K))) → ℝ)
    (hΦm : Measurable Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M)
    (hc : ∀ᵐ x ∂(pi2Law (P.limEL j) (P.limER j') m m'), ContinuousAt Φ x) :
    Tendsto (fun n => ∫ q, Φ (toLp 2 (toLp 2 fun i => P.pairEL j q (e n i),
      toLp 2 fun k => P.pairER j' q (e' n k))) ∂(PR' (K := K) R n))
      atTop (𝓝 (∫ x, Φ x ∂(pi2Law (P.limEL j) (P.limER j') m m'))) := by
  have hP : ∀ n, IsProbabilityMeasure (PR' (K := K) R n) := fun n => inferInstance
  have := limEL_prob (P := P) hj
  have := limER_prob (P := P) hj'
  have hmL : ∀ n (i : ι n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.pairEL j q i := fun n i => measurable_pairEL hj i
  have hmR : ∀ n (k : κ n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.pairER j' q k := fun n k => measurable_pairER hj' k
  exact W2.chaos2_aecont hP _ _ hmL hmR (exch2_pairE' hL hR hj hj') Z.hn Z.hp
    (convEL' Z I hj) (convER' Z I hj') e he e' he' Φ hΦm hM hc

/-- **`cor:chaos` for exchangeable non-i.i.d. inputs (`InvL R ∧ InvR R`) WITH row inputs, jointly
for `L`- and `R`-rows: continuous test functions of subquadratic growth.** -/
theorem chaosJ_subquad' (Z : P.Sizes ι κ) (I : P.Inputs R) (hL : InvL R) (hR : InvR R)
    {j : ΞL → E₁} (hj : Continuous j) {j' : ΞR → E₂} (hj' : Continuous j')
    (h2L : Integrable (fun x => ‖j x‖ ^ 2) P.PL) (h2R : Integrable (fun x => ‖j' x‖ ^ 2) P.PR)
    {HL HR JL JR : ℝ}
    (h1 : ∀ n i, Integrable (fun w => g0sq P.FL (w.1 i)) (R n) ∧ ∫ w, g0sq P.FL (w.1 i) ∂(R n) ≤ HL)
    (h2 : ∀ n k, Integrable (fun w => g0sq P.FR (w.2 k)) (R n) ∧ ∫ w, g0sq P.FR (w.2 k) ∂(R n) ≤ HR)
    (hjL : ∀ n i, Integrable (fun w => ‖j (w.1 i)‖ ^ 2) (R n) ∧ ∫ w, ‖j (w.1 i)‖ ^ 2 ∂(R n) ≤ JL)
    (hjR : ∀ n k, Integrable (fun w => ‖j' (w.2 k)‖ ^ 2) (R n) ∧ ∫ w, ‖j' (w.2 k)‖ ^ 2 ∂(R n) ≤ JR)
    {m m' : ℕ} (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (E₁ × EuclideanSpace ℝ K)) ×
      (PiLp 2 fun _ : Fin m' => WithLp 2 (E₂ × EuclideanSpace ℝ K))) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ q, Φ (toLp 2 (toLp 2 fun i => P.pairEL j q (e n i),
      toLp 2 fun k => P.pairER j' q (e' n k))) ∂(PR' (K := K) R n))
      atTop (𝓝 (∫ x, Φ x ∂(pi2Law (P.limEL j) (P.limER j') m m'))) := by
  have := P.pL; have := P.pR
  have := limEL_prob (P := P) hj
  have := limER_prob (P := P) hj'
  exact chaos2_subquad (Pr := PR' (K := K) R)
    (y := fun n q i => P.pairEL j q (e n i)) (z := fun n q k => P.pairER j' q (e' n k))
    (fun n => measurable_pi_iff.2 fun i => measurable_pairEL hj _)
    (fun n => measurable_pi_iff.2 fun k => measurable_pairER hj' _)
    (chaosJ_weak' Z I hL hR hj hj' e he e' he')
    (fun n i => pairEL_sq' Z hL hR hj h1 h2 hjL n (e n i))
    (fun n k => pairER_sq' Z hL hR hj' h1 h2 hjR n (e' n k))
    (integrable_sq_limEL Z hj h2L) (integrable_sq_limER Z hj' h2R) Φ hΦ hsq

end WithInputs

end PopProb

end FrozenCGMT.MSR
