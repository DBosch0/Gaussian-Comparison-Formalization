/-
**`prop:mp`: the Marchenko–Pastur identities for `0 < α < 1` (and unified for all `α > 0`)**.

For every `s ∈ [0, 1]` and `0 < α < 1`, with `μ = mpMeasure α` (the unique law with `IsMP α μ`):
  `α⁻¹ ∫ [H_s(√λ)⁻¹]_LL dμ + (1 − α⁻¹) A_{L,s}⁻¹ = χ⁰_L`,
  `∫ [H_s(√λ)⁻¹]_RR dμ = χ⁰_R`,
and the same averages of `H_s(√λ)⁻¹ B_s H_s(√λ)⁻¹` (with `(1 − α⁻¹) A_{L,s}⁻¹ B_{s,L} A_{L,s}⁻¹`
on the `L` side) are `Q_L`, `Q_R`.

Combined with `MPIdent.lean` (`α ≥ 1`), this yields `mp_responses_all`, `mp_grams_all`, and
`ridge_mp_all` for **all** `α > 0`.
-/
import FrozenCGMT.Ridge.MPIdent
import FrozenCGMT.Ridge.SVDLow

open MeasureTheory RealInnerProductSpace Matrix Finset FrozenCGMT.Bridge FrozenCGMT.Gauss FrozenCGMT.Stieltjes
  WithLp Filter Topology ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Ridge

open FrozenCGMT.Est (bd χL χR)

/-! ### `BD.AR_inv` and `blk` at `σ = 0` -/

section BlkZero

variable {K : Type*} [Fintype K] [DecidableEq K]
  {μ : ℝ} {J : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K} {AL AR : Matrix K K ℝ}

lemma BD.AR_inv (B : BD μ J AL AR) : AR * AR⁻¹ = 1 := by
  have hinj : Function.Injective AR.mulVec := by
    intro v v' hv
    have h0 : AR *ᵥ (v - v') = 0 := by rw [mulVec_sub]; exact sub_eq_zero.2 hv
    have h1 : Hs AL AR 0 *ᵥ Sum.elim 0 (v - v') = 0 := by
      rw [Hs, fromBlocks_mulVec]
      funext i; rcases i with i | i <;> simp [h0]
    have h2 : Sum.elim (0 : K → ℝ) (v - v') = 0 := B.inj 0 (by simpa [mulVec_zero] using h1)
    exact sub_eq_zero.1 (funext fun i => congrFun h2 (Sum.inr i))
  exact mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj))

lemma BD.blk_zero (B : BD μ J AL AR) : blk AL AR 0 = fromBlocks AL⁻¹ 0 0 AR⁻¹ := by
  have h1 : Hs AL AR 0 * fromBlocks AL⁻¹ 0 0 AR⁻¹ = 1 := by
    rw [Hs, zero_smul, fromBlocks_multiply, ← fromBlocks_one]
    congr 1 <;> simp [B.AL_inv, B.AR_inv]
  have h2 : blk AL AR 0 * Hs AL AR 0 = 1 := nonsing_inv_mul _ (B.isUnit_det 0)
  calc blk AL AR 0 = blk AL AR 0 * 1 := (Matrix.mul_one _).symm
    _ = blk AL AR 0 * (Hs AL AR 0 * fromBlocks AL⁻¹ 0 0 AR⁻¹) := by rw [h1]
    _ = (blk AL AR 0 * Hs AL AR 0) * fromBlocks AL⁻¹ 0 0 AR⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = fromBlocks AL⁻¹ 0 0 AR⁻¹ := by rw [h2, Matrix.one_mul]

end BlkZero

/-! ### Integral identity for `mpMeasure α` (`0 < α < 1`) via Stieltjes transform -/

section MPScale

/-- For `0 < α < 1`, `mpMeasure α = (1 - α) δ₀ + α · (l ↦ α l)_* (mpMeasure α⁻¹)`. -/
lemma mpMeasure_eq_dirac_add_map {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    mpMeasure α =
      ENNReal.ofReal (1 - α) • Measure.dirac (0 : ℝ≥0) +
      ENNReal.ofReal α • (mpMeasure α⁻¹).map (fun l : ℝ≥0 => Real.toNNReal α * l) := by
  have hαi0 : 0 < α⁻¹ := inv_pos.2 hα0
  have : IsProbabilityMeasure (mpMeasure α) := mpMeasure_isProbability hα0
  have : IsProbabilityMeasure (mpMeasure α⁻¹) := mpMeasure_isProbability hαi0
  let sc : ℝ≥0 → ℝ≥0 := fun l => Real.toNNReal α * l
  have hsc_meas : Measurable sc := measurable_const.mul measurable_id
  let ν : Measure ℝ≥0 :=
    ENNReal.ofReal (1 - α) • Measure.dirac (0 : ℝ≥0) +
    ENNReal.ofReal α • (mpMeasure α⁻¹).map sc
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
      Measure.map_apply hsc_meas MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hα0.le]
    norm_num⟩
  have hS_eq : ∀ x : ℝ, 0 < x → S (mpMeasure α) x = S ν x := fun x hx => by
    have hα_ne : α ≠ 0 := hα0.ne'
    have hxα : 0 < x / α := div_pos hx hα0
    -- Stieltjes transform of `ν`
    have hSν : S ν x = (1 - α) * x⁻¹ + S (mpMeasure α⁻¹) (x / α) := by
      have hmap_prob : IsProbabilityMeasure ((mpMeasure α⁻¹).map sc) :=
        ⟨by rw [Measure.map_apply hsc_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hfin1 : IsFiniteMeasure (ENNReal.ofReal (1 - α) • Measure.dirac (0 : ℝ≥0)) :=
        ⟨by simp [ENNReal.ofReal_lt_top]⟩
      have hfin2 : IsFiniteMeasure (ENNReal.ofReal α • (mpMeasure α⁻¹).map sc) :=
        ⟨by simp [ENNReal.ofReal_lt_top]⟩
      have hres_le : ∀ l : ℝ≥0, ‖res x l‖ ≤ x⁻¹ := fun l => by
        rw [Real.norm_eq_abs, res, abs_of_nonneg (by positivity)]
        exact inv_anti₀ hx (by linarith [l.2])
      have hres_cont : Continuous (res x) := (resB x hx).continuous
      have hint_dirac : Integrable (fun l : ℝ≥0 => res x l) (ENNReal.ofReal (1 - α) • Measure.dirac 0) :=
        Integrable.of_bound hres_cont.aestronglyMeasurable x⁻¹ (Eventually.of_forall hres_le)
      have hint_map : Integrable (fun l : ℝ≥0 => res x l) (ENNReal.ofReal α • (mpMeasure α⁻¹).map sc) :=
        Integrable.of_bound hres_cont.aestronglyMeasurable x⁻¹ (Eventually.of_forall hres_le)
      simp only [S, ν]
      rw [MeasureTheory.integral_add_measure hint_dirac hint_map,
        MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hα0.le,
        MeasureTheory.integral_dirac, smul_eq_mul, smul_eq_mul]
      rw [MeasureTheory.integral_map hsc_meas.aemeasurable hres_cont.aestronglyMeasurable]
      rw [← MeasureTheory.integral_const_mul]
      congr 1
      · simp [res]
      · refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun l => ?_)
        simp only [res, sc, NNReal.coe_mul, Real.coe_toNNReal _ hα0.le]
        field_simp [hα_ne]
    -- Stieltjes transform relation `S (mpMeasure α) x = S (mpMeasure α⁻¹) (x / α) + (1 - α) * x⁻¹`
    have hS_rel : S (mpMeasure α) x = (1 - α) * x⁻¹ + S (mpMeasure α⁻¹) (x / α) := by
      set m1 := S (mpMeasure α⁻¹) (x / α)
      set m := (1 - α) * x⁻¹ + m1
      have hm1_nn : 0 ≤ m1 := S_nonneg _ hxα
      have hm1_eq : m1 = (x / α + α⁻¹ / (1 + m1))⁻¹ := isMP_mpMeasure hαi0 (x / α) hxα
      have hm1_pos : 0 < m1 := by
        rw [hm1_eq]
        exact inv_pos.2 (add_pos hxα (div_pos hαi0 (by linarith)))
      have hm_nn : 0 ≤ m := add_nonneg (mul_nonneg (by linarith) (inv_nonneg.2 hx.le)) hm1_nn
      have h1m1 : 0 < 1 + m1 := by linarith
      have h1m : 0 < 1 + m := by linarith
      have hq1 : (x / α) * m1 * (1 + m1) + α⁻¹ * m1 = 1 + m1 := by
        have hden : 0 < x / α + α⁻¹ / (1 + m1) := by positivity
        have hmul : m1 * (x / α + α⁻¹ / (1 + m1)) = 1 := by
          nth_rewrite 1 [hm1_eq]; exact inv_mul_cancel₀ hden.ne'
        field_simp [hα_ne, h1m1.ne'] at hmul ⊢
        linarith
      have hm_eq : m = (x + α / (1 + m))⁻¹ := by
        have hden : 0 < x + α / (1 + m) := by positivity
        rw [eq_comm, inv_eq_iff_eq_inv]
        have hm_pos : 0 < m := lt_of_lt_of_le hm1_pos (le_add_of_nonneg_left (by positivity))
        field_simp [hm_pos.ne', h1m.ne']
        simp only [m]
        field_simp [hx.ne', hα_ne] at hq1 ⊢
        nlinarith
      exact mp_root_unique hα0 hx (S_nonneg _ hx) hm_nn (isMP_mpMeasure hα0 x hx) hm_eq
    rw [hS_rel, hSν]
  exact stieltjes_ext hS_eq

/-- For `0 < α < 1` and any bounded continuous `f : ℝ≥0 →ᵇ ℝ`,
`∫ f d(mpMeasure α) = (1 - α) f(0) + α ∫ f(α l) d(mpMeasure α⁻¹)`. -/
lemma integral_mpMeasure_low {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (f : ℝ≥0 →ᵇ ℝ) :
    ∫ l, f l ∂(mpMeasure α) =
      (1 - α) * f 0 + α * ∫ l, f (Real.toNNReal α * l) ∂(mpMeasure α⁻¹) := by
  have hαi0 : 0 < α⁻¹ := inv_pos.2 hα0
  have : IsProbabilityMeasure (mpMeasure α⁻¹) := mpMeasure_isProbability hαi0
  let sc : ℝ≥0 → ℝ≥0 := fun l => Real.toNNReal α * l
  have hsc_meas : Measurable sc := measurable_const.mul measurable_id
  have : IsProbabilityMeasure ((mpMeasure α⁻¹).map sc) :=
    ⟨by rw [Measure.map_apply hsc_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsFiniteMeasure (ENNReal.ofReal (1 - α) • Measure.dirac (0 : ℝ≥0)) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have : IsFiniteMeasure (ENNReal.ofReal α • (mpMeasure α⁻¹).map sc) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  rw [mpMeasure_eq_dirac_add_map hα0 hα1]
  have hint1 : Integrable (fun l => f l) (ENNReal.ofReal (1 - α) • Measure.dirac 0) :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ (Eventually.of_forall fun l => f.norm_coe_le_norm l)
  have hint2 : Integrable (fun l => f l) (ENNReal.ofReal α • (mpMeasure α⁻¹).map sc) :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ (Eventually.of_forall fun l => f.norm_coe_le_norm l)
  rw [MeasureTheory.integral_add_measure hint1 hint2,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hα0.le,
    MeasureTheory.integral_dirac, smul_eq_mul, smul_eq_mul,
    MeasureTheory.integral_map hsc_meas.aemeasurable f.continuous.aestronglyMeasurable]

end MPScale

/-! ### Expectations of linear statistics of `X Xᵀ` for `0 < α < 1` -/

section StatLow

variable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {N M : ℕ → ℕ}
  (hN : ∀ n, 1 ≤ N n) (hNM : ∀ n, (N n : ℝ) = α * M n) (hlim : Tendsto N atTop atTop)
  {K : Type*} [Fintype K] [DecidableEq K]

include hα0 hα1 hN hNM hlim

omit hα1 hlim in
private lemma M_pos_low' (n : ℕ) : 0 < M n := by
  by_contra h
  have h0 : M n = 0 := Nat.eq_zero_of_not_pos h
  have := hNM n
  rw [h0, Nat.cast_zero, mul_zero] at this
  exact (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hN n))).ne' this

omit hα0 hN in
private lemma tendsto_M_low : Tendsto M atTop atTop := by
  rw [tendsto_atTop_atTop] at hlim ⊢
  intro b
  obtain ⟨n₀, hn₀⟩ := hlim b
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 : (b : ℝ) ≤ N n := Nat.cast_le.2 (hn₀ n hn)
  have h2 : (N n : ℝ) ≤ M n := by rw [hNM n]; nlinarith [Nat.cast_nonneg (α := ℝ) (M n)]
  exact Nat.cast_le.1 (h1.trans h2)

/-- For `0 < α < 1`, `∫ f d(esd (Xc G)ᵀ) → ∫ f(α l) d(mpMeasure α⁻¹)` in probability. -/
private lemma mp_transpose_prob (f : ℝ≥0 →ᵇ ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => haveI : Nonempty (Fin (N n)) := ⟨⟨0, hN n⟩⟩
      Pg (Fin (N n)) (Fin (M n))
        {G | τ ≤ |∫ l, f l ∂(esd (Xc G)ᵀ : Measure ℝ≥0) -
          ∫ l, f (Real.toNNReal α * l) ∂(mpMeasure α⁻¹)|}) atTop (𝓝 0) := by
  have hαi1 : 1 ≤ α⁻¹ := (one_le_inv₀ hα0).2 hα1.le
  have hαi0 : 0 < α⁻¹ := inv_pos.2 hα0
  have hMN : ∀ n, (M n : ℝ) = α⁻¹ * N n := fun n => by rw [hNM n]; field_simp [hα0.ne']
  have hM_pos : ∀ n, 1 ≤ M n := fun n => M_pos_low' hα0 hN hNM n
  have hM_lim : Tendsto M atTop atTop := tendsto_M_low hα1 hNM hlim
  let μi : ProbabilityMeasure ℝ≥0 := ⟨mpMeasure α⁻¹, mpMeasure_isProbability hαi0⟩
  have hμi : IsMP α⁻¹ (μi : Measure ℝ≥0) := isMP_mpMeasure hαi0
  let fsc : ℝ≥0 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun l => f (Real.toNNReal α * l))
    (f.continuous.comp (continuous_const.mul continuous_id)) ‖f‖
    fun l => f.norm_coe_le_norm _
  have hmp_t := marchenko_pastur hαi1 hM_pos hMN hM_lim hμi fsc hτ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmp_t (fun _ => bot_le) (fun n => ?_)
  haveI : Nonempty (Fin (M n)) := ⟨⟨0, hM_pos n⟩⟩
  haveI : Nonempty (Fin (N n)) := ⟨⟨0, hN n⟩⟩
  let eG : (Fin (N n) × Fin (M n)) ≃ (Fin (M n) × Fin (N n)) := Equiv.prodComm _ _
  have hmp_eG : MeasurePreserving (fun (G : Fin (N n) × Fin (M n) → ℝ) => G ∘ eG.symm)
      (Pg (Fin (N n)) (Fin (M n))) (Pg (Fin (M n)) (Fin (N n))) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) eG
  have hint_eq : ∀ G : Fin (N n) × Fin (M n) → ℝ,
      ∫ l, f l ∂(esd (Xc G)ᵀ : Measure ℝ≥0) =
      ∫ l, fsc l ∂(esd (Xc (G ∘ eG.symm)) : Measure ℝ≥0) := fun G => by
    have hXc_rel : (Xc G)ᵀ = Real.sqrt α • Xc (G ∘ eG.symm) := by
      ext j i
      simp only [transpose_apply, Xc, Matrix.smul_apply, smul_eq_mul, Function.comp_apply, eG,
        Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Fintype.card_fin]
      rw [hNM n, Real.sqrt_mul hα0.le]
      field_simp [(Real.sqrt_pos.2 hα0).ne', (Real.sqrt_pos.2 (Nat.cast_pos.2 (hM_pos n))).ne']
    have hmap_eq : (esd (Xc G)ᵀ : Measure ℝ≥0) =
        (esd (Xc (G ∘ eG.symm)) : Measure ℝ≥0).map (fun l : ℝ≥0 => Real.toNNReal α * l) := by
      have hsc_meas : Measurable (fun l : ℝ≥0 => Real.toNNReal α * l) :=
        measurable_const.mul measurable_id
      have : IsProbabilityMeasure ((esd (Xc (G ∘ eG.symm)) : Measure ℝ≥0).map
          (fun l : ℝ≥0 => Real.toNNReal α * l)) :=
        ⟨by rw [Measure.map_apply hsc_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      refine stieltjes_ext fun x hx => ?_
      rw [hXc_rel]
      have hsc := stieltjes_esd_smul (Xc (G ∘ eG.symm)) hα0 hx
      have hS_lhs : S (esd (Real.sqrt α • Xc (G ∘ eG.symm)) : Measure ℝ≥0) x =
          α⁻¹ * S (esd (Xc (G ∘ eG.symm)) : Measure ℝ≥0) (x / α) := by
        have := congrArg (α⁻¹ * ·) hsc
        simpa [← mul_assoc, inv_mul_cancel₀ hα0.ne'] using this
      have hres_cont : Continuous (res x) := (resB x hx).continuous
      rw [hS_lhs, S, S, MeasureTheory.integral_map hsc_meas.aemeasurable hres_cont.aestronglyMeasurable,
        ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun l => ?_)
      simp only [res, NNReal.coe_mul, Real.coe_toNNReal _ hα0.le]
      field_simp [hα0.ne']
    have hsc_meas : Measurable (fun l : ℝ≥0 => Real.toNNReal α * l) :=
      measurable_const.mul measurable_id
    rw [hmap_eq, MeasureTheory.integral_map hsc_meas.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  have hpre : {G : Fin (N n) × Fin (M n) → ℝ |
        τ ≤ |∫ l, f l ∂(esd (Xc G)ᵀ : Measure ℝ≥0) -
          ∫ l, f (Real.toNNReal α * l) ∂(mpMeasure α⁻¹)|} =
      (fun G : Fin (N n) × Fin (M n) → ℝ => G ∘ eG.symm) ⁻¹'
        {H : Fin (M n) × Fin (N n) → ℝ |
          τ ≤ |∫ l, fsc l ∂(esd (Xc H) : Measure ℝ≥0) - ∫ l, fsc l ∂(μi : Measure ℝ≥0)|} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hint_eq G]
    rfl
  rw [hpre]
  exact mp_preimage_le hmp_eG _

/-- **The mean of a linear statistic of `X Xᵀ` converges** for `0 < α < 1`. -/
theorem stat_tendsto_low (f : ℝ≥0 →ᵇ ℝ) (r c : ℝ)
    (Y : ∀ n, (Fin (NC (Fin (N n)) (Fin (M n)) K + 1) → ℝ) → ℝ) (hYc : ∀ n, Continuous (Y n))
    (hY : ∀ n g, haveI : Nonempty (Fin (N n)) := ⟨⟨0, hN n⟩⟩
      Y n g = r * ∫ l, f l ∂(esd (Xg g)ᵀ : Measure ℝ≥0) + c) :
    Tendsto (fun n => ∫ g, Y n g ∂(gaussPi (NC (Fin (N n)) (Fin (M n)) K + 1))) atTop
      (𝓝 (r * ∫ l, f (Real.toNNReal α * l) ∂(mpMeasure α⁻¹) + c)) := by
  have : IsProbabilityMeasure (mpMeasure α⁻¹) := mpMeasure_isProbability (inv_pos.2 hα0)
  have hb : ∀ ν : Measure ℝ≥0, IsProbabilityMeasure ν → |∫ l, f l ∂ν| ≤ ‖f‖ := fun ν _ => by
    have h := norm_integral_le_of_norm_le_const (μ := ν)
      (Eventually.of_forall fun l => f.norm_coe_le_norm l)
    simpa using h
  have hb2 : |∫ l, f (Real.toNNReal α * l) ∂(mpMeasure α⁻¹)| ≤ ‖f‖ := by
    have h := norm_integral_le_of_norm_le_const (μ := mpMeasure α⁻¹)
      (Eventually.of_forall fun l => f.norm_coe_le_norm (Real.toNNReal α * l))
    simpa using h
  have hneN : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, hN n⟩⟩
  have hd : ∀ n g, |Y n g - (r * ∫ l, f (Real.toNNReal α * l) ∂(mpMeasure α⁻¹) + c)| =
      |r| * |∫ l, f l ∂(esd (Xg g)ᵀ : Measure ℝ≥0) -
        ∫ l, f (Real.toNNReal α * l) ∂(mpMeasure α⁻¹)| := fun n g => by
    rw [hY, ← abs_mul]; congr 1; ring
  have hC : 0 ≤ |r| * (2 * ‖f‖) := by positivity
  have hbad : ∀ n g, |Y n g - (r * ∫ l, f (Real.toNNReal α * l) ∂(mpMeasure α⁻¹) + c)| ≤
      |r| * (2 * ‖f‖) * (1 + (1 * 0 + 0 / 1)) := fun n g => by
    rw [hd]
    have h1 := hb (esd (Xg g)ᵀ : Measure ℝ≥0) inferInstance
    have h3 := abs_sub (∫ l, f l ∂(esd (Xg g)ᵀ : Measure ℝ≥0))
      (∫ l, f (Real.toNNReal α * l) ∂(mpMeasure α⁻¹))
    have := mul_le_mul_of_nonneg_left (h3.trans (add_le_add h1 hb2)) (abs_nonneg r)
    linarith
  have hYi : ∀ n, Integrable (Y n) (gaussPi (NC (Fin (N n)) (Fin (M n)) K + 1)) := fun n =>
    Integrable.of_bound (hYc n).aestronglyMeasurable (|r| * ‖f‖ + |c|) (Eventually.of_forall fun g => by
      rw [hY, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb _ inferInstance) (abs_nonneg _))
  rw [Metric.tendsto_nhds]
  intro ε hε
  set τ := ε / (2 * (|r| + 1))
  have hτ : 0 < τ := by positivity
  set ε' := ε / (4 * (|r| * (2 * ‖f‖) + 1))
  have hε' : 0 < ε' := by positivity
  have hmp := mp_transpose_prob hα0 hα1 hN hNM hlim f hτ
  filter_upwards [hmp.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε'))] with n hn
  set E : Set (Fin (N n) × Fin (M n) → ℝ) :=
    {G | τ ≤ |∫ l, f l ∂(esd (Xc G)ᵀ : Measure ℝ≥0) -
      ∫ l, f (Real.toNNReal α * l) ∂(mpMeasure α⁻¹)|}
  set P := gaussPi (NC (Fin (N n)) (Fin (M n)) K + 1)
  have hPE : P (Gc ⁻¹' E) ≤ ENNReal.ofReal ε' := (mp_preimage_le mp_Gc E).trans hn
  have hPB : P.real (toMeasurable P (Gc ⁻¹' E)) ≤ ε' := by
    refine ENNReal.toReal_le_of_le_ofReal hε'.le ?_
    rw [measure_toMeasurable]; exact hPE
  have hgood : ∀ g ∉ toMeasurable P (Gc ⁻¹' E),
      |Y n g - (r * ∫ l, f (Real.toNNReal α * l) ∂(mpMeasure α⁻¹) + c)| ≤ |r| * τ := fun g hg => by
    rw [hd]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    by_contra h
    exact hg (subset_toMeasurable _ _ (not_le.1 h).le)
  have h := anneal_bound (P := P) (h4 := fun _ => 0) (by positivity) hC one_pos le_rfl (hYi n)
    (integrable_const 0) (fun _ => le_rfl) (measurableSet_toMeasurable _ _) hgood (hbad n)
  rw [Real.dist_eq]
  simp only [integral_zero, mul_zero, add_zero, zero_div, mul_one] at h
  refine lt_of_le_of_lt h ?_
  have t1 : |r| * τ ≤ ε / 2 := by
    calc |r| * τ ≤ (|r| + 1) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.le
      _ = ε / 2 := by simp only [τ]; field_simp
  have t2 : |r| * (2 * ‖f‖) * P.real (toMeasurable P (Gc ⁻¹' E)) ≤ ε / 4 := by
    calc |r| * (2 * ‖f‖) * P.real (toMeasurable P (Gc ⁻¹' E)) ≤ (|r| * (2 * ‖f‖) + 1) * ε' :=
          mul_le_mul (by linarith) hPB measureReal_nonneg (by positivity)
      _ = ε / 4 := by simp only [ε']; field_simp
  linarith

end StatLow

/-! ### `prop:mp` for `0 < α < 1` and for all `α > 0` -/

section IdentLow

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  [Nonempty K] {ΞL ΞR : Type*} [NormedAddCommGroup ΞL] [NormedSpace ℝ ΞL] [NormedAddCommGroup ΞR]
  [NormedSpace ℝ ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL]
  [OpensMeasurableSpace ΞR] [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Est.Consts ι κ} {FL : QuadSide ΞL K} {FR : QuadSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR}
  (S : PopSol Q FL.toSide FR.toSide PL PR) (H : PopHyp Q FL.toSide FR.toSide PL PR)

include H

omit H in
private lemma R_split {ρ : Type*} [Fintype ρ] [DecidableEq ρ] [Nonempty ι] (ε : κ ≃ ι ⊕ ρ) (x y : ℝ) :
    (Fintype.card κ : ℝ)⁻¹ * (x + Fintype.card ρ * y) =
      Q.α * ((Fintype.card ι : ℝ)⁻¹ * x) + (1 - Q.α) * y := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hc : (Fintype.card κ : ℝ) = Fintype.card ι + Fintype.card ρ := by
    rw [Fintype.card_congr ε, Fintype.card_sum, Nat.cast_add]
  have hα := Q.hα
  have hp : (0 : ℝ) < Fintype.card κ := by
    have := Q.hnp; nlinarith
  have hr : (Fintype.card ρ : ℝ) = (1 - Q.α) * Fintype.card κ := by linarith [Q.hnp]
  rw [hr, Q.hnp]
  field_simp [hα.ne', hp.ne']

omit H in
private lemma split_cols {α : ℝ} (hα1 : α < 1) {N M : ℕ → ℕ}
    (hNM : ∀ m, (N m : ℝ) = α * M m) (m : ℕ) :
    Nonempty (Fin (M m) ≃ Fin (N m) ⊕ Fin (M m - N m)) := by
  have hle : N m ≤ M m := by
    have : (N m : ℝ) ≤ M m := by rw [hNM m]; nlinarith [Nat.cast_nonneg (α := ℝ) (M m)]
    exact Nat.cast_le.1 this
  exact ⟨(finCongr (Nat.add_sub_of_le hle).symm).trans finSumFinEquiv.symm⟩

private lemma stat_L_low [Nonempty ι] {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (ε : κ ≃ ι ⊕ ρ)
    (s : ℝ) (a b : K) (g : Fin (NC ι κ K + 1) → ℝ) :
    χL (Gi S s g) a b = 1 * ∫ l, fH S H s (Sum.inl a) (Sum.inl b) l ∂(esd (Xg g)ᵀ : Measure ℝ≥0) + 0 := by
  rw [chiL_inv_low ε (BDs S H s).Hs_blk (BDs S H s).AR_inv (Gi_mul S H s g), integral_esd, one_mul, add_zero]
  simp only [fH_apply, Hinv, Real.coe_toNNReal _ (eig_nonneg _ _)]

private lemma stat_R_low [Nonempty ι] {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (ε : κ ≃ ι ⊕ ρ)
    (s : ℝ) (a b : K) (g : Fin (NC ι κ K + 1) → ℝ) :
    χR (Gi S s g) a b = Q.α * ∫ l, fH S H s (Sum.inr a) (Sum.inr b) l ∂(esd (Xg g)ᵀ : Measure ℝ≥0) +
      (1 - Q.α) * (ARs S s)⁻¹ a b := by
  rw [chiR_inv_low ε (BDs S H s).Hs_blk (BDs S H s).AR_inv (Gi_mul S H s g), integral_esd, R_split (Q := Q) ε]
  simp only [fH_apply, Hinv, Real.coe_toNNReal _ (eig_nonneg _ _)]

private lemma stat_BL_low [Nonempty ι] {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (ε : κ ≃ ι ⊕ ρ)
    (s : ℝ) (a b : K) (g : Fin (NC ι κ K + 1) → ℝ) :
    χL (GBG S s g) a b = 1 * ∫ l, fB S H s (Sum.inl a) (Sum.inl b) l ∂(esd (Xg g)ᵀ : Measure ℝ≥0) + 0 := by
  rw [GBG, chiL_gram_low ε (BDs S H s).Hs_blk (BDs S H s).AR_inv (Gi_mul S H s g), integral_esd, one_mul, add_zero]
  simp only [fB_apply, HBH, Hinv, Real.coe_toNNReal _ (eig_nonneg _ _)]

private lemma stat_BR_low [Nonempty ι] {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (ε : κ ≃ ι ⊕ ρ)
    (s : ℝ) (a b : K) (g : Fin (NC ι κ K + 1) → ℝ) :
    χR (GBG S s g) a b = Q.α * ∫ l, fB S H s (Sum.inr a) (Sum.inr b) l ∂(esd (Xg g)ᵀ : Measure ℝ≥0) +
      (1 - Q.α) * ((ARs S s)⁻¹ * BRs S s * (ARs S s)⁻¹ : Matrix K K ℝ) a b := by
  rw [GBG, chiR_gram_low ε (BDs S H s).Hs_blk (BDs S H s).AR_inv (Gi_mul S H s g), integral_esd, R_split (Q := Q) ε]
  simp only [fB_apply, HBH, Hinv, Real.coe_toNNReal _ (eig_nonneg _ _)]

private lemma Hinv_zero_L (s : ℝ) (a b : K) :
    Hinv S s 0 (Sum.inl a) (Sum.inl b) = (ALs S s)⁻¹ a b := by
  simp [Hinv, (BDs S H s).blk_zero]

private lemma Hinv_zero_R (s : ℝ) (a b : K) :
    Hinv S s 0 (Sum.inr a) (Sum.inr b) = (ARs S s)⁻¹ a b := by
  simp [Hinv, (BDs S H s).blk_zero]

private lemma HBH_zero_L (s : ℝ) (a b : K) :
    HBH S s 0 (Sum.inl a) (Sum.inl b) = ((ALs S s)⁻¹ * BLs S s * (ALs S s)⁻¹ : Matrix K K ℝ) a b := by
  have h1 : HBH S s 0 = fromBlocks ((ALs S s)⁻¹ * BLs S s * (ALs S s)⁻¹) 0 0
      ((ARs S s)⁻¹ * BRs S s * (ARs S s)⁻¹) := by
    simp only [HBH, Hinv, NNReal.coe_zero, Real.sqrt_zero, mul_zero, (BDs S H s).blk_zero,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [h1, fromBlocks_apply₁₁]

private lemma HBH_zero_R (s : ℝ) (a b : K) :
    HBH S s 0 (Sum.inr a) (Sum.inr b) = ((ARs S s)⁻¹ * BRs S s * (ARs S s)⁻¹ : Matrix K K ℝ) a b := by
  have h1 : HBH S s 0 = fromBlocks ((ALs S s)⁻¹ * BLs S s * (ALs S s)⁻¹) 0 0
      ((ARs S s)⁻¹ * BRs S s * (ARs S s)⁻¹) := by
    simp only [HBH, Hinv, NNReal.coe_zero, Real.sqrt_zero, mul_zero, (BDs S H s).blk_zero,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [h1, fromBlocks_apply₂₂]

/-- **`prop:mp`, responses for `0 < α < 1`** (every `s ∈ [0, 1]`). -/
theorem mp_responses_low (hα1 : Q.α < 1) (hL4 : Integrable (fun ξ : ΞL => ‖ξ‖ ^ 4) PL)
    (hR4 : Integrable (fun ς : ΞR => ‖ς‖ ^ 4) PR) {μ : ProbabilityMeasure ℝ≥0} (hμ : IsMP Q.α (μ : Measure ℝ≥0))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b : K) :
    Q.α⁻¹ * ∫ l, Hinv S s l (Sum.inl a) (Sum.inl b) ∂(μ : Measure ℝ≥0) + (1 - Q.α⁻¹) * (ALs S s)⁻¹ a b =
        S.χL a b ∧
      ∫ l, Hinv S s l (Sum.inr a) (Sum.inr b) ∂(μ : Measure ℝ≥0) = S.χR a b := by
  have hμ_eq : (μ : Measure ℝ≥0) = mpMeasure Q.α := eq_mpMeasure_of_isMP Q.hα hμ
  rw [hμ_eq]
  have hM := M_pos_low' Q.hα (finN_pos Q) (finN_eq Q)
  have hne1 : ∀ m, Nonempty (Fin (Fintype.card κ * (m + 1))) := fun m => ⟨⟨0, hM m⟩⟩
  have hne2 : ∀ m, Nonempty (Fin (Fintype.card ι * (m + 1))) := fun m => ⟨⟨0, finN_pos Q m⟩⟩
  have hcard : Tendsto (fun m => (Fintype.card (Fin (Fintype.card ι * (m + 1))) : ℝ)) atTop atTop := by
    simp only [Fintype.card_fin]; exact tendsto_natCast_atTop_atTop.comp (finN_tendsto Q)
  have hA := fun i => annealed_tendsto S H (FL.integrable_grad 4 hL4) (FR.integrable_grad 4 hR4) (finQ Q)
    (finQ_same Q) hcard i hs
  let Sm := fun m => S.transfer (finQ Q m) (finQ_same Q m)
  let Hm' := fun m => H.transfer (finQ_same Q m)
  constructor
  · have h1 := hA (2, a, b)
    simp only [(resp_mean _ _ s a b).1] at h1
    have h2 := stat_tendsto_low Q.hα hα1 (finN_pos Q) (finN_eq Q) (finN_tendsto Q) (K := K)
      (fH S H s (Sum.inl a) (Sum.inl b)) 1 0
      (fun m g => χL (Gi (Sm m) s g) a b) (fun m => (continuous_chi (Sm m) (Hm' m) s a b).1)
      (fun m g => by
        haveI : Nonempty (Fin (Fintype.card ι * (m + 1))) := ⟨⟨0, finN_pos Q m⟩⟩
        obtain ⟨ε⟩ := split_cols hα1 (finN_eq Q) m
        exact stat_L_low (Sm m) (Hm' m) ε s a b g)
    rw [one_mul, add_zero] at h2
    have heq : ∫ l, Hinv S s (Q.α.toNNReal * l) (Sum.inl a) (Sum.inl b) ∂(mpMeasure Q.α⁻¹) = S.χL a b :=
      tendsto_nhds_unique h2 h1
    have hint := integral_mpMeasure_low Q.hα hα1 (fH S H s (Sum.inl a) (Sum.inl b))
    simp only [fH_apply, Hinv_zero_L S H s a b] at hint
    rw [hint, heq]
    have hαne := Q.hα.ne'
    field_simp [hαne]
    ring
  · have h1 := hA (3, a, b)
    simp only [(resp_mean _ _ s a b).2] at h1
    have h2 := stat_tendsto_low Q.hα hα1 (finN_pos Q) (finN_eq Q) (finN_tendsto Q) (K := K)
      (fH S H s (Sum.inr a) (Sum.inr b)) Q.α ((1 - Q.α) * (ARs S s)⁻¹ a b)
      (fun m g => χR (Gi (Sm m) s g) a b) (fun m => (continuous_chi (Sm m) (Hm' m) s a b).2.1)
      (fun m g => by
        haveI : Nonempty (Fin (Fintype.card ι * (m + 1))) := ⟨⟨0, finN_pos Q m⟩⟩
        obtain ⟨ε⟩ := split_cols hα1 (finN_eq Q) m
        exact stat_R_low (Sm m) (Hm' m) ε s a b g)
    have heq : Q.α * ∫ l, Hinv S s (Q.α.toNNReal * l) (Sum.inr a) (Sum.inr b) ∂(mpMeasure Q.α⁻¹) +
        (1 - Q.α) * (ARs S s)⁻¹ a b = S.χR a b :=
      tendsto_nhds_unique h2 h1
    have hint := integral_mpMeasure_low Q.hα hα1 (fH S H s (Sum.inr a) (Sum.inr b))
    simp only [fH_apply, Hinv_zero_R S H s a b] at hint
    linarith

/-- **`prop:mp`, Gram matrices for `0 < α < 1`** (every `s ∈ [0, 1]`, centred row inputs). -/
theorem mp_grams_low (hα1 : Q.α < 1) (hL4 : Integrable (fun ξ : ΞL => ‖ξ‖ ^ 4) PL)
    (hR4 : Integrable (fun ς : ΞR => ‖ς‖ ^ 4) PR) (hmL : ∀ a, ∫ ξ, FL.b ξ a ∂PL = 0)
    (hmR : ∀ a, ∫ ς, FR.b ς a ∂PR = 0) {μ : ProbabilityMeasure ℝ≥0} (hμ : IsMP Q.α (μ : Measure ℝ≥0))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b : K) :
    Q.α⁻¹ * ∫ l, HBH S s l (Sum.inl a) (Sum.inl b) ∂(μ : Measure ℝ≥0) +
        (1 - Q.α⁻¹) * ((ALs S s)⁻¹ * BLs S s * (ALs S s)⁻¹ : Matrix K K ℝ) a b = S.QL a b ∧
      ∫ l, HBH S s l (Sum.inr a) (Sum.inr b) ∂(μ : Measure ℝ≥0) = S.QR a b := by
  have hμ_eq : (μ : Measure ℝ≥0) = mpMeasure Q.α := eq_mpMeasure_of_isMP Q.hα hμ
  rw [hμ_eq]
  have hM := M_pos_low' Q.hα (finN_pos Q) (finN_eq Q)
  have hne1 : ∀ m, Nonempty (Fin (Fintype.card κ * (m + 1))) := fun m => ⟨⟨0, hM m⟩⟩
  have hne2 : ∀ m, Nonempty (Fin (Fintype.card ι * (m + 1))) := fun m => ⟨⟨0, finN_pos Q m⟩⟩
  have hcard : Tendsto (fun m => (Fintype.card (Fin (Fintype.card ι * (m + 1))) : ℝ)) atTop atTop := by
    simp only [Fintype.card_fin]; exact tendsto_natCast_atTop_atTop.comp (finN_tendsto Q)
  have hA := fun i => annealed_tendsto S H (FL.integrable_grad 4 hL4) (FR.integrable_grad 4 hR4) (finQ Q)
    (finQ_same Q) hcard i hs
  let Sm := fun m => S.transfer (finQ Q m) (finQ_same Q m)
  let Hm' := fun m => H.transfer (finQ_same Q m)
  constructor
  · have h1 := hA (0, a, b)
    simp only [gram_L _ _ hmL hmR s a b] at h1
    have h2 := stat_tendsto_low Q.hα hα1 (finN_pos Q) (finN_eq Q) (finN_tendsto Q) (K := K)
      (fB S H s (Sum.inl a) (Sum.inl b)) 1 0
      (fun m g => χL (GBG (Sm m) s g) a b) (fun m => (continuous_chi (Sm m) (Hm' m) s a b).2.2.1)
      (fun m g => by
        haveI : Nonempty (Fin (Fintype.card ι * (m + 1))) := ⟨⟨0, finN_pos Q m⟩⟩
        obtain ⟨ε⟩ := split_cols hα1 (finN_eq Q) m
        exact stat_BL_low (Sm m) (Hm' m) ε s a b g)
    rw [one_mul, add_zero] at h2
    have heq : ∫ l, HBH S s (Q.α.toNNReal * l) (Sum.inl a) (Sum.inl b) ∂(mpMeasure Q.α⁻¹) = S.QL a b := by
      simp only [fB_apply] at h2
      exact tendsto_nhds_unique h2 h1
    have hint := integral_mpMeasure_low Q.hα hα1 (fB S H s (Sum.inl a) (Sum.inl b))
    simp only [fB_apply, HBH_zero_L S H s a b] at hint
    rw [hint, heq]
    have hαne := Q.hα.ne'
    field_simp [hαne]
    ring
  · have h1 := hA (1, a, b)
    simp only [gram_R _ _ hmL hmR s a b] at h1
    have h2 := stat_tendsto_low Q.hα hα1 (finN_pos Q) (finN_eq Q) (finN_tendsto Q) (K := K)
      (fB S H s (Sum.inr a) (Sum.inr b)) Q.α
      ((1 - Q.α) * ((ARs S s)⁻¹ * BRs S s * (ARs S s)⁻¹ : Matrix K K ℝ) a b)
      (fun m g => χR (GBG (Sm m) s g) a b) (fun m => (continuous_chi (Sm m) (Hm' m) s a b).2.2.2)
      (fun m g => by
        haveI : Nonempty (Fin (Fintype.card ι * (m + 1))) := ⟨⟨0, finN_pos Q m⟩⟩
        obtain ⟨ε⟩ := split_cols hα1 (finN_eq Q) m
        exact stat_BR_low (Sm m) (Hm' m) ε s a b g)
    have heq : Q.α * ∫ l, HBH S s (Q.α.toNNReal * l) (Sum.inr a) (Sum.inr b) ∂(mpMeasure Q.α⁻¹) +
        (1 - Q.α) * ((ARs S s)⁻¹ * BRs S s * (ARs S s)⁻¹ : Matrix K K ℝ) a b = S.QR a b := by
      simp only [fB_apply] at h2
      exact tendsto_nhds_unique h2 h1
    have hint := integral_mpMeasure_low Q.hα hα1 (fB S H s (Sum.inr a) (Sum.inr b))
    simp only [fB_apply, HBH_zero_R S H s a b] at hint
    linarith

/-- **`prop:mp`, responses for ALL `α > 0`** (every `s ∈ [0, 1]`). -/
theorem mp_responses_all (hL4 : Integrable (fun ξ : ΞL => ‖ξ‖ ^ 4) PL)
    (hR4 : Integrable (fun ς : ΞR => ‖ς‖ ^ 4) PR) {μ : ProbabilityMeasure ℝ≥0} (hμ : IsMP Q.α (μ : Measure ℝ≥0))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b : K) :
    Q.α⁻¹ * ∫ l, Hinv S s l (Sum.inl a) (Sum.inl b) ∂(μ : Measure ℝ≥0) + (1 - Q.α⁻¹) * (ALs S s)⁻¹ a b =
        S.χL a b ∧
      ∫ l, Hinv S s l (Sum.inr a) (Sum.inr b) ∂(μ : Measure ℝ≥0) = S.χR a b := by
  by_cases hα : 1 ≤ Q.α
  · exact mp_responses S H hα hL4 hR4 hμ hs a b
  · exact mp_responses_low S H (lt_of_not_ge hα) hL4 hR4 hμ hs a b

/-- **`prop:mp`, Gram matrices for ALL `α > 0`** (every `s ∈ [0, 1]`, centred row inputs). -/
theorem mp_grams_all (hL4 : Integrable (fun ξ : ΞL => ‖ξ‖ ^ 4) PL)
    (hR4 : Integrable (fun ς : ΞR => ‖ς‖ ^ 4) PR) (hmL : ∀ a, ∫ ξ, FL.b ξ a ∂PL = 0)
    (hmR : ∀ a, ∫ ς, FR.b ς a ∂PR = 0) {μ : ProbabilityMeasure ℝ≥0} (hμ : IsMP Q.α (μ : Measure ℝ≥0))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b : K) :
    Q.α⁻¹ * ∫ l, HBH S s l (Sum.inl a) (Sum.inl b) ∂(μ : Measure ℝ≥0) +
        (1 - Q.α⁻¹) * ((ALs S s)⁻¹ * BLs S s * (ALs S s)⁻¹ : Matrix K K ℝ) a b = S.QL a b ∧
      ∫ l, HBH S s l (Sum.inr a) (Sum.inr b) ∂(μ : Measure ℝ≥0) = S.QR a b := by
  by_cases hα : 1 ≤ Q.α
  · exact mp_grams S H hα hL4 hR4 hmL hmR hμ hs a b
  · exact mp_grams_low S H (lt_of_not_ge hα) hL4 hR4 hmL hmR hμ hs a b

end IdentLow

/-! ### Ridge for ALL `α > 0` -/

section RidgeAll

variable {Kg : ℕ} [Nonempty (Fin Kg ⊕ Fin Kg)] (P : Par) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {Q : Est.Consts ι κ} (hQ1 : Q.μ = P.c) (hQ : RowData.QOk Q)
  {PL PR : Measure (ℝ × EuclideanSpace ℝ (Fin Kg))} [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
  (h4L : Integrable (fun ξ : ℝ × EuclideanSpace ℝ (Fin Kg) => ‖ξ‖ ^ 4) PL)
  (h4R : Integrable (fun ς : ℝ × EuclideanSpace ℝ (Fin Kg) => ‖ς‖ ^ 4) PR)
  (S : PopSol Q (ridgeL (Kg := Kg) P).toSide (ridgeR P).toSide PL PR)

include hQ1 hQ h4L h4R in
/-- **`prop:mp` for the ridge action for ALL `α > 0`** (centred row inputs with fourth moments):
all four identities, for every `s ∈ [0, 1]`. -/
theorem ridge_mp_all (hmL : ∫ ξ, ξ ∂PL = 0) (hmR : ∫ ς, ς ∂PR = 0)
    {μ : ProbabilityMeasure ℝ≥0} (hμ : IsMP Q.α (μ : Measure ℝ≥0)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (a b : Fin Kg ⊕ Fin Kg) :
    (Q.α⁻¹ * ∫ l, Hinv S s l (Sum.inl a) (Sum.inl b) ∂(μ : Measure ℝ≥0) + (1 - Q.α⁻¹) * (ALs S s)⁻¹ a b =
        S.χL a b ∧
      ∫ l, Hinv S s l (Sum.inr a) (Sum.inr b) ∂(μ : Measure ℝ≥0) = S.χR a b) ∧
    (Q.α⁻¹ * ∫ l, HBH S s l (Sum.inl a) (Sum.inl b) ∂(μ : Measure ℝ≥0) + (1 - Q.α⁻¹) *
        ((ALs S s)⁻¹ * BLs S s * (ALs S s)⁻¹ : Matrix (Fin Kg ⊕ Fin Kg) (Fin Kg ⊕ Fin Kg) ℝ) a b = S.QL a b ∧
      ∫ l, HBH S s l (Sum.inr a) (Sum.inr b) ∂(μ : Measure ℝ≥0) = S.QR a b) :=
  ⟨mp_responses_all S (ridge_popHyp P hQ1 hQ h4L h4R) h4L h4R hμ hs a b,
    mp_grams_all S (ridge_popHyp P hQ1 hQ h4L h4R) h4L h4R (centred h4L hmL) (centred h4R hmR) hμ hs a b⟩

end RidgeAll

end FrozenCGMT.Ridge
