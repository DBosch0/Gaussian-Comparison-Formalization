/-
Paper II, `lem:near` (near-equal configurations): under the Ghirlanda–Guerra identities, for every measurable `A`
and `M ≥ 2`, `P(ζ_{ℓℓ'} ∈ A for all ℓ ≠ ℓ' ≤ M) ≥ P(ζ₁₂ ∈ A)^{M−1}`.

Replicas are indexed from `0`, so `ζ₁₂` is `ζ 0 1` and the new replica of the GG identities is `s`. The array
`ζ : ℕ → ℕ → Ω → ℝ` is symmetric, and exchangeable in the form used by the proof: its law (on `ℕ → ℕ → ℝ`) is invariant
under the transpositions of two replicas. The GG identities are assumed for all bounded measurable `ψ` and all bounded
measurable `Φ` of the off-diagonal entries `(ζ_{ℓℓ'})_{ℓ ≠ ℓ' < s}` (`resArr`), as in the paper.
-/
import Mathlib

open MeasureTheory Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace FrozenCGMT.Static

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ζ : ℕ → ℕ → Ω → ℝ)

/-- The off-diagonal entries among the first `s` replicas (the diagonal is set to `0`). -/
def resArr (s : ℕ) (ω : Ω) : Fin s → Fin s → ℝ := fun i j => if i = j then 0 else ζ i j ω

/-- The event `A_M = {ζ_{ℓℓ'} ∈ A for all ℓ ≠ ℓ' < M}`. -/
def evA (A : Set ℝ) (M : ℕ) : Set Ω := {ω | ∀ i j, i < M → j < M → i ≠ j → ζ i j ω ∈ A}

/-- The hypotheses of `lem:near`. -/
structure GGArray : Prop where
  meas : ∀ i j, Measurable (ζ i j)
  symm : ∀ i j ω, ζ i j ω = ζ j i ω
  exch : ∀ a b : ℕ, P.map (fun ω i j => ζ (Equiv.swap a b i) (Equiv.swap a b j) ω) = P.map (fun ω i j => ζ i j ω)
  gg : ∀ s, 2 ≤ s → ∀ φ : (Fin s → Fin s → ℝ) → ℝ, Measurable φ → (∃ C, ∀ w, |φ w| ≤ C) →
    ∀ ψ : ℝ → ℝ, Measurable ψ → (∃ C, ∀ x, |ψ x| ≤ C) →
      ∫ ω, φ (resArr ζ s ω) * ψ (ζ 0 s ω) ∂P =
        1 / s * (∫ ω, φ (resArr ζ s ω) ∂P) * (∫ ω, ψ (ζ 0 1 ω) ∂P) +
          1 / s * ∑ ℓ ∈ Ico 1 s, ∫ ω, φ (resArr ζ s ω) * ψ (ζ 0 ℓ ω) ∂P

variable {P ζ}

lemma measurable_arr (h : GGArray P ζ) : Measurable fun ω (i j : ℕ) => ζ i j ω :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => h.meas i j

lemma measurableSet_evA_gen {A : Set ℝ} (hA : MeasurableSet A) (M : ℕ) :
    MeasurableSet {w : ℕ → ℕ → ℝ | ∀ i j, i < M → j < M → i ≠ j → w i j ∈ A} := by
  have : {w : ℕ → ℕ → ℝ | ∀ i j, i < M → j < M → i ≠ j → w i j ∈ A} =
      ⋂ i ∈ range M, ⋂ j ∈ range M, ⋂ (_ : i ≠ j), (fun w : ℕ → ℕ → ℝ => w i j) ⁻¹' A := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Finset.mem_range]
    exact ⟨fun h i hi j hj hij => h i j hi hj hij, fun h i j hi hj hij => h i hi j hj hij⟩
  rw [this]
  refine Finset.measurableSet_biInter _ fun i _ => Finset.measurableSet_biInter _ fun j _ =>
    MeasurableSet.iInter fun _ => ?_
  exact hA.preimage ((measurable_pi_apply j).comp (measurable_pi_apply i))

lemma measurableSet_evA (h : GGArray P ζ) {A : Set ℝ} (hA : MeasurableSet A) (M : ℕ) :
    MeasurableSet (evA ζ A M) :=
  (measurableSet_evA_gen hA M).preimage (measurable_arr h)

/-- `Φ = 1_{A_s}`, as a function of the off-diagonal entries. -/
def phiA (A : Set ℝ) (s : ℕ) : (Fin s → Fin s → ℝ) → ℝ :=
  Set.indicator {w | ∀ i j, i ≠ j → w i j ∈ A} 1

lemma measurable_phiA {A : Set ℝ} (hA : MeasurableSet A) (s : ℕ) : Measurable (phiA A s) := by
  refine (measurable_one).indicator ?_
  have : {w : Fin s → Fin s → ℝ | ∀ i j, i ≠ j → w i j ∈ A} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), (fun w : Fin s → Fin s → ℝ => w i j) ⁻¹' A := by ext w; simp
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    hA.preimage ((measurable_pi_apply j).comp (measurable_pi_apply i))

lemma phiA_res (A : Set ℝ) (s : ℕ) (ω : Ω) :
    phiA A s (resArr ζ s ω) = (evA ζ A s).indicator 1 ω := by
  have hiff : (∀ i j : Fin s, i ≠ j → resArr ζ s ω i j ∈ A) ↔ ω ∈ evA ζ A s := by
    constructor
    · intro h i j hi hj hij
      have := h ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Fin.val e))
      simpa [resArr, Fin.ext_iff, hij] using this
    · intro h i j hij
      have := h i j i.2 j.2 (fun e => hij (Fin.ext e))
      simpa [resArr, hij] using this
  by_cases hω : ω ∈ evA ζ A s
  · rw [Set.indicator_of_mem hω, phiA, Set.indicator_of_mem (show resArr ζ s ω ∈ _ from hiff.2 hω)]; rfl
  · rw [Set.indicator_of_notMem hω, phiA, Set.indicator_of_notMem (show resArr ζ s ω ∉ _ from fun h => hω
      (hiff.1 h))]

lemma integral_ind_mul [IsProbabilityMeasure P] {S T : Set Ω} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    ∫ ω, S.indicator (1 : Ω → ℝ) ω * T.indicator 1 ω ∂P = P.real (S ∩ T) := by
  rw [← integral_indicator_one (hS.inter hT)]
  congr 1; funext ω
  rw [Set.inter_indicator_one]; rfl

lemma ind_comp (A : Set ℝ) (f : Ω → ℝ) (ω : Ω) :
    Aᶜ.indicator (1 : ℝ → ℝ) (f ω) = (f ⁻¹' Aᶜ).indicator 1 ω := by
  by_cases h : f ω ∈ Aᶜ
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show ω ∈ f ⁻¹' Aᶜ from h)]; rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show ω ∉ f ⁻¹' Aᶜ from h)]

variable [IsProbabilityMeasure P]

/-- The GG identity with `Φ = 1_{A_M}`, `ψ = 1_{Aᶜ}`, at the replica `0`:
`P(A_M ∩ {ζ_{0M} ∉ A}) = (1 − z) P(A_M)/M`. -/
lemma gg_first (h : GGArray P ζ) {A : Set ℝ} (hA : MeasurableSet A) {M : ℕ} (hM : 2 ≤ M) :
    P.real (evA ζ A M ∩ ζ 0 M ⁻¹' Aᶜ) = (1 - P.real (ζ 0 1 ⁻¹' A)) * P.real (evA ζ A M) / M := by
  have hg := h.gg M hM (phiA A M) (measurable_phiA hA M) ⟨1, fun w => by
      unfold phiA Set.indicator; split_ifs <;> simp⟩
    (Aᶜ.indicator 1) (measurable_one.indicator hA.compl) ⟨1, fun x => by
      unfold Set.indicator; split_ifs <;> simp⟩
  have hE := measurableSet_evA h hA M
  simp only [phiA_res, ind_comp] at hg
  rw [integral_ind_mul hE (hA.compl.preimage (h.meas 0 M)), integral_indicator_one hE,
    integral_indicator_one (hA.compl.preimage (h.meas 0 1))] at hg
  have hz : ∑ ℓ ∈ Ico 1 M, ∫ ω, (evA ζ A M).indicator (1 : Ω → ℝ) ω * (ζ 0 ℓ ⁻¹' Aᶜ).indicator 1 ω ∂P = 0 := by
    refine sum_eq_zero fun ℓ hℓ => ?_
    rw [integral_ind_mul hE (hA.compl.preimage (h.meas 0 ℓ))]
    have : evA ζ A M ∩ ζ 0 ℓ ⁻¹' Aᶜ = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
        not_and, not_not]
      intro hω
      have := (mem_Ico.1 hℓ)
      exact hω 0 ℓ (by omega) this.2 (by omega)
    rw [this, measureReal_empty]
  have hc : P.real (ζ 0 1 ⁻¹' Aᶜ) = 1 - P.real (ζ 0 1 ⁻¹' A) := by
    rw [Set.preimage_compl, probReal_compl_eq_one_sub (hA.preimage (h.meas 0 1))]
  rw [hz, mul_zero, add_zero, hc] at hg
  rw [hg]; ring

/-- Exchangeability moves the replica `ℓ < M` to `0`. -/
lemma gg_any (h : GGArray P ζ) {A : Set ℝ} (hA : MeasurableSet A) {M : ℕ} (ℓ : ℕ) (hℓ : ℓ < M) :
    P.real (evA ζ A M ∩ ζ ℓ M ⁻¹' Aᶜ) = P.real (evA ζ A M ∩ ζ 0 M ⁻¹' Aᶜ) := by
  set σ := Equiv.swap 0 ℓ
  set S : Set (ℕ → ℕ → ℝ) := {w | ∀ i j, i < M → j < M → i ≠ j → w i j ∈ A} ∩ {w | w ℓ M ∈ Aᶜ}
  have hS : MeasurableSet S := (measurableSet_evA_gen hA M).inter
    (hA.compl.preimage ((measurable_pi_apply M).comp (measurable_pi_apply ℓ)))
  have hmσ : Measurable fun ω (i j : ℕ) => ζ (σ i) (σ j) ω :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => h.meas _ _
  have hex : P ((fun ω i j => ζ (σ i) (σ j) ω) ⁻¹' S) = P ((fun ω i j => ζ i j ω) ⁻¹' S) := by
    rw [← Measure.map_apply hmσ hS, ← Measure.map_apply (measurable_arr h) hS]
    exact congrArg (fun μ : Measure (ℕ → ℕ → ℝ) => μ S) (h.exch 0 ℓ)
  have e1 : evA ζ A M ∩ ζ ℓ M ⁻¹' Aᶜ = (fun ω i j => ζ i j ω) ⁻¹' S := by
    ext ω; simp [S, evA]
  have hσM : σ M = M := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hσℓ : σ ℓ = 0 := Equiv.swap_apply_right 0 ℓ
  have hlt : ∀ i, i < M ↔ σ i < M := fun i => by
    simp only [σ, Equiv.swap_apply_def]
    split_ifs <;> omega
  have e2 : evA ζ A M ∩ ζ 0 M ⁻¹' Aᶜ = (fun ω i j => ζ (σ i) (σ j) ω) ⁻¹' S := by
    ext ω
    simp only [S, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, evA, hσM, hσℓ]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro H i j hi hj hij
      exact H (σ i) (σ j) ((hlt i).1 hi) ((hlt j).1 hj) (fun e => hij (σ.injective e))
    · intro H i j hi hj hij
      have := H (σ i) (σ j) ((hlt i).1 hi) ((hlt j).1 hj) (fun e => hij (σ.injective e))
      rwa [show σ (σ i) = i from Equiv.swap_apply_self _ _ _,
        show σ (σ j) = j from Equiv.swap_apply_self _ _ _] at this
  rw [measureReal_def, measureReal_def, e1, e2, hex]

/-- One step of the induction: `P(A_{M+1}) ≥ z P(A_M)`. -/
lemma near_step (h : GGArray P ζ) {A : Set ℝ} (hA : MeasurableSet A) {M : ℕ} (hM : 2 ≤ M) :
    P.real (ζ 0 1 ⁻¹' A) * P.real (evA ζ A M) ≤ P.real (evA ζ A (M + 1)) := by
  -- `A_M ⊆ A_{M+1} ∪ ⋃_{ℓ<M} (A_M ∩ {ζ_{ℓM} ∉ A})`
  have hsub : evA ζ A M ⊆ evA ζ A (M + 1) ∪ ⋃ ℓ ∈ range M, (evA ζ A M ∩ ζ ℓ M ⁻¹' Aᶜ) := by
    intro ω hω
    by_cases hall : ∀ ℓ < M, ζ ℓ M ω ∈ A
    · left
      intro i j hi hj hij
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact hω i j hi hj hij
      · subst hj; exact hall i hi
      · subst hi; rw [h.symm]; exact hall j hj
      · exact absurd (hi.trans hj.symm) hij
    · right
      push Not at hall
      obtain ⟨ℓ, hℓ, hn⟩ := hall
      exact Set.mem_biUnion (mem_range.2 hℓ) ⟨hω, hn⟩
  have h1 := (measureReal_mono (μ := P) hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))
  have h2 : ∑ ℓ ∈ range M, P.real (evA ζ A M ∩ ζ ℓ M ⁻¹' Aᶜ) =
      (1 - P.real (ζ 0 1 ⁻¹' A)) * P.real (evA ζ A M) := by
    rw [sum_congr rfl fun ℓ hℓ => (gg_any h hA ℓ (mem_range.1 hℓ)).trans (gg_first h hA hM), sum_const,
      card_range, nsmul_eq_mul]
    have : (M : ℝ) ≠ 0 := by positivity
    field_simp
  rw [h2] at h1
  linarith

/-- **`lem:near`**: `P(ζ_{ℓℓ'} ∈ A for all ℓ ≠ ℓ' < M) ≥ P(ζ₁₂ ∈ A)^{M−1}` for `M ≥ 2`. -/
theorem lem_near (h : GGArray P ζ) {A : Set ℝ} (hA : MeasurableSet A) {M : ℕ} (hM : 2 ≤ M) :
    P.real (ζ 0 1 ⁻¹' A) ^ (M - 1) ≤ P.real (evA ζ A M) := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [show 2 - 1 = 1 from rfl, pow_one]
    refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
    intro i j hi hj hij
    interval_cases i <;> interval_cases j
    · exact absurd rfl hij
    · exact hω
    · rw [h.symm]; exact hω
    · exact absurd rfl hij
  | succ M hM ih =>
    have hz : 0 ≤ P.real (ζ 0 1 ⁻¹' A) := measureReal_nonneg
    calc P.real (ζ 0 1 ⁻¹' A) ^ (M + 1 - 1) = P.real (ζ 0 1 ⁻¹' A) * P.real (ζ 0 1 ⁻¹' A) ^ (M - 1) := by
          rw [show M + 1 - 1 = (M - 1) + 1 by omega, pow_succ, mul_comm]
      _ ≤ P.real (ζ 0 1 ⁻¹' A) * P.real (evA ζ A M) := mul_le_mul_of_nonneg_left ih hz
      _ ≤ _ := near_step h hA hM

/-- **`lem:near`, last statement**: if `P(ζ₁₂ ∈ A) > 0` (for instance `A = (q − η, q + η)` with `q` in the support of
the law of `ζ₁₂`), then with positive probability all pairwise entries of `M` replicas lie in `A`. -/
theorem lem_near_pos (h : GGArray P ζ) {A : Set ℝ} (hA : MeasurableSet A) (hz : 0 < P.real (ζ 0 1 ⁻¹' A))
    {M : ℕ} (hM : 2 ≤ M) : 0 < P.real (evA ζ A M) :=
  lt_of_lt_of_le (pow_pos hz _) (lem_near h hA hM)

end FrozenCGMT.Static

end
