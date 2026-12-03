/-
**`thm:obs-w2`(i)–(ii) along a sequence of random-row problems, `R`-rows**: the empirical law
`p⁻¹ Σ_j δ_{ρ_j(x₁)}` of the rows of `R` converges to the law of `ρ*` (`seq_rowlawR_weak'`). The argument is that of
`W2/Asymp` with `joint_rowlaw_R` in place of `joint_rowlaw_L`.
-/
import FrozenCGMT.W2.Asymp

open Matrix Finset FrozenCGMT.Gauss MeasureTheory Filter Topology ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Consts)

section SeqR

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  {ι κ Λ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, Fintype (Λ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  {N : ℕ → ℕ} {Q : ∀ n, Consts (ι n) (κ n)}

/-- The rows `ρ_j(x₁)`. -/
noncomputable def rowvR (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (n : ℕ)
    (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) (j : κ n) : EuclideanSpace ℝ K :=
  rowL (Sum.inr j) (((F n).m ω.1).X (Frozen.Core.thS 1 ω.2))

variable {F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)} {PL : Measure ΞL} {PR : Measure ΞR}
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

/-- The deviation `p⁻¹Σ_j φ(ρ_j(x₁)) − E φ(ρ*)`. -/
noncomputable def devR (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (PR : Measure ΞR) (φ : RowFn K) (n : ℕ)
    (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) : ℝ :=
  (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, φ.φ (rowvR F n ω j) -
    ∫ x, Φbar FR ((Q 0).α • (F 0).C₀.QL) φ x ∂PR

/-- The bounds of `joint_rowlaw_R`, with constants that do not depend on `n`. -/
theorem seqR_bound (S : SeqHyp F PL PR) (φ : RowFn K)
    (hF1 : Real.sqrt 2 * Real.sqrt (Q 0).α * φ.h₁ ≤ (Q 0).φ₁)
    (hF2 : Real.sqrt 2 * (Q 0).α * φ.h₂ ≤ (Q 0).φ₁) (hF3 : (Q 0).α * φ.h₂ ≤ (Q 0).φ₂) {R : ℝ} (hR : 0 < R)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Pn PL PR n {ω | (KOE (F 0).C₀ (Q 0) K (Real.sqrt (R ^ 2 + R ^ 2 / (Q 0).α))
          ((1 + R) * Real.exp (Kbc (F 0).C₀ (Q 0) K (Real.sqrt (R ^ 2 + R ^ 2 / (Q 0).α)))) + R + t) /
          (Q n).s ≤ |devR F PR φ n ω|} ≤
      (err0 (F 0) PL PR R R R +
        ENNReal.ofReal ((Q 0).α * variance (Φbar FR ((Q 0).α • (F 0).C₀.QL) φ) PR / R ^ 2)) +
      ENNReal.ofReal (KΦ (F 0).C₀ (Q 0) * M4c (F 0).C₀ (Real.sqrt (R ^ 2 + R ^ 2 / (Q 0).α)) / t ^ 2) := by
  have hQn := S.hQ n
  have h := joint_rowlaw_R (F n) PL PR (S.fp n) S.hg4L S.hg4R hR hR hR hR φ
    (by rw [hQn.hφ₁, hQn.hα]; exact hF1) (by rw [hQn.hφ₁, hQn.hα]; exact hF2)
    (by rw [hQn.hφ₂, hQn.hα]; exact hF3) ht
  rw [hQn.hα, KOE_congr _ _ hQn (S.hL n) (S.hR n) (S.hm n), Kbc_congr _ _ hQn (S.hL n) (S.hR n) (S.hm n),
    KΦ_congr _ _ hQn (S.hL n) (S.hR n) (S.hm n), M4c_congr _ _ hQn (S.hL n) (S.hR n) (S.hm n),
    err0_congr F PL PR S.hQ S.hL S.hR n, S.hL n] at h
  refine le_trans (measure_mono fun ω hω => ?_) h
  simp only [Set.mem_setOf_eq, devR, rowvR] at hω ⊢
  convert hω using 2
  ring

/-- **`cor:rowlaw` (`R`-rows) along the sequence.** -/
theorem seqR_tendsto (S : SeqHyp F PL PR) (φ : RowFn K) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => Pn PL PR n {ω | τ ≤ |devR F PR φ n ω|}) atTop (𝓝 0) := by
  have h1 := φ.h₁_nonneg
  have h2 := φ.h₂_nonneg
  have hα := (Q 0).hα
  set a := (Q 0).α
  set m := min (Q 0).φ₁ (Q 0).φ₂
  have hm : 0 < m := lt_min S.hφ₁ S.hφ₂
  have hm1 : m ≤ (Q 0).φ₁ := min_le_left _ _
  have hm2 : m ≤ (Q 0).φ₂ := min_le_right _ _
  set X1 := Real.sqrt 2 * Real.sqrt a * φ.h₁
  set X2 := Real.sqrt 2 * a * φ.h₂
  set X3 := a * φ.h₂
  have hX1 : 0 ≤ X1 := by positivity
  have hX2 : 0 ≤ X2 := by positivity
  have hX3 : 0 ≤ X3 := by positivity
  set D := X1 + X2 + X3 + 1
  have hD : 0 < D := by positivity
  set c := m / D
  have hc : 0 < c := div_pos hm hD
  have hcD : c * D = m := div_mul_cancel₀ m hD.ne'
  have hle : ∀ X, X ≤ D → c * X ≤ m := fun X hX => hcD ▸ mul_le_mul_of_nonneg_left hX hc.le
  set ψ := φ.smul c hc.le
  have hF1 : Real.sqrt 2 * Real.sqrt a * ψ.h₁ ≤ (Q 0).φ₁ := by
    show Real.sqrt 2 * Real.sqrt a * (c * φ.h₁) ≤ _
    have := hle X1 (by linarith); rw [show Real.sqrt 2 * Real.sqrt a * (c * φ.h₁) = c * X1 by ring]; linarith
  have hF2 : Real.sqrt 2 * a * ψ.h₂ ≤ (Q 0).φ₁ := by
    show Real.sqrt 2 * a * (c * φ.h₂) ≤ _
    have := hle X2 (by linarith); rw [show Real.sqrt 2 * a * (c * φ.h₂) = c * X2 by ring]; linarith
  have hF3 : a * ψ.h₂ ≤ (Q 0).φ₂ := by
    show a * (c * φ.h₂) ≤ _
    have := hle X3 (by linarith); rw [show a * (c * φ.h₂) = c * X3 by ring]; linarith
  have hdev : ∀ n ω, devR F PR ψ n ω = c * devR F PR φ n ω := fun n ω => by
    have hΦ : ∀ x, Φbar FR ((Q 0).α • (F 0).C₀.QL) ψ x = c * Φbar FR ((Q 0).α • (F 0).C₀.QL) φ x :=
      Φbar_smul FR _ φ hc.le
    simp only [devR, hΦ, integral_const_mul]
    simp only [ψ, RowFn.smul]
    rw [← Finset.mul_sum]; ring
  have hs : Tendsto (fun n => (Q n).s) atTop atTop := by
    simp only [Est.Consts.s]; exact Real.tendsto_sqrt_atTop.comp S.hn
  have hb : ∀ ε : ℝ, 0 < ε → ∃ c' b : ℝ, ∃ a' : ENNReal, a' ≤ ENNReal.ofReal ε ∧
      ∀ n (t : ℝ), 0 < t → Pn PL PR n {ω | (c' + t) / (Q n).s ≤ |devR F PR ψ n ω|} ≤
        a' + ENNReal.ofReal (b / t ^ 2) := by
    intro ε hε
    have hg := (tendsto_err0 F PL PR).add
      (tendsto_ofReal_div_sq (a * variance (Φbar FR (a • (F 0).C₀.QL) ψ) PR))
    rw [add_zero] at hg
    obtain ⟨R, hR1, hR2⟩ := ((hg.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨_, _, _, hR1, fun n t ht => seqR_bound S ψ hF1 hF2 hF3 hR2 n ht⟩
  have key := W2.tendsto_of_scaled_bound (P := Pn PL PR) (fun n => devR F PR ψ n) hs hb (mul_pos hc hτ)
  refine key.congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq, hdev, abs_mul, abs_of_pos hc]
  exact mul_le_mul_iff_of_pos_left hc

/-- **`thm:obs-w2`(i)–(ii) along the sequence, `R`-rows**, with `μ^R = Law(ρ*)`, the image of
`P_R ⊗ N(0, α Q_L)` under the row solution map. -/
theorem seq_rowlawR_weak' (S : SeqHyp F PL PR) :
    let μ := rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR
    (∀ (g : EuclideanSpace ℝ K → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
      W2.ConvP (Pn PL PR) (fun n ω => empM (rowvR F n ω)) μ g) ∧
    W2.ConvP (Pn PL PR) (fun n ω => empM (rowvR F n ω)) μ (fun y => ‖y‖ ^ 2) ∧
    (∀ (f : EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ x, |f x| ≤ M) →
      (∀ᵐ x ∂μ, ContinuousAt f x) → W2.ConvP (Pn PL PR) (fun n ω => empM (rowvR F n ω)) μ f) ∧
    (∀ (f : EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C → (∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) →
      W2.ConvP (Pn PL PR) (fun n ω => empM (rowvR F n ω)) μ f) := by
  intro μ
  refine W2.rowlaw_weak (fun n ω => empM_prob _) (integrable_sq_rowLaw FR _ PR S.hg4R)
    (fun n ω => integrable_empM _ _) fun φ t ht => ?_
  refine (seqR_tendsto S φ ht).congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq, devR, integral_empM, μ, integral_rowLaw FR _ PR S.hg4R]

/-- **`thm:obs-w2`(ii) in `L¹`, `R`-rows.** -/
theorem seq_rowlawR_L1 (S : SeqHyp F PL PR)
    {f : EuclideanSpace ℝ K → ℝ} (hfm : Measurable f) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |f x| ≤ M)
    (hc : ∀ᵐ x ∂(rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR), ContinuousAt f x)
    (hmeas : ∀ n, Measurable fun ω => ∫ x, f x ∂(empM (rowvR F n ω))) :
    Tendsto (fun n => ∫ ω, |∫ x, f x ∂(empM (rowvR F n ω)) -
      ∫ x, f x ∂(rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR)| ∂(Pn PL PR n)) atTop (𝓝 0) :=
  W2.convL1_of_convP (fun n => inferInstance) (fun n ω => empM_prob _) hfm.aestronglyMeasurable hM0 hM
    (fun _ _ => hfm.aestronglyMeasurable) hmeas ((seq_rowlawR_weak' S).2.2.1 f M hfm hM hc)

end SeqR

end FrozenCGMT.Bridge
