/-
**`thm:obs-w2`(i)–(ii) along a sequence of random-row problems.**

A sequence of i.i.d.-row families `F n` (`IIDFam`, with `n = |ι_n| → ∞`) that share the row problems
`FL, FR`, the input laws `PL, PR`, the scalar constants (`μ, c₃, c₄, π₀, φ₁, φ₂, α`), the order parameters
`Q_L, Q_R` and the model constant `μ`. Then every constant of `cor:rowlaw` is the same for all `n` (`KOE_congr`, …), and
the joint bounds of `joint_rowlaw_L` give, for every row function `φ`, `∫ φ dμ̂_n → E φ(ℓ*)` in probability
(`seq_convP_rowFn`). With `rowlaw_weak` this proves `thm:obs-w2`(i)–(ii) for the empirical law of the rows
`ℓ_i(x₁)` (`seq_rowlaw_weak`).
-/
import FrozenCGMT.W2.RowWeak
import FrozenCGMT.Frozen.RowJoint

open Matrix Finset FrozenCGMT.Gauss MeasureTheory Filter Topology ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Consts)

/-- Two constant records with the same scalars. -/
structure SameScalars {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    (Q : Consts ι κ) (Q' : Consts ι' κ') : Prop where
  hμ : Q.μ = Q'.μ
  hc₃ : Q.c₃ = Q'.c₃
  hc₄ : Q.c₄ = Q'.c₄
  hπ₀ : Q.π₀ = Q'.π₀
  hφ₁ : Q.φ₁ = Q'.φ₁
  hφ₂ : Q.φ₂ = Q'.φ₂
  hα : Q.α = Q'.α

variable {ι κ ι' κ' K : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] [DecidableEq K]
  {N N' : ℕ} {Λ Λ' : Type*} [Fintype Λ] [Fintype Λ']

lemma G0_eq {m : Frozen.Model (EuclideanSpace ℝ ((ι ⊕ κ) × K)) N} (C : Coords m Λ) (Q : Consts ι κ) :
    G0 C = Est.fro C.QR + Q.α * Est.fro C.QL := by
  rw [G0, np_eq Q]

section congr
variable {m : Frozen.Model (EuclideanSpace ℝ ((ι ⊕ κ) × K)) N} (C : Coords m Λ) {Q : Consts ι κ}
  {m' : Frozen.Model (EuclideanSpace ℝ ((ι' ⊕ κ') × K)) N'} (C' : Coords m' Λ') {Q' : Consts ι' κ'}
  (hQ : SameScalars Q Q') (hL : C.QL = C'.QL) (hR : C.QR = C'.QR) (hm : m.μ = m'.μ)
include hQ hL hR hm

lemma M4c_congr (c₀ : ℝ) : M4c C c₀ = M4c C' c₀ := by simp only [M4c, hL, hR, hm]

lemma KΦ_congr : KΦ C Q = KΦ C' Q' := by
  simp only [KΦ, G0_eq C Q, G0_eq C' Q', hL, hR, hQ.hα, hQ.hφ₁, hQ.hμ]

lemma KΨ_congr : KΨ C Q = KΨ C' Q' := by
  simp only [KΨ, G0_eq C Q, G0_eq C' Q', hL, hR, hQ.hα, hQ.hπ₀, hQ.hμ, hQ.hc₃]

lemma Vc_congr (c₀ : ℝ) : Vc C Q c₀ = Vc C' Q' c₀ := by
  rw [Vc, Vc, KΦ_congr C C' hQ hL hR hm, KΨ_congr C C' hQ hL hR hm, M4c_congr C C' hQ hL hR hm]

omit hL hR hm in
lemma Cvar_congr (V : ℝ) : Cvar Q K V = Cvar Q' K V := by simp only [Cvar, hQ.hα]

omit hL hR hm in
lemma consts_congr :
    Est.Frozen.A1 (K := K) (Q := Q) = Est.Frozen.A1 (K := K) (Q := Q') ∧
    Est.Frozen.A2 (K := K) (Q := Q) = Est.Frozen.A2 (K := K) (Q := Q') ∧
    Est.Frozen.B1 (Q := Q) = Est.Frozen.B1 (Q := Q') ∧
    Est.Frozen.B2 (K := K) (Q := Q) = Est.Frozen.B2 (K := K) (Q := Q') ∧
    Est.Frozen.C1' (K := K) (Q := Q) = Est.Frozen.C1' (K := K) (Q := Q') ∧
    Est.Frozen.C2 (K := K) (Q := Q) = Est.Frozen.C2 (K := K) (Q := Q') := by
  simp only [Est.Frozen.A1, Est.Frozen.A2, Est.Frozen.B1, Est.Frozen.B2, Est.Frozen.C1', Est.Frozen.C2,
    Est.Frozen.K1, Est.Frozen.K2, Est.Frozen.K3, Est.Frozen.K4, Est.Frozen.K5, Est.Frozen.K6, Est.Frozen.K7,
    Est.Frozen.K8, Est.Frozen.K9, Est.Frozen.K11, Est.Frozen.K12, Est.Frozen.K13, Est.Frozen.K14,
    Est.Frozen.K15, Est.Frozen.K16, Est.Frozen.K17, Est.Frozen.K18, Est.Consts.V, Est.Consts.β,
    hQ.hμ, hQ.hc₃, hQ.hc₄, hQ.hπ₀, hQ.hφ₁, hQ.hφ₂, hQ.hα]
  simp

lemma Kbc_congr (c₀ : ℝ) : Kbc C Q K c₀ = Kbc C' Q' K c₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := consts_congr (K := K) hQ
  simp only [Kbc, Kc, h1, h2, h3, h4, h5, h6, M4c_congr C C' hQ hL hR hm, Vc_congr C C' hQ hL hR hm,
    Cvar_congr hQ]

lemma KOE_congr (c₀ Eb : ℝ) : KOE C Q K c₀ Eb = KOE C' Q' K c₀ Eb := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := consts_congr (K := K) hQ
  simp only [KOE, h1, h3, h5, M4c_congr C C' hQ hL hR hm, Vc_congr C C' hQ hL hR hm, Cvar_congr hQ]

end congr

/-! ### Scaling row functions; empirical measures -/

/-- `c φ` for `c ≥ 0`. -/
noncomputable def RowFn.smul (c : ℝ) (hc : 0 ≤ c) (F : RowFn K) : RowFn K where
  φ y := c * F.φ y
  gφ y := c • F.gφ y
  hφ y := by
    refine ((F.hφ y).const_mul c).congr_fderiv ?_
    ext v; simp [real_inner_smul_left]
  hgφ := F.hgφ.const_smul c
  h₁ := c * F.h₁
  h₂ := c * F.h₂
  hb1 := by rw [norm_smul, Real.norm_of_nonneg hc]; exact mul_le_mul_of_nonneg_left F.hb1 hc
  hb2 y := by
    have hd : DifferentiableAt ℝ F.gφ y := (F.hgφ.differentiable one_ne_zero) y
    rw [show (fun y => c • F.gφ y) = c • F.gφ from rfl, fderiv_const_smul hd, norm_smul,
      Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (F.hb2 y) hc

/-- The empirical measure `n⁻¹ Σ_i δ_{y_i}`. -/
noncomputable def empM {α E : Type*} [Fintype α] [MeasurableSpace E] (y : α → E) : Measure E :=
  ((Fintype.card α : ENNReal)⁻¹) • ∑ i, Measure.dirac (y i)

lemma empM_prob {α E : Type*} [Fintype α] [Nonempty α] [MeasurableSpace E] (y : α → E) :
    IsProbabilityMeasure (empM y) := by
  constructor
  have h0 : (Fintype.card α : ENNReal) ≠ 0 := by simp
  simp only [empM, Measure.smul_apply, Measure.finsetSum_apply, measure_univ, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _)

lemma integrable_empM {α E : Type*} [Fintype α] [Nonempty α] [MeasurableSpace E] [MeasurableSingletonClass E]
    (y : α → E) (f : E → ℝ) : Integrable f (empM y) := by
  refine Integrable.smul_measure ?_ (by simp)
  exact (integrable_finsetSum_measure).2 fun i _ => integrable_dirac (by simp)

lemma integral_empM {α E : Type*} [Fintype α] [MeasurableSpace E] [MeasurableSingletonClass E]
    (y : α → E) (f : E → ℝ) : ∫ x, f x ∂(empM y) = (Fintype.card α : ℝ)⁻¹ * ∑ i, f (y i) := by
  rw [empM, integral_smul_measure, integral_finsetSum_measure fun i _ => integrable_dirac (by simp)]
  simp [integral_dirac, ENNReal.toReal_inv]

/-! ### The row law of `ℓ*` -/

section RowLawMeasure

variable {K : Type*} [Fintype K] [DecidableEq K]
  {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]

/-- The law of `ℓ* = sol(ξ, z)` with `ξ ∼ P` and `z ∼ N(0, Σ)` independent. -/
noncomputable def rowLaw (G : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) : Measure (EuclideanSpace ℝ K) :=
  (P.prod (multivariateGaussian 0 Sg)).map (fun p => G.sol p.1 p.2)

variable (G : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]

lemma aemeasurable_sol : AEMeasurable (fun p : Ξ × EuclideanSpace ℝ K => G.sol p.1 p.2)
    (P.prod (multivariateGaussian 0 Sg)) :=
  G.continuous_sol.measurable.aemeasurable

instance rowLaw_prob : IsProbabilityMeasure (rowLaw G Sg P) :=
  by unfold rowLaw; infer_instance

/-- The bound `c₁ + c₂ (‖z‖² + ‖g(ξ,0)‖²)` is integrable. -/
lemma integrable_bound (hg4 : Integrable (fun ξ => ‖G.g ξ 0‖ ^ 4) P) (c₁ c₂ : ℝ) :
    Integrable (fun p : Ξ × EuclideanSpace ℝ K => c₁ + c₂ * (‖p.2‖ ^ 2 + ‖G.g p.1 0‖ ^ 2))
      (P.prod (multivariateGaussian 0 Sg)) := by
  have h1 : Integrable (fun p : Ξ × EuclideanSpace ℝ K => ‖p.2‖ ^ 2) (P.prod (multivariateGaussian 0 Sg)) :=
    (integrable_normSq_gauss Sg).comp_snd P
  have h2 : Integrable (fun p : Ξ × EuclideanSpace ℝ K => ‖G.g p.1 0‖ ^ 2)
      (P.prod (multivariateGaussian 0 Sg)) :=
    ((memLp_gsq G P hg4).integrable one_le_two).comp_fst _
  exact (integrable_const _).add ((h1.add h2).const_mul _)

lemma integrable_rowFn_sol (hg4 : Integrable (fun ξ => ‖G.g ξ 0‖ ^ 4) P) (φ : RowFn K) :
    Integrable (fun p : Ξ × EuclideanSpace ℝ K => φ.φ (G.sol p.1 p.2)) (P.prod (multivariateGaussian 0 Sg)) := by
  have hμ := G.hμ
  have h1 := φ.h₁_nonneg
  have h2 := φ.h₂_nonneg
  refine (integrable_bound G Sg P hg4 (|φ.φ 0| + φ.h₁) ((φ.h₁ + φ.h₂) * (2 / G.μ ^ 2))).mono'
    (cont_solφ G φ).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs]
  have := φ.abs_le (G.sol p.1 p.2)
  have hs := sol_sq_le G p.1 p.2
  have : (φ.h₁ + φ.h₂) * ‖G.sol p.1 p.2‖ ^ 2 ≤
      (φ.h₁ + φ.h₂) * (2 / G.μ ^ 2 * (‖p.2‖ ^ 2 + ‖G.g p.1 0‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  nlinarith

/-- `∫ φ d(law of ℓ*) = E_ξ Φ̄(ξ)` for every row function. -/
theorem integral_rowLaw (hg4 : Integrable (fun ξ => ‖G.g ξ 0‖ ^ 4) P) (φ : RowFn K) :
    ∫ y, φ.φ y ∂(rowLaw G Sg P) = ∫ x, Φbar G Sg φ x ∂P := by
  rw [rowLaw, integral_map (aemeasurable_sol G Sg P) (continuous_rowFn φ).aestronglyMeasurable,
    integral_prod _ (integrable_rowFn_sol G Sg P hg4 φ)]
  rfl

/-- The law of `ℓ*` has a finite second moment. -/
theorem integrable_sq_rowLaw (hg4 : Integrable (fun ξ => ‖G.g ξ 0‖ ^ 4) P) :
    Integrable (fun y => 1 + ‖y‖ ^ 2) (rowLaw G Sg P) := by
  have hμ := G.hμ
  rw [rowLaw, integrable_map_measure (by fun_prop) (aemeasurable_sol G Sg P)]
  refine (integrable_bound G Sg P hg4 1 (2 / G.μ ^ 2)).mono'
    (by have := G.continuous_sol; fun_prop) (ae_of_all _ fun p => ?_)
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  linarith [sol_sq_le G p.1 p.2]

end RowLawMeasure

/-! ### The sequence of problems -/

section Seq

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  {ι κ Λ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, Fintype (Λ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  {N : ℕ → ℕ} {Q : ∀ n, Consts (ι n) (κ n)}

/-- **A sequence of random-row problems with common data**: the same row problems, input laws, scalar constants,
order parameters and `μ`, a population fixed point for each `n`, and `n = |ι_n| → ∞`. -/
structure SeqHyp (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (PL : Measure ΞL) (PR : Measure ΞR) : Prop where
  fp : ∀ n, PopFP (F n).C₀ (Q n) FL FR PL PR
  hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL
  hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR
  hQ : ∀ n, SameScalars (Q n) (Q 0)
  hL : ∀ n, (F n).C₀.QL = (F 0).C₀.QL
  hR : ∀ n, (F n).C₀.QR = (F 0).C₀.QR
  hm : ∀ n, (F n).m₀.μ = (F 0).m₀.μ
  hφ₁ : 0 < (Q 0).φ₁
  hφ₂ : 0 < (Q 0).φ₂
  hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop

/-- The joint law of the row inputs and the Gaussian variables. -/
noncomputable abbrev Pn (PL : Measure ΞL) (PR : Measure ΞR) (n : ℕ) :
    Measure (((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) :=
  ((Measure.pi fun _ : ι n => PL).prod (Measure.pi fun _ : κ n => PR)).prod (gaussPi (N n + 1))

/-- The rows `ℓ_i(x₁)`. -/
noncomputable def rowv (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (n : ℕ)
    (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) (i : ι n) : EuclideanSpace ℝ K :=
  rowL (Sum.inl i) (((F n).m ω.1).X (Frozen.Core.thS 1 ω.2))

lemma err0_congr (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (PL : Measure ΞL) (PR : Measure ΞR)
    (hQ : ∀ n, SameScalars (Q n) (Q 0)) (hL : ∀ n, (F n).C₀.QL = (F 0).C₀.QL)
    (hR : ∀ n, (F n).C₀.QR = (F 0).C₀.QR) (n : ℕ) (d cL cR : ℝ) :
    err0 (F n) PL PR d cL cR = err0 (F 0) PL PR d cL cR := by
  simp only [err0, hL n, hR n, (hQ n).hα]

lemma tendsto_ofReal_div_sq (A : ℝ) :
    Tendsto (fun R : ℝ => ENNReal.ofReal (A / R ^ 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℝ => A / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  simpa using ENNReal.tendsto_ofReal h

lemma tendsto_err0 (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (PL : Measure ΞL) (PR : Measure ΞR) :
    Tendsto (fun R : ℝ => err0 (F 0) PL PR R R R) atTop (𝓝 0) := by
  simp only [err0, ← Finset.sum_div]
  rw [show (0 : ENNReal) = (0 + 0) + (0 + 0) by simp]
  exact ((tendsto_ofReal_div_sq _).add (tendsto_ofReal_div_sq _)).add
    ((tendsto_ofReal_div_sq _).add (tendsto_ofReal_div_sq _))

lemma Φbar_smul {Ξ : Type*} [TopologicalSpace Ξ] (G : RowSide Ξ K) (Sg : Matrix K K ℝ) (φ : RowFn K)
    {c : ℝ} (hc : 0 ≤ c) (x : Ξ) : Φbar G Sg (φ.smul c hc) x = c * Φbar G Sg φ x := by
  simp only [Φbar, rE, RowFn.smul]
  exact integral_const_mul _ _

variable {F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)} {PL : Measure ΞL} {PR : Measure ΞR}
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

/-- The deviation `n⁻¹Σ_i φ(ℓ_i(x₁)) − E φ(ℓ*)`. -/
noncomputable def devL (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (PL : Measure ΞL) (φ : RowFn K) (n : ℕ)
    (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) : ℝ :=
  (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, φ.φ (rowv F n ω i) - ∫ x, Φbar FL (F 0).C₀.QR φ x ∂PL

/-- The bounds of `joint_rowlaw_L`, with constants that do not depend on `n`. -/
theorem seq_bound (S : SeqHyp F PL PR) (φ : RowFn K) (hF1 : Real.sqrt 2 * φ.h₁ ≤ (Q 0).φ₁)
    (hF2 : Real.sqrt 2 * φ.h₂ ≤ (Q 0).φ₁) (hF3 : φ.h₂ ≤ (Q 0).φ₂) {R : ℝ} (hR : 0 < R) (n : ℕ) {t : ℝ}
    (ht : 0 < t) :
    Pn PL PR n {ω | (KOE (F 0).C₀ (Q 0) K (Real.sqrt (R ^ 2 + R ^ 2 / (Q 0).α))
          ((1 + R) * Real.exp (Kbc (F 0).C₀ (Q 0) K (Real.sqrt (R ^ 2 + R ^ 2 / (Q 0).α)))) + R + t) /
          (Q n).s ≤ |devL F PL φ n ω|} ≤
      (err0 (F 0) PL PR R R R + ENNReal.ofReal (variance (Φbar FL (F 0).C₀.QR φ) PL / R ^ 2)) +
      ENNReal.ofReal (KΦ (F 0).C₀ (Q 0) * M4c (F 0).C₀ (Real.sqrt (R ^ 2 + R ^ 2 / (Q 0).α)) / t ^ 2) := by
  have hQn := S.hQ n
  have h := joint_rowlaw_L (F n) PL PR (S.fp n) S.hg4L S.hg4R hR hR hR hR φ (by rw [hQn.hφ₁]; exact hF1)
    (by rw [hQn.hφ₁]; exact hF2) (by rw [hQn.hφ₂]; exact hF3) ht
  rw [hQn.hα, KOE_congr _ _ hQn (S.hL n) (S.hR n) (S.hm n), Kbc_congr _ _ hQn (S.hL n) (S.hR n) (S.hm n),
    KΦ_congr _ _ hQn (S.hL n) (S.hR n) (S.hm n), M4c_congr _ _ hQn (S.hL n) (S.hR n) (S.hm n),
    err0_congr F PL PR S.hQ S.hL S.hR n, S.hR n] at h
  refine le_trans (measure_mono fun ω hω => ?_) h
  simp only [Set.mem_setOf_eq, devL, rowv] at hω ⊢
  convert hω using 2
  ring

/-- **`cor:rowlaw` along the sequence**: for every row function `φ`, `n⁻¹Σ_i φ(ℓ_i(x₁)) → E φ(ℓ*)` in
probability. -/
theorem seq_tendsto (S : SeqHyp F PL PR) (φ : RowFn K) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => Pn PL PR n {ω | τ ≤ |devL F PL φ n ω|}) atTop (𝓝 0) := by
  -- rescale `φ` so that it satisfies the bounds on `φ₁, φ₂`
  have h1 := φ.h₁_nonneg
  have h2 := φ.h₂_nonneg
  set m := min (Q 0).φ₁ (Q 0).φ₂
  have hm : 0 < m := lt_min S.hφ₁ S.hφ₂
  set D := Real.sqrt 2 * (φ.h₁ + φ.h₂) + φ.h₂ + 1
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hD : 0 < D := by positivity
  set c := m / D
  have hc : 0 < c := div_pos hm hD
  have hcD : c * D = m := div_mul_cancel₀ m hD.ne'
  have hm1 : m ≤ (Q 0).φ₁ := min_le_left _ _
  have hm2 : m ≤ (Q 0).φ₂ := min_le_right _ _
  set ψ := φ.smul c hc.le
  have hF1 : Real.sqrt 2 * ψ.h₁ ≤ (Q 0).φ₁ := by
    show Real.sqrt 2 * (c * φ.h₁) ≤ _
    nlinarith [mul_nonneg hs2 h2, mul_nonneg hc.le (mul_nonneg hs2 h2), mul_nonneg hc.le h2]
  have hF2 : Real.sqrt 2 * ψ.h₂ ≤ (Q 0).φ₁ := by
    show Real.sqrt 2 * (c * φ.h₂) ≤ _
    nlinarith [mul_nonneg hs2 h1, mul_nonneg hc.le (mul_nonneg hs2 h1), mul_nonneg hc.le h2]
  have hF3 : ψ.h₂ ≤ (Q 0).φ₂ := by
    show c * φ.h₂ ≤ _
    nlinarith [mul_nonneg hs2 h1, mul_nonneg hc.le (mul_nonneg hs2 h1), mul_nonneg hc.le (mul_nonneg hs2 h2)]
  -- the deviation of `ψ` is `c` times that of `φ`
  have hdev : ∀ n ω, devL F PL ψ n ω = c * devL F PL φ n ω := fun n ω => by
    have hΦ : ∀ x, Φbar FL (F 0).C₀.QR ψ x = c * Φbar FL (F 0).C₀.QR φ x := Φbar_smul FL _ φ hc.le
    simp only [devL, hΦ, integral_const_mul]
    simp only [ψ, RowFn.smul]
    rw [← Finset.mul_sum]; ring
  have hs : Tendsto (fun n => (Q n).s) atTop atTop := by
    simp only [Est.Consts.s]; exact Real.tendsto_sqrt_atTop.comp S.hn
  have hb : ∀ ε : ℝ, 0 < ε → ∃ c' b : ℝ, ∃ a : ENNReal, a ≤ ENNReal.ofReal ε ∧
      ∀ n (t : ℝ), 0 < t → Pn PL PR n {ω | (c' + t) / (Q n).s ≤ |devL F PL ψ n ω|} ≤
        a + ENNReal.ofReal (b / t ^ 2) := by
    intro ε hε
    have hg := (tendsto_err0 F PL PR).add (tendsto_ofReal_div_sq (variance (Φbar FL (F 0).C₀.QR ψ) PL))
    rw [add_zero] at hg
    obtain ⟨R, hR1, hR2⟩ := ((hg.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨_, _, _, hR1, fun n t ht => seq_bound S ψ hF1 hF2 hF3 hR2 n ht⟩
  have key := W2.tendsto_of_scaled_bound (P := Pn PL PR) (fun n => devL F PL ψ n) hs hb (mul_pos hc hτ)
  refine key.congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq, hdev, abs_mul, abs_of_pos hc]
  exact mul_le_mul_iff_of_pos_left hc

/-- **`thm:obs-w2`(i)–(ii) along the sequence, `L`-rows.** Let `μ̂_n = n⁻¹Σ_i δ_{ℓ_i(x₁)}` and let `μ` be a
probability measure with finite second moment whose integrals of the row functions are `E φ(ℓ*)` (the row law
of `ℓ*`). Then `∫ φ dμ̂_n → ∫ φ dμ` in probability for every bounded continuous `φ` and for `|a|²`, for every
bounded measurable `μ`-a.e. continuous `φ`, and for every continuous `φ` with `|φ(a)| ≤ C(1+|a|²)`. -/
theorem seq_rowlaw_weak (S : SeqHyp F PL PR) {μ : Measure (EuclideanSpace ℝ K)} [IsProbabilityMeasure μ]
    (hμ : ∀ φ : RowFn K, ∫ y, φ.φ y ∂μ = ∫ x, Φbar FL (F 0).C₀.QR φ x ∂PL)
    (hwμ : Integrable (fun y => 1 + ‖y‖ ^ 2) μ) :
    (∀ (g : EuclideanSpace ℝ K → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
      W2.ConvP (Pn PL PR) (fun n ω => empM (rowv F n ω)) μ g) ∧
    W2.ConvP (Pn PL PR) (fun n ω => empM (rowv F n ω)) μ (fun y => ‖y‖ ^ 2) ∧
    (∀ (f : EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ x, |f x| ≤ M) →
      (∀ᵐ x ∂μ, ContinuousAt f x) → W2.ConvP (Pn PL PR) (fun n ω => empM (rowv F n ω)) μ f) ∧
    (∀ (f : EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C → (∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) →
      W2.ConvP (Pn PL PR) (fun n ω => empM (rowv F n ω)) μ f) := by
  refine W2.rowlaw_weak (fun n ω => empM_prob _) hwμ (fun n ω => integrable_empM _ _) fun φ t ht => ?_
  refine (seq_tendsto S φ ht).congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq, devL, integral_empM, hμ]

/-- **`thm:obs-w2`(ii) in `L¹`** along the sequence, for bounded `μ`-a.e. continuous `φ`. -/
theorem seq_rowlaw_L1 (S : SeqHyp F PL PR) {μ : Measure (EuclideanSpace ℝ K)} [IsProbabilityMeasure μ]
    (hμ : ∀ φ : RowFn K, ∫ y, φ.φ y ∂μ = ∫ x, Φbar FL (F 0).C₀.QR φ x ∂PL)
    (hwμ : Integrable (fun y => 1 + ‖y‖ ^ 2) μ)
    {f : EuclideanSpace ℝ K → ℝ} (hfm : Measurable f) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |f x| ≤ M)
    (hc : ∀ᵐ x ∂μ, ContinuousAt f x) (hmeas : ∀ n, Measurable fun ω => ∫ x, f x ∂(empM (rowv F n ω))) :
    Tendsto (fun n => ∫ ω, |∫ x, f x ∂(empM (rowv F n ω)) - ∫ x, f x ∂μ| ∂(Pn PL PR n)) atTop (𝓝 0) :=
  W2.convL1_of_convP (fun n => inferInstance) (fun n ω => empM_prob _) hfm.aestronglyMeasurable hM0 hM
    (fun _ _ => hfm.aestronglyMeasurable) hmeas ((seq_rowlaw_weak S hμ hwμ).2.2.1 f M hfm hM hc)

/-- **`thm:obs-w2`(i)–(ii) along the sequence, with the row law of `ℓ*` itself** (no hypothesis on `μ`):
`μ̂_n → Law(ℓ*)` weakly in probability with second moments, and `∫ φ dμ̂_n → E φ(ℓ*)` in probability for every
bounded `Law(ℓ*)`-a.e. continuous `φ` and every continuous `φ` of quadratic growth. -/
theorem seq_rowlaw_weak' (S : SeqHyp F PL PR) :
    let μ := rowLaw FL (F 0).C₀.QR PL
    (∀ (g : EuclideanSpace ℝ K → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
      W2.ConvP (Pn PL PR) (fun n ω => empM (rowv F n ω)) μ g) ∧
    W2.ConvP (Pn PL PR) (fun n ω => empM (rowv F n ω)) μ (fun y => ‖y‖ ^ 2) ∧
    (∀ (f : EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ x, |f x| ≤ M) →
      (∀ᵐ x ∂μ, ContinuousAt f x) → W2.ConvP (Pn PL PR) (fun n ω => empM (rowv F n ω)) μ f) ∧
    (∀ (f : EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C → (∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) →
      W2.ConvP (Pn PL PR) (fun n ω => empM (rowv F n ω)) μ f) :=
  seq_rowlaw_weak S (integral_rowLaw FL _ PL S.hg4L) (integrable_sq_rowLaw FL _ PL S.hg4L)

end Seq

end FrozenCGMT.Bridge
