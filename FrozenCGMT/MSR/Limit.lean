/-
**The limit of an MSR action: `W₂` convergence and propagation of chaos** (`thm:obs-w2`, `cor:chaos` in the setting of
`thm:nonconvex`).

Sizes `|ι_n| = α|κ_n| → ∞`, i.i.d. row inputs, and the fixed point `V = P.fp` of `lem:causal-fp`.

* `convL`, `convR`: the row averages of every row function converge in probability.
* **`weakL`, `weakR`, `w2L`, `w2R`**: the empirical laws of the rows of the stationary point converge, weakly with
  second moments and in `W₂`, in probability, to the laws of the solutions of the population row problems.
* `X_perm`, `exchL`, `exchR`: permuting the rows permutes the stationary point, so the rows are exchangeable.
* **`chaosL`, `chaosR`**: `m` fixed rows are asymptotically independent, each with the limit law.

The rows are full rows. For gradient descent an `R`-row contains the whole trajectory `(w_0, …, w_M)`.
-/
import FrozenCGMT.MSR.RowLaw
import FrozenCGMT.W2.ChaosDyn
import FrozenCGMT.W2.Exch

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts)

variable {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K]

local notation "θs" => Frozen.Core.thS

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR)

/-- The limit law of the `L`-rows. -/
noncomputable def limL : Measure (EuclideanSpace ℝ K) := lawF P.FL P.fp.QR (-P.fp.χR) P.PL

/-- The limit law of the `R`-rows. -/
noncomputable def limR : Measure (EuclideanSpace ℝ K) := lawF P.FR (P.α • P.fp.QL) (-(P.α • P.fp.χL)) P.PR

instance limL_prob : IsProbabilityMeasure P.limL := by
  have := P.pL; unfold limL; infer_instance

instance limR_prob : IsProbabilityMeasure P.limR := by
  have := P.pR; unfold limR; infer_instance

/-! ### Constants -/

/-- Constants with `φ₁ = φ₂ = 2 + 2α + |D|`. -/
noncomputable def cst {ι κ : Type*} [Fintype ι] [Fintype κ] (hα : 0 < P.α) (D : ℝ)
    (hnp : (Fintype.card ι : ℝ) = P.α * Fintype.card κ) (hn : 1 ≤ (Fintype.card ι : ℝ)) : Consts ι κ where
  μ := 1
  c₃ := |Fintype.card τ * (P.C2 * 3)|
  c₄ := |Fintype.card τ * (P.C3 * 4)|
  π₀ := 1 + P.α
  φ₁ := 2 + 2 * P.α + |D|
  φ₂ := 2 + 2 * P.α + |D|
  α := P.α
  hμ := one_pos
  hc₃ := abs_nonneg _
  hc₄ := abs_nonneg _
  hπ₀ := by positivity
  hφ₁ := by positivity
  hφ₂ := by positivity
  hα := hα
  hnp := hnp
  hn := hn

lemma cst_hyps {ι κ : Type*} [Fintype ι] [Fintype κ] (hα : 0 < P.α) (D : ℝ)
    (hnp : (Fintype.card ι : ℝ) = P.α * Fintype.card κ) (hn : 1 ≤ (Fintype.card ι : ℝ)) :
    P.QHyps (P.cst hα D hnp hn) where
  hα := rfl
  h3 := le_abs_self _
  h4 := le_abs_self _
  hQ := by
    have := abs_nonneg D
    exact ⟨⟨by simp only [cst]; linarith, by simp only [cst]; linarith⟩,
      ⟨by simp only [cst]; linarith, by simp only [cst]; linarith⟩,
      ⟨by simp only [cst]; linarith, by simp only [cst]; linarith⟩⟩

lemma tendsto_errG (V : KP S) (a : ℝ) :
    Tendsto (fun d : ℝ => P.errG V d + ENNReal.ofReal (a / d ^ 2)) atTop (𝓝 0) := by
  have h := ((tendsto_ofReal_div_sq (vG P.FL P.PL V.QR (-V.χR))).add
    (tendsto_ofReal_div_sq (P.α * vG P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))))).add (tendsto_ofReal_div_sq a)
  simpa [errG] using h

/-! ### Convergence of the row averages -/

section Seq

variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

/-- The sizes, and the hypotheses on the population problem. -/
structure Sizes (ι κ : ℕ → Type*) [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] : Prop where
  hα : 0 < P.α
  hnp : ∀ n, (Fintype.card (ι n) : ℝ) = P.α * Fintype.card (κ n)
  hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop
  hA : S.A.Nonempty
  mL : MemLp (g0sq P.FL) 2 P.PL
  mR : MemLp (g0sq P.FR) 2 P.PR

/-- The rows of the stationary point at `s = 1`. -/
noncomputable def rows {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) (r : ι ⊕ κ) : EuclideanSpace ℝ K :=
  rowL r ((P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2))

lemma continuous_rows {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (r : ι ⊕ κ) :
    Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) => P.rows q r :=
  (rowL r).continuous.comp (P.continuous_X P.fp)

variable {P}
variable (Z : P.Sizes ι κ)

lemma Sizes.hp (Z : P.Sizes ι κ) : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) atTop atTop := by
  have h := Z.hn.const_mul_atTop (inv_pos.2 Z.hα)
  refine h.congr fun n => ?_
  rw [Z.hnp, ← mul_assoc, inv_mul_cancel₀ Z.hα.ne', one_mul]

lemma one_le_card (α : Type*) [Fintype α] [Nonempty α] : 1 ≤ (Fintype.card α : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := α)

/-- From the joint bounds, with constants that do not depend on `n`, to convergence in probability. -/
lemma conv_of_joint (Z : P.Sizes ι κ) (D a : ℝ)
    (X : ∀ n, (((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ)) → ℝ)
    (h : ∀ n (d t : ℝ), 0 < d → 0 < t → P.PJ (ι n) (κ n)
      {q | (P.KOb P.fp (P.cst Z.hα D (Z.hnp n) (one_le_card (ι n))) d + d + t) /
        (P.cst Z.hα D (Z.hnp n) (one_le_card (ι n))).s ≤ |X n q|} ≤
      (P.errG P.fp d + ENNReal.ofReal (a / d ^ 2)) +
        ENNReal.ofReal (P.KFb P.fp (P.cst Z.hα D (Z.hnp n) (one_le_card (ι n))) d / t ^ 2))
    {t : ℝ} (ht : 0 < t) : Tendsto (fun n => P.PJ (ι n) (κ n) {q | t ≤ |X n q|}) atTop (𝓝 0) := by
  set Q := fun n => P.cst Z.hα D (Z.hnp n) (one_le_card (ι n)) with hQ
  have hsc : ∀ n, SameScalars (Q n) (Q 0) := fun n => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hs : Tendsto (fun n => (Q n).s) atTop atTop := by
    simp only [Est.Consts.s]; exact Real.tendsto_sqrt_atTop.comp Z.hn
  refine W2.tendsto_of_scaled_bound (P := fun n => P.PJ (ι n) (κ n)) X hs (fun ε hε => ?_) ht
  obtain ⟨d, hd1, hd2⟩ := (((P.tendsto_errG P.fp a).eventually
    (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).and (eventually_gt_atTop 0)).exists
  refine ⟨P.KOb P.fp (Q 0) d + d, P.KFb P.fp (Q 0) d, _, hd1, fun n t ht => ?_⟩
  have h' := h n d t hd2 ht
  rwa [P.KOb_congr P.fp (hsc n), P.KFb_congr P.fp (hsc n)] at h'

/-- **The `L`-row averages converge in probability.** -/
theorem convL (Z : P.Sizes ι κ) (φ : RowFn K) : W2.ConvP (fun n => P.PJ (ι n) (κ n))
    (fun n q => empM fun i : ι n => P.rows q (Sum.inl i)) P.limL φ.φ := by
  intro t ht
  have h1 := φ.h₁_nonneg
  have h2 := φ.h₂_nonneg
  set D := Real.sqrt 2 * (φ.h₁ + φ.h₂) + φ.h₂ with hD
  have hs2 := Real.sqrt_nonneg 2
  have hDa : D ≤ |D| := le_abs_self D
  have hα := Z.hα
  have m1 := mul_nonneg hs2 h1
  have m2 := mul_nonneg hs2 h2
  refine (conv_of_joint Z D (variance (barF P.FL P.fp.QR (-P.fp.χR) φ) P.PL) (fun n q =>
    (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, φ.φ (P.rows q (Sum.inl i)) - ∫ y, φ.φ y ∂P.limL)
    (fun n d t hd ht => P.joint_L P.fp (P.cst_hyps Z.hα D (Z.hnp n) (one_le_card (ι n))) Z.hA P.fp_spec
      Z.mL Z.mR hd φ ?_ ?_ ?_ ht) ht).congr fun n => ?_
  · simp only [cst]; nlinarith
  · simp only [cst]; nlinarith
  · simp only [cst]; nlinarith
  · simp only [integral_empM]

/-- **The `R`-row averages converge in probability.** -/
theorem convR (Z : P.Sizes ι κ) (φ : RowFn K) : W2.ConvP (fun n => P.PJ (ι n) (κ n))
    (fun n q => empM fun j : κ n => P.rows q (Sum.inr j)) P.limR φ.φ := by
  intro t ht
  have h1 := φ.h₁_nonneg
  have h2 := φ.h₂_nonneg
  have hα := Z.hα
  set D := Real.sqrt 2 * Real.sqrt P.α * φ.h₁ + Real.sqrt 2 * P.α * φ.h₂ + P.α * φ.h₂ with hD
  have hDa : D ≤ |D| := le_abs_self D
  have m1 : 0 ≤ Real.sqrt 2 * Real.sqrt P.α * φ.h₁ := by positivity
  have m2 : 0 ≤ Real.sqrt 2 * P.α * φ.h₂ := by positivity
  have m3 : 0 ≤ P.α * φ.h₂ := by positivity
  refine (conv_of_joint Z D (P.α * variance (barF P.FR (P.α • P.fp.QL) (-(P.α • P.fp.χL)) φ) P.PR) (fun n q =>
    (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, φ.φ (P.rows q (Sum.inr j)) - ∫ y, φ.φ y ∂P.limR)
    (fun n d t hd ht => P.joint_R P.fp (P.cst_hyps Z.hα D (Z.hnp n) (one_le_card (ι n))) Z.hA P.fp_spec
      Z.mL Z.mR hd φ ?_ ?_ ?_ ht) ht).congr fun n => ?_
  · simp only [cst]; linarith
  · simp only [cst]; linarith
  · simp only [cst]; linarith
  · simp only [integral_empM]

/-- **`thm:obs-w2`(i)–(ii) for an MSR action, `L`-rows.** -/
theorem weakL (Z : P.Sizes ι κ) :
    (∀ (g : EuclideanSpace ℝ K → ℝ) (B : ℝ), Continuous g → (∀ x, |g x| ≤ B) →
      W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM fun i : ι n => P.rows q (Sum.inl i)) P.limL g) ∧
    W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM fun i : ι n => P.rows q (Sum.inl i)) P.limL
      (fun y => ‖y‖ ^ 2) ∧
    (∀ (f : EuclideanSpace ℝ K → ℝ) (B : ℝ), Measurable f → (∀ x, |f x| ≤ B) →
      (∀ᵐ x ∂P.limL, ContinuousAt f x) →
      W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM fun i : ι n => P.rows q (Sum.inl i)) P.limL f) ∧
    (∀ (f : EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C → (∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) →
      W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM fun i : ι n => P.rows q (Sum.inl i)) P.limL f) := by
  have := P.pL
  exact W2.rowlaw_weak (fun n q => empM_prob _) (integrable_sq_lawF P.FL P.fp.QR P.PL P.fp.sokL Z.mL)
    (fun n q => integrable_empM _ _) fun φ => convL Z φ

/-- **`thm:obs-w2`(i)–(ii) for an MSR action, `R`-rows.** -/
theorem weakR (Z : P.Sizes ι κ) :
    (∀ (g : EuclideanSpace ℝ K → ℝ) (B : ℝ), Continuous g → (∀ x, |g x| ≤ B) →
      W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM fun j : κ n => P.rows q (Sum.inr j)) P.limR g) ∧
    W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM fun j : κ n => P.rows q (Sum.inr j)) P.limR
      (fun y => ‖y‖ ^ 2) ∧
    (∀ (f : EuclideanSpace ℝ K → ℝ) (B : ℝ), Measurable f → (∀ x, |f x| ≤ B) →
      (∀ᵐ x ∂P.limR, ContinuousAt f x) →
      W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM fun j : κ n => P.rows q (Sum.inr j)) P.limR f) ∧
    (∀ (f : EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C → (∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) →
      W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM fun j : κ n => P.rows q (Sum.inr j)) P.limR f) := by
  have := P.pR
  exact W2.rowlaw_weak (fun n q => empM_prob _)
    (integrable_sq_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) Z.mR)
    (fun n q => integrable_empM _ _) fun φ => convR Z φ

lemma sq_of_one {μ : Measure (EuclideanSpace ℝ K)} (h : Integrable (fun y => 1 + ‖y‖ ^ 2) μ) :
    Integrable (fun y => ‖y‖ ^ 2) μ :=
  h.mono' (by fun_prop) (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith)

/-- **`W₂` convergence of the empirical law of the `L`-rows, in probability.** -/
theorem w2L (Z : P.Sizes ι κ) : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.PJ (ι n) (κ n)
    {q | ENNReal.ofReal ε ≤ W2.W2sq (empM fun i : ι n => P.rows q (Sum.inl i)) P.limL}) atTop (𝓝 0) := by
  have := P.pL
  exact W2.w2_of_convP (fun n q => empM_prob _) (fun n q => integrable_empM _ _)
    (sq_of_one (integrable_sq_lawF P.FL P.fp.QR P.PL P.fp.sokL Z.mL))
    fun f hf hb => (weakL Z).2.2.2 f 1 hf zero_le_one fun x => by rw [one_mul]; exact hb x

/-- **`W₂` convergence of the empirical law of the `R`-rows, in probability.** -/
theorem w2R (Z : P.Sizes ι κ) : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.PJ (ι n) (κ n)
    {q | ENNReal.ofReal ε ≤ W2.W2sq (empM fun j : κ n => P.rows q (Sum.inr j)) P.limR}) atTop (𝓝 0) := by
  have := P.pR
  exact W2.w2_of_convP (fun n q => empM_prob _) (fun n q => integrable_empM _ _)
    (sq_of_one (integrable_sq_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) Z.mR))
    fun f hf hb => (weakR Z).2.2.2 f 1 hf zero_le_one fun x => by rw [one_mul]; exact hb x

end Seq

/-! ### Exchangeability -/

section Exch

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The permutation `(i, j) ↦ (σ i, τ j)` of the entries of `X`. The sources stay. -/
noncomputable def permC (σ : Equiv.Perm ι) (ρ : Equiv.Perm κ) : Equiv.Perm (Fin (NC ι κ K + 1)) :=
  ((eC (ι := ι) (κ := κ) (K := K)).trans
    (Equiv.sumCongr (Equiv.prodCongr σ ρ) (Equiv.refl (Option ((ι ⊕ κ) × K))))).trans eC.symm

lemma Xm_perm (σ : Equiv.Perm ι) (ρ : Equiv.Perm κ) (g : Fin (NC ι κ K + 1) → ℝ) (i : ι) (j : κ) :
    MProb.Xm (g ∘ permC (K := K) σ ρ) i j = MProb.Xm g (σ i) (ρ j) := by
  simp [MProb.Xm, gX, permC]

/-- **Equivariance**: permuted row inputs and permuted entries of `X` give the permuted stationary point. -/
theorem X_perm (V : KP S) (σ : Equiv.Perm ι) (ρ : Equiv.Perm κ) (ξ : ι → ΞL) (ς : κ → ΞR)
    (g : Fin (NC ι κ K + 1) → ℝ) :
    (P.inst V (ξ ∘ σ) (ς ∘ ρ)).core.X (θs 1 (g ∘ permC σ ρ)) =
      permSp σ ρ ((P.inst V ξ ς).core.X (θs 1 g)) := by
  have e1 : ∀ h : Fin (NC ι κ K + 1) → ℝ, (θs 1 h : Frozen.Par (NC ι κ K)) = (1, 0, h) := fun h => by
    simp [Frozen.Core.thS, Frozen.Core.th]
  set x := (P.inst V ξ ς).core.X (θs 1 g) with hx
  have h0 : (P.inst V ξ ς).data.gradΩ (1, 0, g) x = 0 := by
    rw [hx, e1]; exact (P.inst V ξ ς).core.gradΩ_X _
  have hc : ∀ (r : ι ⊕ κ) (a : K), permSp σ ρ x (r, a) = x (Sum.map σ ρ r, a) := fun r a => by
    rw [← rowL_apply, rowL_permSp, rowL_apply]
  have hxP : (S.glay ι κ).Pr x = x := (P.inst V ξ ς).cdata.X_dual _
  have hPr : (S.glay ι κ).Pr (permSp σ ρ x) = permSp σ ρ x := by
    ext ⟨r, a⟩
    have hs : (S.glay ι κ).prim (r, a) = (S.glay ι κ).prim (Sum.map σ ρ r, a) := by rcases r <;> rfl
    have h' := congrArg (fun y : EuclideanSpace ℝ ((ι ⊕ κ) × K) => y (Sum.map σ ρ r, a)) hxP
    simp only [Lay.Pr_apply] at h'
    rw [Lay.Pr_apply, hs, hc]
    by_cases hp : (S.glay ι κ).prim (Sum.map σ ρ r, a) = true
    · simp [hp]
    · simp only [hp, if_false, Bool.false_eq_true] at h' ⊢
      exact h'
  refine (((P.inst V (ξ ∘ σ) (ς ∘ ρ)).stat_iff _ hPr).1 ?_).symm
  rw [e1]
  ext ⟨r, a⟩
  have h1 := congrArg (fun y : EuclideanSpace ℝ ((ι ⊕ κ) × K) => y (Sum.map σ ρ r, a)) h0
  simp only [MProb.grad_apply, PiLp.zero_apply] at h1
  rw [MProb.grad_apply, rowL_permSp, PiLp.zero_apply]
  refine Eq.trans ?_ h1
  have hA : (P.inst V (ξ ∘ σ) (ς ∘ ρ)).S.A = (P.inst V ξ ς).S.A := rfl
  rcases r with i | j
  · have hr : (P.inst V (ξ ∘ σ) (ς ∘ ρ)).rw (Sum.inl i) = (P.inst V ξ ς).rw (Sum.map σ ρ (Sum.inl i)) := rfl
    have hs : (∑ c, (g ∘ permC σ ρ) c • (P.inst V (ξ ∘ σ) (ς ∘ ρ)).Mc c) (permSp σ ρ x) (Sum.inl i, a) =
        (∑ c, g c • (P.inst V ξ ς).Mc c) x (Sum.map σ ρ (Sum.inl i), a) := by
      rw [Sum.map_inl, MProb.sumM_L, MProb.sumM_L, hA]
      congr 1
      simp only [Xm_perm, hc, Sum.map_inr]
      exact Equiv.sum_comp ρ fun j => MProb.Xm g (σ i) j * x (Sum.inr j, a)
    rw [hr, hs]
    ring
  · have hr : (P.inst V (ξ ∘ σ) (ς ∘ ρ)).rw (Sum.inr j) = (P.inst V ξ ς).rw (Sum.map σ ρ (Sum.inr j)) := rfl
    have hs : (∑ c, (g ∘ permC σ ρ) c • (P.inst V (ξ ∘ σ) (ς ∘ ρ)).Mc c) (permSp σ ρ x) (Sum.inr j, a) =
        (∑ c, g c • (P.inst V ξ ς).Mc c) x (Sum.map σ ρ (Sum.inr j), a) := by
      rw [Sum.map_inr, MProb.sumM_R, MProb.sumM_R, hA]
      congr 1
      simp only [Xm_perm, hc, Sum.map_inl]
      exact Equiv.sum_comp σ fun i => MProb.Xm g i (ρ j) * x (Sum.inl i, a)
    rw [hr, hs]
    ring

/-- The permutation of the sample space. -/
noncomputable def permΩ (σ : Equiv.Perm ι) (ρ : Equiv.Perm κ)
    (q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) :
    ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) :=
  ((q.1.1 ∘ σ, q.1.2 ∘ ρ), q.2 ∘ permC σ ρ)

lemma mp_permΩ (σ : Equiv.Perm ι) (ρ : Equiv.Perm κ) :
    MeasurePreserving (permΩ (K := K) σ ρ) (P.PJ ι κ) (P.PJ ι κ) := by
  have := P.pL
  have := P.pR
  exact ((mp_comp_perm P.PL σ).prod (mp_comp_perm P.PR ρ)).prod (mp_comp_perm _ (permC σ ρ))

lemma rows_perm (σ : Equiv.Perm ι) (ρ : Equiv.Perm κ)
    (q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) (r : ι ⊕ κ) :
    P.rows (permΩ σ ρ q) r = P.rows q (Sum.map σ ρ r) := by
  simp only [rows, permΩ, X_perm, rowL_permSp]

/-- **The `L`-rows are exchangeable.** -/
theorem exchL : W2.Exch (P.PJ ι κ) fun q (i : ι) => P.rows q (Sum.inl i) := fun σ =>
  map_comp_eq_of_mp (P.mp_permΩ σ 1)
    (measurable_pi_iff.2 fun i => (P.continuous_rows (Sum.inl i)).measurable) σ
    fun q => funext fun i => P.rows_perm σ 1 q (Sum.inl i)

/-- **The `R`-rows are exchangeable.** -/
theorem exchR : W2.Exch (P.PJ ι κ) fun q (j : κ) => P.rows q (Sum.inr j) := fun ρ =>
  map_comp_eq_of_mp (P.mp_permΩ 1 ρ)
    (measurable_pi_iff.2 fun j => (P.continuous_rows (Sum.inr j)).measurable) ρ
    fun q => funext fun j => P.rows_perm 1 ρ q (Sum.inr j)

end Exch

/-! ### Propagation of chaos -/

section Chaos

variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
variable {P}

/-- `chaos_weak` with explicit instances. -/
lemma chaos_aux {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Pr : ∀ n, Measure (Ω n)}
    {α : ℕ → Type*} [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)] [∀ n, Nonempty (α n)]
    (hP : ∀ n, IsProbabilityMeasure (Pr n)) (Y : ∀ n, Ω n → α n → EuclideanSpace ℝ K)
    (hY : ∀ n i, Measurable fun ω => Y n ω i) (hex : ∀ n, W2.Exch (Pr n) (Y n))
    (hn : Tendsto (fun n => (Fintype.card (α n) : ℝ)) atTop atTop)
    {μ : Measure (EuclideanSpace ℝ K)} [IsProbabilityMeasure μ]
    (hbc : ∀ (g : EuclideanSpace ℝ K → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
      W2.ConvP Pr (fun n ω => empM (Y n ω)) μ g)
    {m : ℕ} (e : ∀ n, Fin m → α n) (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => W2.tupPM (Pr n) (fun ω j => Y n ω (e n j))) atTop (𝓝 (W2.piPM μ m)) :=
  W2.chaos_weak hP Y hY hex hn hbc e he

/-- **Propagation of chaos for the `L`-rows.** -/
theorem chaosL (Z : P.Sizes ι κ) {m : ℕ} (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => W2.tupPM (P.PJ (ι n) (κ n)) (fun q j => P.rows q (Sum.inl (e n j)))) atTop
      (𝓝 (W2.piPM P.limL m)) := by
  have hP : ∀ n, IsProbabilityMeasure (P.PJ (ι n) (κ n)) := fun n => P.PJ_prob
  have hw := (weakL Z).1
  have hm : ∀ n (i : ι n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.rows q (Sum.inl i) := fun n i => (P.continuous_rows (Sum.inl i)).measurable
  have hex : ∀ n, W2.Exch (P.PJ (ι n) (κ n)) fun q (i : ι n) => P.rows q (Sum.inl i) := fun n => P.exchL
  exact chaos_aux hP _ hm hex Z.hn hw e he

/-- **Propagation of chaos for the `R`-rows.** -/
theorem chaosR (Z : P.Sizes ι κ) {m : ℕ} (e : ∀ n, Fin m → κ n) (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => W2.tupPM (P.PJ (ι n) (κ n)) (fun q j => P.rows q (Sum.inr (e n j)))) atTop
      (𝓝 (W2.piPM P.limR m)) := by
  have hP : ∀ n, IsProbabilityMeasure (P.PJ (ι n) (κ n)) := fun n => P.PJ_prob
  have hw := (weakR Z).1
  have hm : ∀ n (j : κ n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.rows q (Sum.inr j) := fun n j => (P.continuous_rows (Sum.inr j)).measurable
  have hex : ∀ n, W2.Exch (P.PJ (ι n) (κ n)) fun q (j : κ n) => P.rows q (Sum.inr j) := fun n => P.exchR
  exact chaos_aux hP _ hm hex Z.hp hw e he

end Chaos

end PopProb

end FrozenCGMT.MSR
