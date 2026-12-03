/-
**`thm:obs-w2`(i)–(ii) for the joint empirical law of `(ξ_i, ℓ_i)`, `L`-rows.**

For a normed input space `Ξ_L`, let `μ̂_n = n⁻¹Σ_i δ_{(ξ_i, ℓ_i(x₁))}` on `Ξ_L × ℝ^k` (product metric) and
`μ = Law(ξ, ℓ*)` (`jointLaw`). `seq_tendsto_joint` gives `∫ g dμ̂_n → ∫ g dμ` in probability for every bounded Lipschitz
`g` (`convP_lipJ`). With the portmanteau lemmas this extends to bounded `μ`-a.e. continuous test functions (also in `L¹`).
With the law of large numbers for `‖ξ_i‖²` (`seq_lln`, under `E‖ξ‖⁴ < ∞`) and for `‖ℓ_i‖²` it extends to continuous test
functions with `|φ(b, a)| ≤ C(1 + ‖b‖² + ‖a‖²)` (`seq_joint_weak`). For a proper `Ξ_L` this gives `W₂(μ̂_n, μ) → 0` in
probability (`seq_joint_w2`), with the sup-norm metric on `Ξ_L × ℝ^k`.
-/
import FrozenCGMT.W2.Joint

open Matrix Finset FrozenCGMT.Gauss MeasureTheory Filter Topology ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Consts)
open W2 (ConvP W2sq)

section JointW2

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ΞL ΞR : Type*} [NormedAddCommGroup ΞL] [TopologicalSpace ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [BorelSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  {ι κ Λ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, Fintype (Λ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  {N : ℕ → ℕ} {Q : ∀ n, Consts (ι n) (κ n)}
  {F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)} {PL : Measure ΞL} {PR : Measure ΞR}
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

/-- The joint empirical law `n⁻¹Σ_i δ_{(ξ_i, ℓ_i(x₁))}`. -/
noncomputable def empJ (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (n : ℕ)
    (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) : Measure (ΞL × EuclideanSpace ℝ K) :=
  empM (fun i => (ω.1.1 i, rowv F n ω i))

lemma empJ_prob (n : ℕ) (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) :
    IsProbabilityMeasure (empJ F n ω) := empM_prob _

lemma integral_empJ (n : ℕ) (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ))
    {f : ΞL × EuclideanSpace ℝ K → ℝ} (hf : Measurable f) :
    ∫ q, f q ∂(empJ F n ω) = (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, f (ω.1.1 i, rowv F n ω i) :=
  integral_empM' _ hf

/-- Bounded Lipschitz test functions of `(ξ, ℓ)`. -/
theorem convP_lipJ (S : SeqHyp F PL PR) (Kg : NNReal) (g : ΞL × EuclideanSpace ℝ K → ℝ) (M : ℝ)
    (hg : LipschitzWith Kg g) (hM : ∀ q, |g q| ≤ M) :
    ConvP (Pn PL PR) (empJ F) (jointLaw FL (F 0).C₀.QR PL) g := by
  intro t ht
  have hL : ∀ x y y', |g (x, y) - g (x, y')| ≤ (Kg : ℝ) * dist y y' := fun x y y' => by
    have := hg.dist_le_mul (x, y) (x, y')
    rwa [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at this
  refine (seq_tendsto_joint S hg.continuous.measurable hM hL ht).congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, integral_empJ n ω hg.continuous.measurable, devJ]

lemma jointLaw_fst (G : RowSide ΞL K) (Sg : Matrix K K ℝ) (P : Measure ΞL) [IsProbabilityMeasure P] :
    (jointLaw G Sg P).map Prod.fst = P := by
  rw [jointLaw, Measure.map_map measurable_fst (measurable_jsol G)]
  exact (Measure.map_fst_prod).trans (by simp)

lemma jointLaw_snd (G : RowSide ΞL K) (Sg : Matrix K K ℝ) (P : Measure ΞL) [IsProbabilityMeasure P] :
    (jointLaw G Sg P).map Prod.snd = rowLaw G Sg P := by
  rw [jointLaw, Measure.map_map measurable_snd (measurable_jsol G)]
  rfl

lemma cont_nsq (E : Type*) [NormedAddCommGroup E] : Continuous fun x : E => ‖x‖ ^ 2 := by fun_prop

/-- **Law of large numbers for a function of the row inputs**, along the sequence. -/
theorem seq_lln (S : SeqHyp F PL PR) {Y : ΞL → ℝ} (hY : MemLp Y 2 PL) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => Pn (ι := ι) (κ := κ) (N := N) PL PR n
      {ω | τ ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (ω.1.1 i) -
      ∫ x, Y x ∂PL|}) atTop (𝓝 0) := by
  have hb : ∀ n, Pn (ι := ι) (κ := κ) (N := N) PL PR n {ω | τ ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (ω.1.1 i) - ∫ x, Y x ∂PL|} ≤
      ENNReal.ofReal (variance Y PL / ((Fintype.card (ι n) : ℝ) * τ ^ 2)) := fun n => by
    have e : {ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) |
        τ ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (ω.1.1 i) - ∫ x, Y x ∂PL|} =
        ({ξ | τ ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂PL|} ×ˢ Set.univ) ×ˢ Set.univ := by
      ext ω; simp
    rw [e, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one]
    exact lln_cheb PL hY hτ
  have h0 : Tendsto (fun n => ENNReal.ofReal (variance Y PL / ((Fintype.card (ι n) : ℝ) * τ ^ 2)))
      atTop (𝓝 0) := by
    have : Tendsto (fun n => variance Y PL / ((Fintype.card (ι n) : ℝ) * τ ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (S.hn.atTop_mul_const (by positivity))
    simpa using ENNReal.tendsto_ofReal this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le) hb

lemma memLp_normSq {P : Measure ΞL} (h4 : Integrable (fun x : ΞL => ‖x‖ ^ 4) P) :
    MemLp (fun x : ΞL => ‖x‖ ^ 2) 2 P := by
  refine (memLp_two_iff_integrable_sq (cont_nsq _).aestronglyMeasurable).2 ?_
  refine h4.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only; ring

/-- The weight `w(b, a) = 1 + ‖b‖² + ‖a‖²`. -/
noncomputable def wJ (q : ΞL × EuclideanSpace ℝ K) : ℝ := 1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2

lemma continuous_wJ : Continuous (wJ (ΞL := ΞL) (K := K)) := by unfold wJ; fun_prop

lemma integrable_wJ (S : SeqHyp F PL PR) (h4 : Integrable (fun x : ΞL => ‖x‖ ^ 4) PL) :
    Integrable wJ (jointLaw FL (F 0).C₀.QR PL) := by
  set J := jointLaw FL (F 0).C₀.QR PL
  have h1 : Integrable (fun q : ΞL × EuclideanSpace ℝ K => ‖q.1‖ ^ 2) J := by
    have := ((memLp_normSq h4).integrable one_le_two)
    rw [← jointLaw_fst FL (F 0).C₀.QR PL] at this
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable
      measurable_fst.aemeasurable).1 this
  have h2 : Integrable (fun q : ΞL × EuclideanSpace ℝ K => ‖q.2‖ ^ 2) J := by
    have := integrable_sq_of_one_add (integrable_sq_rowLaw FL (F 0).C₀.QR PL S.hg4L)
    rw [← jointLaw_snd FL (F 0).C₀.QR PL] at this
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable
      measurable_snd.aemeasurable).1 this
  exact ((integrable_const 1).add h1).add h2

/-- Convergence of the second moments `n⁻¹Σ_i (1 + ‖ξ_i‖² + ‖ℓ_i‖²) → E(1 + ‖ξ‖² + ‖ℓ*‖²)`. -/
theorem convP_wJ (S : SeqHyp F PL PR) (h4 : Integrable (fun x : ΞL => ‖x‖ ^ 4) PL) :
    ConvP (Pn PL PR) (empJ F) (jointLaw FL (F 0).C₀.QR PL) wJ := by
  intro t ht
  set J := jointLaw FL (F 0).C₀.QR PL
  have hI : ∫ q, wJ q ∂J = 1 + ∫ x, ‖x‖ ^ 2 ∂PL + ∫ y, ‖y‖ ^ 2 ∂(rowLaw FL (F 0).C₀.QR PL) := by
    have h1 : ∫ q, ‖q.1‖ ^ 2 ∂J = ∫ x, ‖x‖ ^ 2 ∂PL := by
      rw [← integral_map measurable_fst.aemeasurable (cont_nsq _).aestronglyMeasurable,
        jointLaw_fst]
    have h2 : ∫ q, ‖q.2‖ ^ 2 ∂J = ∫ y, ‖y‖ ^ 2 ∂(rowLaw FL (F 0).C₀.QR PL) := by
      rw [← integral_map measurable_snd.aemeasurable (cont_nsq _).aestronglyMeasurable,
        jointLaw_snd]
    have hw := integrable_wJ S h4
    have i1 : Integrable (fun q : ΞL × EuclideanSpace ℝ K => ‖q.1‖ ^ 2) J := by
      have := ((memLp_normSq h4).integrable one_le_two)
      rw [← jointLaw_fst FL (F 0).C₀.QR PL] at this
      exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable
        measurable_fst.aemeasurable).1 this
    have i2 : Integrable (fun q : ΞL × EuclideanSpace ℝ K => ‖q.2‖ ^ 2) J := by
      have := integrable_sq_of_one_add (integrable_sq_rowLaw FL (F 0).C₀.QR PL S.hg4L)
      rw [← jointLaw_snd FL (F 0).C₀.QR PL] at this
      exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable
        measurable_snd.aemeasurable).1 this
    have e1 := integral_add (μ := J) (f := fun q : ΞL × EuclideanSpace ℝ K => 1 + ‖q.1‖ ^ 2)
      (g := fun q => ‖q.2‖ ^ 2) ((integrable_const 1).add i1) i2
    have e2 := integral_add (μ := J) (f := fun _ : ΞL × EuclideanSpace ℝ K => (1 : ℝ))
      (g := fun q => ‖q.1‖ ^ 2) (integrable_const 1) i1
    simp only [wJ]
    rw [e1, e2, h1, h2]
    simp
  have hA := seq_lln S (memLp_normSq h4) (half_pos ht)
  have hB := (seq_rowlaw_weak' S).2.1 (t / 2) (half_pos ht)
  refine W2.tendsto_zero_of_sub (fun n => ?_) hA hB
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  rw [integral_empJ n ω (continuous_wJ.measurable), hI] at hω
  rw [integral_empM]
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have e : (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, wJ (ω.1.1 i, rowv F n ω i) -
      (1 + ∫ x, ‖x‖ ^ 2 ∂PL + ∫ y, ‖y‖ ^ 2 ∂(rowLaw FL (F 0).C₀.QR PL)) =
      ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖ω.1.1 i‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂PL) +
      ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖rowv F n ω i‖ ^ 2 -
        ∫ y, ‖y‖ ^ 2 ∂(rowLaw FL (F 0).C₀.QR PL)) := by
    have hc : (Fintype.card (ι n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [wJ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp
    ring
  rw [e] at hω
  have := abs_add_le ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖ω.1.1 i‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂PL)
    ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖rowv F n ω i‖ ^ 2 - ∫ y, ‖y‖ ^ 2 ∂(rowLaw FL (F 0).C₀.QR PL))
  linarith

/-- **`thm:obs-w2`(ii) jointly in `(ξ_i, ℓ_i)`, `L`-rows**: with `μ = Law(ξ, ℓ*)`, `∫ φ dμ̂_n → ∫ φ dμ` in probability for
every bounded measurable `μ`-a.e. continuous `φ`, and, if `E‖ξ‖⁴ < ∞`, for every continuous `φ` with
`|φ(b, a)| ≤ C(1 + ‖b‖² + ‖a‖²)`. -/
theorem seq_joint_weak (S : SeqHyp F PL PR) :
    (∀ (f : ΞL × EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ q, |f q| ≤ M) →
      (∀ᵐ q ∂(jointLaw FL (F 0).C₀.QR PL), ContinuousAt f q) →
      ConvP (Pn PL PR) (empJ F) (jointLaw FL (F 0).C₀.QR PL) f) ∧
    (Integrable (fun x : ΞL => ‖x‖ ^ 4) PL →
      ∀ (f : ΞL × EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C →
      (∀ q, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) →
      ConvP (Pn PL PR) (empJ F) (jointLaw FL (F 0).C₀.QR PL) f) := by
  have hν : ∀ n ω, IsProbabilityMeasure (empJ F n ω) := fun n ω => empJ_prob n ω
  have hae : ∀ (f : ΞL × EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ q, |f q| ≤ M) →
      (∀ᵐ q ∂(jointLaw FL (F 0).C₀.QR PL), ContinuousAt f q) →
      ConvP (Pn PL PR) (empJ F) (jointLaw FL (F 0).C₀.QR PL) f := fun f M hfm hM hc =>
    W2.convP_aecont hν (convP_lipJ S) hfm hM hc
  refine ⟨hae, fun h4 f C hf hC hfw => ?_⟩
  have hbc : ∀ (g : ΞL × EuclideanSpace ℝ K → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
      ConvP (Pn PL PR) (empJ F) (jointLaw FL (F 0).C₀.QR PL) g :=
    fun g M hg hM => hae g M hg.measurable hM (ae_of_all _ fun x => hg.continuousAt)
  have hwν : ∀ n ω, Integrable wJ (empJ F n ω) := fun n ω => by
    haveI := hν n ω
    refine Integrable.smul_measure ?_ (by simp)
    exact (integrable_finsetSum_measure).2 fun i _ =>
      integrable_dirac' continuous_wJ.measurable.stronglyMeasurable (by simp)
  exact W2.convP_quad hν hbc continuous_wJ (fun q => by unfold wJ; positivity) (integrable_wJ S h4) hwν
    (convP_wJ S h4) hf hC hfw

/-- **`thm:obs-w2`(ii) in `L¹`, jointly in `(ξ_i, ℓ_i)`**, for bounded `μ`-a.e. continuous `φ`. -/
theorem seq_joint_L1 (S : SeqHyp F PL PR) {f : ΞL × EuclideanSpace ℝ K → ℝ} (hfm : Measurable f) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ q, |f q| ≤ M) (hc : ∀ᵐ q ∂(jointLaw FL (F 0).C₀.QR PL), ContinuousAt f q) :
    Tendsto (fun n => ∫ ω, |∫ q, f q ∂(empJ F n ω) - ∫ q, f q ∂(jointLaw FL (F 0).C₀.QR PL)|
      ∂(Pn PL PR n)) atTop (𝓝 0) := by
  have hmeas : ∀ n, Measurable fun ω => ∫ q, f q ∂(empJ F n ω) := fun n => by
    have e : (fun ω => ∫ q, f q ∂(empJ F n ω)) = fun ω =>
        (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, f (ω.1.1 i, rowv F n ω i) :=
      funext fun ω => integral_empJ n ω hfm
    rw [e]
    have hr : ∀ i, Measurable fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) => rowv F n ω i :=
      fun i => ((rowL (Sum.inl i)).continuous.comp ((F n).continuous_X.comp
        (continuous_fst.prodMk ((continuous_thS 1).comp continuous_snd)))).measurable
    have hx : ∀ i, Measurable fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) => ω.1.1 i :=
      fun i => (measurable_pi_apply i).comp measurable_fst.fst
    exact (Finset.measurable_sum _ fun i _ => hfm.comp ((hx i).prodMk (hr i))).const_mul _
  exact W2.convL1_of_convP (fun n => inferInstance) (fun n ω => empJ_prob n ω) hfm.aestronglyMeasurable hM0 hM
    (fun _ _ => hfm.aestronglyMeasurable) hmeas ((seq_joint_weak S).1 f M hfm hM hc)

/-- **`thm:obs-w2`(i) jointly in `(ξ_i, ℓ_i)`, `L`-rows**: for proper `Ξ_L` with `E‖ξ‖⁴ < ∞`,
`W₂(n⁻¹Σ_i δ_{(ξ_i, ℓ_i(x₁))}, Law(ξ, ℓ*)) → 0` in probability (sup-norm metric on `Ξ_L × ℝ^k`). -/
theorem seq_joint_w2 [ProperSpace ΞL] (S : SeqHyp F PL PR) (h4 : Integrable (fun x : ΞL => ‖x‖ ^ 4) PL)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => Pn PL PR n {ω | ENNReal.ofReal ε ≤ W2sq (empJ F n ω) (jointLaw FL (F 0).C₀.QR PL)})
      atTop (𝓝 0) := by
  have hν : ∀ n ω, IsProbabilityMeasure (empJ F n ω) := fun n ω => empJ_prob n ω
  have hsq : ∀ q : ΞL × EuclideanSpace ℝ K, ‖q‖ ^ 2 ≤ ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := fun q => by
    rw [Prod.norm_def]
    rcases le_total ‖q.1‖ ‖q.2‖ with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg ‖q.1‖]
    · rw [max_eq_left h]; nlinarith [sq_nonneg ‖q.2‖]
  have hsqm : Measurable fun q : ΞL × EuclideanSpace ℝ K => ‖q‖ ^ 2 := (cont_nsq _).measurable
  refine W2.w2_of_convP hν (fun n ω => ?_) ?_ (fun f hf hb => (seq_joint_weak S).2 h4 f 1 hf zero_le_one
    fun q => by rw [one_mul]; exact (hb q).trans (by linarith [hsq q])) ε hε
  · have := hν n ω
    refine Integrable.smul_measure ?_ (by simp)
    exact (integrable_finsetSum_measure).2 fun i _ =>
      integrable_dirac' hsqm.stronglyMeasurable (by simp)
  · exact (integrable_wJ S h4).mono' hsqm.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; unfold wJ; linarith [hsq q])

end JointW2

end FrozenCGMT.Bridge
