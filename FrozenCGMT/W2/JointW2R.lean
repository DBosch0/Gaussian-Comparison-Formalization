/-
**`thm:obs-w2`(i)–(ii) for the joint empirical law of `(ς_j, ρ_j)`, `R`-rows.** The argument of `W2/JointW2`, with
`seqR_tendsto_joint` in place of `seq_tendsto_joint` and `μ = Law(ς, ρ*)`.
-/
import FrozenCGMT.W2.JointR
import FrozenCGMT.W2.JointW2

open Matrix Finset FrozenCGMT.Gauss MeasureTheory Filter Topology ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Consts)
open W2 (ConvP W2sq)

section JointW2R

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [NormedAddCommGroup ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [BorelSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  {ι κ Λ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, Fintype (Λ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  {N : ℕ → ℕ} {Q : ∀ n, Consts (ι n) (κ n)}
  {F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)} {PL : Measure ΞL} {PR : Measure ΞR}
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

/-- The joint empirical law `n⁻¹Σ_i δ_{(ξ_i, ℓ_i(x₁))}`. -/
noncomputable def empJR (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (n : ℕ)
    (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) : Measure (ΞR × EuclideanSpace ℝ K) :=
  empM (fun i => (ω.1.2 i, rowvR F n ω i))

lemma empJRR_prob (n : ℕ) (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) :
    IsProbabilityMeasure (empJR F n ω) := empM_prob _

lemma integral_empJRR (n : ℕ) (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ))
    {f : ΞR × EuclideanSpace ℝ K → ℝ} (hf : Measurable f) :
    ∫ q, f q ∂(empJR F n ω) = (Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, f (ω.1.2 i, rowvR F n ω i) :=
  integral_empM' _ hf

/-- Bounded Lipschitz test functions of `(ξ, ℓ)`. -/
theorem convP_lipJR (S : SeqHyp F PL PR) (Kg : NNReal) (g : ΞR × EuclideanSpace ℝ K → ℝ) (M : ℝ)
    (hg : LipschitzWith Kg g) (hM : ∀ q, |g q| ≤ M) :
    ConvP (Pn PL PR) (empJR F) (jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR) g := by
  intro t ht
  have hL : ∀ x y y', |g (x, y) - g (x, y')| ≤ (Kg : ℝ) * dist y y' := fun x y y' => by
    have := hg.dist_le_mul (x, y) (x, y')
    rwa [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at this
  refine (seqR_tendsto_joint S hg.continuous.measurable hM hL ht).congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, integral_empJRR n ω hg.continuous.measurable, devJR]

/-- **Law of large numbers for a function of the row inputs**, along the sequence. -/
theorem seq_llnR (S : SeqHyp F PL PR) {Y : ΞR → ℝ} (hY : MemLp Y 2 PR) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => Pn (ι := ι) (κ := κ) (N := N) PL PR n
      {ω | τ ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, Y (ω.1.2 i) -
      ∫ x, Y x ∂PR|}) atTop (𝓝 0) := by
  have hb : ∀ n, Pn (ι := ι) (κ := κ) (N := N) PL PR n {ω | τ ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, Y (ω.1.2 i) - ∫ x, Y x ∂PR|} ≤
      ENNReal.ofReal (variance Y PR / ((Fintype.card (κ n) : ℝ) * τ ^ 2)) := fun n => by
    have e : {ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) |
        τ ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, Y (ω.1.2 i) - ∫ x, Y x ∂PR|} =
        (Set.univ ×ˢ {ξ | τ ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂PR|}) ×ˢ Set.univ := by
      ext ω; simp
    rw [e, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
    exact lln_cheb PR hY hτ
  have hpn : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) atTop atTop := by
    refine (S.hn.atTop_div_const (Q 0).hα).congr fun n => ?_
    rw [(Q n).hnp, ← (S.hQ n).hα]
    field_simp [(Q n).hα.ne']
  have h0 : Tendsto (fun n => ENNReal.ofReal (variance Y PR / ((Fintype.card (κ n) : ℝ) * τ ^ 2)))
      atTop (𝓝 0) := by
    have : Tendsto (fun n => variance Y PR / ((Fintype.card (κ n) : ℝ) * τ ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hpn.atTop_mul_const (by positivity))
    simpa using ENNReal.tendsto_ofReal this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le) hb

lemma integrable_wJR (S : SeqHyp F PL PR) (h4 : Integrable (fun x : ΞR => ‖x‖ ^ 4) PR) :
    Integrable wJ (jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR) := by
  set J := jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR
  have h1 : Integrable (fun q : ΞR × EuclideanSpace ℝ K => ‖q.1‖ ^ 2) J := by
    have := ((memLp_normSq h4).integrable one_le_two)
    rw [← jointLaw_fst FR ((Q 0).α • (F 0).C₀.QL) PR] at this
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable
      measurable_fst.aemeasurable).1 this
  have h2 : Integrable (fun q : ΞR × EuclideanSpace ℝ K => ‖q.2‖ ^ 2) J := by
    have := integrable_sq_of_one_add (integrable_sq_rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR S.hg4R)
    rw [← jointLaw_snd FR ((Q 0).α • (F 0).C₀.QL) PR] at this
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable
      measurable_snd.aemeasurable).1 this
  exact ((integrable_const 1).add h1).add h2

/-- Convergence of the second moments `n⁻¹Σ_i (1 + ‖ξ_i‖² + ‖ℓ_i‖²) → E(1 + ‖ξ‖² + ‖ℓ*‖²)`. -/
theorem convP_wJR (S : SeqHyp F PL PR) (h4 : Integrable (fun x : ΞR => ‖x‖ ^ 4) PR) :
    ConvP (Pn PL PR) (empJR F) (jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR) wJ := by
  intro t ht
  set J := jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR
  have hI : ∫ q, wJ q ∂J = 1 + ∫ x, ‖x‖ ^ 2 ∂PR + ∫ y, ‖y‖ ^ 2 ∂(rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR) := by
    have h1 : ∫ q, ‖q.1‖ ^ 2 ∂J = ∫ x, ‖x‖ ^ 2 ∂PR := by
      rw [← integral_map measurable_fst.aemeasurable (cont_nsq _).aestronglyMeasurable,
        jointLaw_fst]
    have h2 : ∫ q, ‖q.2‖ ^ 2 ∂J = ∫ y, ‖y‖ ^ 2 ∂(rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR) := by
      rw [← integral_map measurable_snd.aemeasurable (cont_nsq _).aestronglyMeasurable,
        jointLaw_snd]
    have hw := integrable_wJR S h4
    have i1 : Integrable (fun q : ΞR × EuclideanSpace ℝ K => ‖q.1‖ ^ 2) J := by
      have := ((memLp_normSq h4).integrable one_le_two)
      rw [← jointLaw_fst FR ((Q 0).α • (F 0).C₀.QL) PR] at this
      exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable
        measurable_fst.aemeasurable).1 this
    have i2 : Integrable (fun q : ΞR × EuclideanSpace ℝ K => ‖q.2‖ ^ 2) J := by
      have := integrable_sq_of_one_add (integrable_sq_rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR S.hg4R)
      rw [← jointLaw_snd FR ((Q 0).α • (F 0).C₀.QL) PR] at this
      exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable
        measurable_snd.aemeasurable).1 this
    have e1 := integral_add (μ := J) (f := fun q : ΞR × EuclideanSpace ℝ K => 1 + ‖q.1‖ ^ 2)
      (g := fun q => ‖q.2‖ ^ 2) ((integrable_const 1).add i1) i2
    have e2 := integral_add (μ := J) (f := fun _ : ΞR × EuclideanSpace ℝ K => (1 : ℝ))
      (g := fun q => ‖q.1‖ ^ 2) (integrable_const 1) i1
    simp only [wJ]
    rw [e1, e2, h1, h2]
    simp
  have hA := seq_llnR S (memLp_normSq h4) (half_pos ht)
  have hB := (seq_rowlawR_weak' S).2.1 (t / 2) (half_pos ht)
  refine W2.tendsto_zero_of_sub (fun n => ?_) hA hB
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  rw [integral_empJRR n ω (continuous_wJ.measurable), hI] at hω
  rw [integral_empM]
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have e : (Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, wJ (ω.1.2 i, rowvR F n ω i) -
      (1 + ∫ x, ‖x‖ ^ 2 ∂PR + ∫ y, ‖y‖ ^ 2 ∂(rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR)) =
      ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, ‖ω.1.2 i‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂PR) +
      ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, ‖rowvR F n ω i‖ ^ 2 -
        ∫ y, ‖y‖ ^ 2 ∂(rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR)) := by
    have hc : (Fintype.card (κ n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [wJ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp
    ring
  rw [e] at hω
  have := abs_add_le ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, ‖ω.1.2 i‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂PR)
    ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, ‖rowvR F n ω i‖ ^ 2 - ∫ y, ‖y‖ ^ 2 ∂(rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR))
  linarith

/-- **`thm:obs-w2`(ii) jointly in `(ξ_i, ℓ_i)`, `L`-rows**: with `μ = Law(ξ, ℓ*)`, `∫ φ dμ̂_n → ∫ φ dμ` in probability for
every bounded measurable `μ`-a.e. continuous `φ`, and, if `E‖ξ‖⁴ < ∞`, for every continuous `φ` with
`|φ(b, a)| ≤ C(1 + ‖b‖² + ‖a‖²)`. -/
theorem seqR_joint_weak (S : SeqHyp F PL PR) :
    (∀ (f : ΞR × EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ q, |f q| ≤ M) →
      (∀ᵐ q ∂(jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR), ContinuousAt f q) →
      ConvP (Pn PL PR) (empJR F) (jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR) f) ∧
    (Integrable (fun x : ΞR => ‖x‖ ^ 4) PR →
      ∀ (f : ΞR × EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C →
      (∀ q, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) →
      ConvP (Pn PL PR) (empJR F) (jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR) f) := by
  have hν : ∀ n ω, IsProbabilityMeasure (empJR F n ω) := fun n ω => empJRR_prob n ω
  have hae : ∀ (f : ΞR × EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ q, |f q| ≤ M) →
      (∀ᵐ q ∂(jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR), ContinuousAt f q) →
      ConvP (Pn PL PR) (empJR F) (jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR) f := fun f M hfm hM hc =>
    W2.convP_aecont hν (convP_lipJR S) hfm hM hc
  refine ⟨hae, fun h4 f C hf hC hfw => ?_⟩
  have hbc : ∀ (g : ΞR × EuclideanSpace ℝ K → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
      ConvP (Pn PL PR) (empJR F) (jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR) g :=
    fun g M hg hM => hae g M hg.measurable hM (ae_of_all _ fun x => hg.continuousAt)
  have hwν : ∀ n ω, Integrable wJ (empJR F n ω) := fun n ω => by
    haveI := hν n ω
    refine Integrable.smul_measure ?_ (by simp)
    exact (integrable_finsetSum_measure).2 fun i _ =>
      integrable_dirac' continuous_wJ.measurable.stronglyMeasurable (by simp)
  exact W2.convP_quad hν hbc continuous_wJ (fun q => by unfold wJ; positivity) (integrable_wJR S h4) hwν
    (convP_wJR S h4) hf hC hfw

/-- **`thm:obs-w2`(ii) in `L¹`, jointly in `(ξ_i, ℓ_i)`**, for bounded `μ`-a.e. continuous `φ`. -/
theorem seqR_joint_L1 (S : SeqHyp F PL PR) {f : ΞR × EuclideanSpace ℝ K → ℝ} (hfm : Measurable f) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ q, |f q| ≤ M) (hc : ∀ᵐ q ∂(jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR), ContinuousAt f q) :
    Tendsto (fun n => ∫ ω, |∫ q, f q ∂(empJR F n ω) - ∫ q, f q ∂(jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR)|
      ∂(Pn PL PR n)) atTop (𝓝 0) := by
  have hmeas : ∀ n, Measurable fun ω => ∫ q, f q ∂(empJR F n ω) := fun n => by
    have e : (fun ω => ∫ q, f q ∂(empJR F n ω)) = fun ω =>
        (Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, f (ω.1.2 i, rowvR F n ω i) :=
      funext fun ω => integral_empJRR n ω hfm
    rw [e]
    have hr : ∀ i, Measurable fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) => rowvR F n ω i :=
      fun i => ((rowL (Sum.inr i)).continuous.comp ((F n).continuous_X.comp
        (continuous_fst.prodMk ((continuous_thS 1).comp continuous_snd)))).measurable
    have hx : ∀ i, Measurable fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) => ω.1.2 i :=
      fun i => (measurable_pi_apply i).comp measurable_fst.snd
    exact (Finset.measurable_sum _ fun i _ => hfm.comp ((hx i).prodMk (hr i))).const_mul _
  exact W2.convL1_of_convP (fun n => inferInstance) (fun n ω => empJRR_prob n ω) hfm.aestronglyMeasurable hM0 hM
    (fun _ _ => hfm.aestronglyMeasurable) hmeas ((seqR_joint_weak S).1 f M hfm hM hc)

/-- **`thm:obs-w2`(i) jointly in `(ξ_i, ℓ_i)`, `L`-rows**: for proper `Ξ_L` with `E‖ξ‖⁴ < ∞`,
`W₂(n⁻¹Σ_i δ_{(ξ_i, ℓ_i(x₁))}, Law(ξ, ℓ*)) → 0` in probability (sup-norm metric on `Ξ_L × ℝ^k`). -/
theorem seqR_joint_w2 [ProperSpace ΞR] (S : SeqHyp F PL PR) (h4 : Integrable (fun x : ΞR => ‖x‖ ^ 4) PR)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => Pn PL PR n {ω | ENNReal.ofReal ε ≤ W2sq (empJR F n ω) (jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR)})
      atTop (𝓝 0) := by
  have hν : ∀ n ω, IsProbabilityMeasure (empJR F n ω) := fun n ω => empJRR_prob n ω
  have hsq : ∀ q : ΞR × EuclideanSpace ℝ K, ‖q‖ ^ 2 ≤ ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := fun q => by
    rw [Prod.norm_def]
    rcases le_total ‖q.1‖ ‖q.2‖ with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg ‖q.1‖]
    · rw [max_eq_left h]; nlinarith [sq_nonneg ‖q.2‖]
  have hsqm : Measurable fun q : ΞR × EuclideanSpace ℝ K => ‖q‖ ^ 2 := (cont_nsq _).measurable
  refine W2.w2_of_convP hν (fun n ω => ?_) ?_ (fun f hf hb => (seqR_joint_weak S).2 h4 f 1 hf zero_le_one
    fun q => by rw [one_mul]; exact (hb q).trans (by linarith [hsq q])) ε hε
  · have := hν n ω
    refine Integrable.smul_measure ?_ (by simp)
    exact (integrable_finsetSum_measure).2 fun i _ =>
      integrable_dirac' hsqm.stronglyMeasurable (by simp)
  · exact (integrable_wJR S h4).mono' hsqm.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; unfold wJ; linarith [hsq q])

end JointW2R

end FrozenCGMT.Bridge
