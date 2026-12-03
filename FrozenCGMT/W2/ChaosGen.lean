/-
**`cor:chaos` for general test functions.**

For exchangeable rows whose empirical law converges in probability on bounded continuous functions, the joint law of
any fixed `m` rows converges weakly to `μ^{⊗m}` (`chaos_weak`), so `E Φ(Y_{e_1}, …, Y_{e_m}) → ∫ Φ dμ^{⊗m}` for every
bounded measurable `Φ` continuous `μ^{⊗m}`-a.e. (`chaos_aecont`). The proof: the characteristic function of the
tuple is `E Π_j exp(i⟨t_j, Y_{e_j}⟩)`, a product of bounded complex functions, which converges by the product case
(`chaosC`, from `chaos` by expanding real and imaginary parts), and Lévy's continuity theorem
(`ProbabilityMeasure.tendsto_of_tendsto_charFun`) gives weak convergence. The a.e.-continuous case is the
portmanteau step `convP_aecont` applied to deterministic measures.
-/
import FrozenCGMT.W2.Exch
import Mathlib.MeasureTheory.Measure.LevyConvergence

open MeasureTheory Filter Topology Finset Complex WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FrozenCGMT.W2

/-- `Π_j c_j = Σ_A i^{|A|} Π_j (Im c_j if j ∈ A, else Re c_j)`. -/
lemma prod_reIm {m : ℕ} (c : Fin m → ℂ) :
    ∏ j, c j = ∑ A ∈ (univ : Finset (Fin m)).powerset,
      I ^ A.card * ((∏ j, (if j ∈ A then (c j).im else (c j).re) : ℝ) : ℂ) := by
  have e : ∀ j, c j = ((c j).im : ℂ) * I + (c j).re := fun j => by
    rw [add_comm]; exact (re_add_im (c j)).symm
  rw [show (∏ j, c j) = ∏ j, (((c j).im : ℂ) * I + (c j).re) from prod_congr rfl fun j _ => e j, prod_add]
  refine sum_congr rfl fun A _ => ?_
  rw [prod_ite, ofReal_mul, ofReal_prod, ofReal_prod, prod_mul_distrib, prod_const]
  have h1 : univ.filter (fun j => j ∈ A) = A := by ext; simp
  have h2 : univ.filter (fun j => j ∉ A) = univ \ A := by ext; simp
  rw [h1, h2]
  ring

/-- The real factor selected by `A`: `Im f_j` for `j ∈ A`, `Re f_j` otherwise. -/
noncomputable def phiA {S : Type*} {m : ℕ} (A : Finset (Fin m)) (f : Fin m → S → ℂ) (j : Fin m) (x : S) : ℝ :=
  if j ∈ A then (f j x).im else (f j x).re

lemma prod_phiA {S : Type*} {m : ℕ} (f : Fin m → S → ℂ) (y : Fin m → S) :
    ∏ j, f j (y j) = ∑ A ∈ (univ : Finset (Fin m)).powerset,
      I ^ A.card * ((∏ j, phiA A f j (y j) : ℝ) : ℂ) :=
  prod_reIm fun j => f j (y j)

lemma phiA_mem {S : Type*} {m : ℕ} {A : Finset (Fin m)} {f : Fin m → S → ℂ} {j : Fin m} (h : j ∈ A) :
    phiA A f j = fun x => (f j x).im := funext fun x => if_pos h

lemma phiA_nmem {S : Type*} {m : ℕ} {A : Finset (Fin m)} {f : Fin m → S → ℂ} {j : Fin m} (h : j ∉ A) :
    phiA A f j = fun x => (f j x).re := funext fun x => if_neg h

section Chaos

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  [MeasurableSingletonClass S]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]

/-- **Product chaos for complex test functions.** -/
theorem chaosC (hP : ∀ n, IsProbabilityMeasure (P n)) (Y : ∀ n, Ω n → ι n → S)
    (hY : ∀ n i, Measurable fun ω => Y n ω i) (hex : ∀ n, Exch (P n) (Y n))
    (hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop)
    {μ : Measure S} [IsProbabilityMeasure μ] {m : ℕ} (f : Fin m → S → ℂ) (hf : ∀ j, Measurable (f j))
    {M : ℝ} (hM : ∀ j x, ‖f j x‖ ≤ M)
    (hre : ∀ j, ConvP P (fun n ω => Bridge.empM (Y n ω)) μ (fun x => (f j x).re))
    (him : ∀ j, ConvP P (fun n ω => Bridge.empM (Y n ω)) μ (fun x => (f j x).im))
    (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => ∫ ω, ∏ j, f j (Y n ω (e n j)) ∂(P n)) atTop (𝓝 (∏ j, ∫ x, f j x ∂μ)) := by
  have hφm : ∀ A j, Measurable (phiA A f j) := fun A j => by
    by_cases h : j ∈ A
    · rw [phiA_mem h]; exact Complex.measurable_im.comp (hf j)
    · rw [phiA_nmem h]; exact Complex.measurable_re.comp (hf j)
  have hφM : ∀ A j x, |phiA A f j x| ≤ M := fun A j x => by
    by_cases h : j ∈ A
    · rw [phiA_mem h]; exact (abs_im_le_norm _).trans (hM j x)
    · rw [phiA_nmem h]; exact (abs_re_le_norm _).trans (hM j x)
  have hφc : ∀ A j, ConvP P (fun n ω => Bridge.empM (Y n ω)) μ (phiA A f j) := fun A j => by
    by_cases h : j ∈ A
    · rw [phiA_mem h]; exact him j
    · rw [phiA_nmem h]; exact hre j
  have hT : ∀ A, Tendsto (fun n => ∫ ω, ∏ j, phiA A f j (Y n ω (e n j)) ∂(P n)) atTop
      (𝓝 (∏ j, ∫ x, phiA A f j x ∂μ)) := fun A =>
    chaos hP Y hY hex hn (fun j => phiA A f j) (fun j => hφm A j) (fun j x => hφM A j x) (fun j => hφc A j) e he
  have hTi : ∀ n A, Integrable (fun ω => ∏ j, phiA A f j (Y n ω (e n j))) (P n) := fun n A => by
    haveI := hP n
    exact (integrable_const (M ^ m)).mono' (Finset.measurable_prod _ fun j _ =>
      (hφm A j).comp (hY n (e n j))).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_prod_le _ fun j => hφM A j _)
  have hlhs : ∀ n, ∫ ω, ∏ j, f j (Y n ω (e n j)) ∂(P n) =
      ∑ A ∈ (univ : Finset (Fin m)).powerset, I ^ A.card *
        ((∫ ω, ∏ j, phiA A f j (Y n ω (e n j)) ∂(P n) : ℝ) : ℂ) := fun n => by
    have hpt : ∀ ω, ∏ j, f j (Y n ω (e n j)) = ∑ A ∈ (univ : Finset (Fin m)).powerset,
        I ^ A.card * ((∏ j, phiA A f j (Y n ω (e n j)) : ℝ) : ℂ) := fun ω => prod_phiA f (fun j => Y n ω (e n j))
    have hi : ∀ A ∈ (univ : Finset (Fin m)).powerset, Integrable (fun ω => I ^ A.card *
        ((∏ j, phiA A f j (Y n ω (e n j)) : ℝ) : ℂ)) (P n) := fun A _ =>
      ((hTi n A).ofReal (𝕜 := ℂ)).const_mul _
    rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ hi]
    refine sum_congr rfl fun A _ => ?_
    rw [integral_const_mul, integral_complex_ofReal]
  have hfi : ∀ j, Integrable (f j) μ := fun j =>
    (integrable_const M).mono' (hf j).aestronglyMeasurable (ae_of_all _ fun x => hM j x)
  have hrhs : ∏ j, ∫ x, f j x ∂μ = ∑ A ∈ (univ : Finset (Fin m)).powerset, I ^ A.card *
      ((∏ j, ∫ x, phiA A f j x ∂μ : ℝ) : ℂ) := by
    rw [prod_reIm]
    refine sum_congr rfl fun A _ => ?_
    congr 2
    refine Complex.ofReal_injective ?_
    congr 1
    refine prod_congr rfl fun j _ => ?_
    by_cases h : j ∈ A
    · rw [phiA_mem h, if_pos h]; exact (integral_im (hfi j)).symm
    · rw [phiA_nmem h, if_neg h]; exact (integral_re (hfi j)).symm
  rw [hrhs]
  refine Tendsto.congr (fun n => (hlhs n).symm) ?_
  exact tendsto_finsetSum _ fun A _ => ((Complex.continuous_ofReal.tendsto _).comp (hT A)).const_mul _

end Chaos

/-! ### Deterministic measures in the `ConvP` framework -/

section Const

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {ν : ℕ → Measure S} {μ : Measure S} {f : S → ℝ}

lemma convP_const (h : Tendsto (fun n => ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ))) :
    ConvP P (fun n _ => ν n) μ f := by
  intro t ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h t ht
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
  have : {ω : Ω n | t ≤ |∫ x, f x ∂(ν n) - ∫ x, f x ∂μ|} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have := hN n hn
    rwa [Real.dist_eq] at this
  rw [this, measure_empty]

lemma tendsto_of_convP_const (hP : ∀ n, IsProbabilityMeasure (P n)) (h : ConvP P (fun n _ => ν n) μ f) :
    Tendsto (fun n => ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 (h ε hε)).2 1 one_pos)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  by_contra hc
  rw [not_lt] at hc
  have : {ω : Ω n | ε ≤ |∫ x, f x ∂(ν n) - ∫ x, f x ∂μ|} = Set.univ := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact hc
  have h1 := hN n hn
  rw [this, measure_univ] at h1
  exact lt_irrefl _ h1

end Const

/-! ### Lévy's continuity theorem: weak convergence of the joint law of `m` rows -/

section Levy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E]

local notation "EK" => E

/-- `x ↦ exp(i⟨x, s⟩)`. -/
noncomputable def fexp (s : EK) (x : EK) : ℂ := Complex.exp ((inner ℝ x s : ℝ) * I)

lemma continuous_fexp (s : EK) : Continuous (fexp s) := by
  unfold fexp; fun_prop

lemma norm_fexp (s x : EK) : ‖fexp s x‖ = 1 := by
  unfold fexp; exact Complex.norm_exp_ofReal_mul_I _

/-- The joint law of `m` rows, as a measure on `(ℝ^k)^m` with the Euclidean structure. -/
noncomputable def tupLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ} (y : Ω → Fin m → EK) :
    Measure (PiLp 2 fun _ : Fin m => EK) :=
  P.map fun ω => toLp 2 (y ω)

/-- `μ^{⊗m}` on `(ℝ^k)^m`. -/
noncomputable def piLaw (μ : Measure EK) (m : ℕ) : Measure (PiLp 2 fun _ : Fin m => EK) :=
  (Measure.pi fun _ : Fin m => μ).map (toLp 2)

lemma measurable_toLp' {m : ℕ} : Measurable (toLp 2 : (Fin m → EK) → PiLp 2 fun _ : Fin m => EK) :=
  WithLp.measurable_toLp 2 _

/-- The characteristic function of a tuple is the expectation of a product. -/
lemma charFun_tupLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ} {y : Ω → Fin m → EK}
    (hy : Measurable y) (t : PiLp 2 fun _ : Fin m => EK) :
    charFun (tupLaw P y) t = ∫ ω, ∏ j, fexp (t j) (y ω j) ∂P := by
  have hm : Measurable fun ω => (toLp 2 (y ω) : PiLp 2 fun _ : Fin m => EK) := measurable_toLp'.comp hy
  rw [tupLaw, charFun_apply, integral_map hm.aemeasurable
    (by fun_prop : Continuous fun x : PiLp 2 (fun _ : Fin m => EK) =>
      Complex.exp ((inner ℝ x t : ℝ) * I)).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [PiLp.inner_apply, PiLp.toLp_apply, fexp]
  push_cast
  rw [Finset.sum_mul, Complex.exp_sum]

lemma charFun_piLaw (μ : Measure EK) [IsProbabilityMeasure μ] {m : ℕ} (t : PiLp 2 fun _ : Fin m => EK) :
    charFun (piLaw μ m) t = ∏ j, ∫ x, fexp (t j) x ∂μ := by
  have e : piLaw μ m = tupLaw (Measure.pi fun _ : Fin m => μ) (fun v => v) := rfl
  rw [e, charFun_tupLaw (y := fun v => v) _ measurable_id]
  exact integral_fintype_prod_eq_prod (fun j => fexp (t j))

/-- `tupLaw` as a probability measure. -/
noncomputable def tupPM {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {m : ℕ}
    (y : Ω → Fin m → EK) : ProbabilityMeasure (PiLp 2 fun _ : Fin m => EK) :=
  ⟨tupLaw P y, by unfold tupLaw; infer_instance⟩

/-- `piLaw` as a probability measure. -/
noncomputable def piPM (μ : Measure EK) [IsProbabilityMeasure μ] (m : ℕ) :
    ProbabilityMeasure (PiLp 2 fun _ : Fin m => EK) :=
  ⟨piLaw μ m, by unfold piLaw; infer_instance⟩

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]

/-- **The joint law of `m` fixed rows converges weakly to `μ^{⊗m}`** (`cor:chaos`). -/
theorem chaos_weak (hP : ∀ n, IsProbabilityMeasure (P n)) (Y : ∀ n, Ω n → ι n → EK)
    (hY : ∀ n i, Measurable fun ω => Y n ω i) (hex : ∀ n, Exch (P n) (Y n))
    (hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop)
    {μ : Measure EK} [IsProbabilityMeasure μ]
    (hbc : ∀ (g : EK → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
      ConvP P (fun n ω => Bridge.empM (Y n ω)) μ g)
    {m : ℕ} (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n)) :
    [∀ n, IsProbabilityMeasure (P n)] →
    Tendsto (fun n => tupPM (P n) (fun ω j => Y n ω (e n j))) atTop (𝓝 (piPM μ m)) := by
  intro _
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [tupPM, piPM, ProbabilityMeasure.coe_mk]
  rw [charFun_piLaw]
  simp_rw [charFun_tupLaw _ (measurable_pi_iff.2 fun j => hY _ (e _ j))]
  refine chaosC hP Y hY hex hn (fun j => fexp (t j)) (fun j => (continuous_fexp _).measurable)
    (fun j x => (norm_fexp _ _).le) (fun j => ?_) (fun j => ?_) e he
  · exact hbc _ 1 (Complex.continuous_re.comp (continuous_fexp _))
      fun x => (abs_re_le_norm _).trans (norm_fexp _ _).le
  · exact hbc _ 1 (Complex.continuous_im.comp (continuous_fexp _))
      fun x => (abs_im_le_norm _).trans (norm_fexp _ _).le

/-- **`cor:chaos` for bounded test functions, continuous `μ^{⊗m}`-a.e.** -/
theorem chaos_aecont (hP : ∀ n, IsProbabilityMeasure (P n)) (Y : ∀ n, Ω n → ι n → EK)
    (hY : ∀ n i, Measurable fun ω => Y n ω i) (hex : ∀ n, Exch (P n) (Y n))
    (hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop)
    {μ : Measure EK} [IsProbabilityMeasure μ]
    (hbc : ∀ (g : EK → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
      ConvP P (fun n ω => Bridge.empM (Y n ω)) μ g)
    {m : ℕ} (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n))
    (Φ : (PiLp 2 fun _ : Fin m => EK) → ℝ) (hΦm : Measurable Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M)
    (hc : ∀ᵐ x ∂(piLaw μ m), ContinuousAt Φ x) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 fun j => Y n ω (e n j)) ∂(P n)) atTop (𝓝 (∫ x, Φ x ∂(piLaw μ m))) := by
  haveI : ∀ n, IsProbabilityMeasure (P n) := hP
  have hw := chaos_weak hP Y hY hex hn hbc e he
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hw
  have hym : ∀ n, Measurable fun ω => (toLp 2 fun j => Y n ω (e n j) : PiLp 2 fun _ : Fin m => EK) :=
    fun n => measurable_toLp'.comp (measurable_pi_iff.2 fun j => hY n (e n j))
  have hint : ∀ n, ∫ ω, Φ (toLp 2 fun j => Y n ω (e n j)) ∂(P n) =
      ∫ x, Φ x ∂(tupLaw (P n) fun ω j => Y n ω (e n j)) := fun n => by
    rw [tupLaw, integral_map (hym n).aemeasurable hΦm.aestronglyMeasurable]
  simp_rw [hint]
  haveI : IsProbabilityMeasure (piLaw μ m) := (piPM μ m).2
  refine tendsto_of_convP_const (P := P) hP ?_
  refine convP_aecont (fun n ω => (tupPM (P n) fun ω j => Y n ω (e n j)).2)
    (fun Kl g M' hg hM' => convP_const ?_) hΦm hM hc
  have := hw (BoundedContinuousFunction.ofNormedAddCommGroup g hg.continuous M'
    fun x => by rw [Real.norm_eq_abs]; exact hM' x)
  simpa [tupPM, piPM] using this

end Levy

end FrozenCGMT.W2

/-! ### The model: `cor:chaos` along the sequence for general test functions -/

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Consts)
open W2 (piLaw tupPM piPM)

section SeqGen

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [BorelSpace ΞL] [BorelSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  {ι κ Λ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, Fintype (Λ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  {N : ℕ → ℕ} {Q : ∀ n, Consts (ι n) (κ n)}
  {F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)} {PL : Measure ΞL} {PR : Measure ΞR}
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

/-- **`cor:chaos`, `L`-rows**: for fixed `m` and injective `e_n`, the law of `(ℓ_{e_n 1}(x₁), …, ℓ_{e_n m}(x₁))`
converges weakly to `Law(ℓ*)^{⊗m}`. -/
theorem seq_chaos_weak (S : SeqHyp F PL PR) {m : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => tupPM (Pn PL PR n) (fun ω j => rowv F n ω (e n j))) atTop
      (𝓝 (piPM (rowLaw FL (F 0).C₀.QR PL) m)) :=
  W2.chaos_weak (fun n => inferInstance) (rowv F) (fun n i => measurable_rowv n i) seq_exch_L S.hn
    (fun g M hg hM => (seq_rowlaw_weak' S).1 g M hg hM) e he

/-- **`cor:chaos`, `L`-rows, bounded test functions continuous `Law(ℓ*)^{⊗m}`-a.e.**:
`E Φ(ℓ_{e_n 1}(x₁), …, ℓ_{e_n m}(x₁)) → E Φ(ℓ*^{(1)}, …, ℓ*^{(m)})` with i.i.d. copies on the right. -/
theorem seq_chaos_aecont (S : SeqHyp F PL PR) {m : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) (Φ : (PiLp 2 fun _ : Fin m => EuclideanSpace ℝ K) → ℝ)
    (hΦm : Measurable Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M)
    (hc : ∀ᵐ x ∂(piLaw (rowLaw FL (F 0).C₀.QR PL) m), ContinuousAt Φ x) :
    Tendsto (fun n => ∫ ω, Φ (WithLp.toLp 2 fun j => rowv F n ω (e n j)) ∂(Pn PL PR n)) atTop
      (𝓝 (∫ x, Φ x ∂(piLaw (rowLaw FL (F 0).C₀.QR PL) m))) :=
  W2.chaos_aecont (fun n => inferInstance) (rowv F) (fun n i => measurable_rowv n i) seq_exch_L S.hn
    (fun g M hg hM => (seq_rowlaw_weak' S).1 g M hg hM) e he Φ hΦm hM hc

/-- **`cor:chaos`, `R`-rows**: weak convergence to `Law(ρ*)^{⊗m}`. -/
theorem seq_chaosR_weak (S : SeqHyp F PL PR) {m : ℕ} (e : ∀ n, Fin m → κ n)
    (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => tupPM (Pn PL PR n) (fun ω j => rowvR F n ω (e n j))) atTop
      (𝓝 (piPM (rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR) m)) :=
  W2.chaos_weak (fun n => inferInstance) (rowvR F) (fun n j => measurable_rowvR n j) seq_exch_R S.hp
    (fun g M hg hM => (seq_rowlawR_weak' S).1 g M hg hM) e he

/-- **`cor:chaos`, `R`-rows, bounded test functions continuous `Law(ρ*)^{⊗m}`-a.e.** -/
theorem seq_chaosR_aecont (S : SeqHyp F PL PR) {m : ℕ} (e : ∀ n, Fin m → κ n)
    (he : ∀ n, Function.Injective (e n)) (Φ : (PiLp 2 fun _ : Fin m => EuclideanSpace ℝ K) → ℝ)
    (hΦm : Measurable Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M)
    (hc : ∀ᵐ x ∂(piLaw (rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR) m), ContinuousAt Φ x) :
    Tendsto (fun n => ∫ ω, Φ (WithLp.toLp 2 fun j => rowvR F n ω (e n j)) ∂(Pn PL PR n)) atTop
      (𝓝 (∫ x, Φ x ∂(piLaw (rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR) m))) :=
  W2.chaos_aecont (fun n => inferInstance) (rowvR F) (fun n j => measurable_rowvR n j) seq_exch_R S.hp
    (fun g M hg hM => (seq_rowlawR_weak' S).1 g M hg hM) e he Φ hΦm hM hc

end SeqGen

end FrozenCGMT.Bridge
