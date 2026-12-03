/-
**The dynamical reading of `cor:chaos`.**

In the dynamical applications a coordinate's trajectory is read off its row: `w_j(·) = π(ρ_j)` for a fixed
continuous (in practice linear) readout `π` (the Galerkin coefficients, or the time steps `(w_{j,0}, …, w_{j,M})`
among the row variables of the MSR action). The reading of `cor:chaos` is:
* the trajectory of a fixed coordinate converges in law to the effective single-coordinate process `π(ρ*)`, and
  any `m` fixed coordinates jointly to `m` independent copies (`chaos_readout`, `seq_traj_weak`,
  `seq_trajR_weak`);
* finitely many coordinates become asymptotically independent: for bounded continuous `ψ_j`,
  `E Π_j ψ_j(π(ρ_{e j})) − Π_j E ψ_j(π(ρ_{e j})) → 0` (`chaos_indep`, `seq_traj_indep`, `seq_trajR_indep`).
These are stated for an arbitrary continuous readout of the rows of the block-definite model. Identifying the rows
with the trajectories of a given dynamics (e.g. the MSR action of gradient descent, `thm:nonconvex`) is part of that
application, not of `cor:chaos`.
-/
import FrozenCGMT.W2.ChaosJoint

open MeasureTheory Filter Topology Finset WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.W2

section Indep

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  [MeasurableSingletonClass S]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]

/-- **Asymptotic independence of finitely many exchangeable rows.** -/
theorem chaos_indep (hP : ∀ n, IsProbabilityMeasure (P n)) (Y : ∀ n, Ω n → ι n → S)
    (hY : ∀ n i, Measurable fun ω => Y n ω i) (hex : ∀ n, Exch (P n) (Y n))
    (hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop)
    {μ : Measure S} [IsProbabilityMeasure μ] {m : ℕ} (φ : Fin m → S → ℝ) (hφ : ∀ j, Measurable (φ j))
    {M : ℝ} (hM : ∀ j x, |φ j x| ≤ M)
    (hconv : ∀ j, ConvP P (fun n ω => Bridge.empM (Y n ω)) μ (φ j))
    (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => ∫ ω, ∏ j, φ j (Y n ω (e n j)) ∂(P n) - ∏ j, ∫ ω, φ j (Y n ω (e n j)) ∂(P n))
      atTop (𝓝 0) := by
  have h1 := chaos hP Y hY hex hn φ hφ hM hconv e he
  have h2 : ∀ j, Tendsto (fun n => ∫ ω, φ j (Y n ω (e n j)) ∂(P n)) atTop (𝓝 (∫ x, φ j x ∂μ)) := fun j => by
    have := chaos hP Y hY hex hn (m := 1) (fun _ => φ j) (fun _ => hφ j) (fun _ x => hM j x)
      (fun _ => hconv j) (fun n _ => e n j) (fun n a b _ => Subsingleton.elim a b)
    simpa using this
  have h3 := tendsto_finsetProd (univ : Finset (Fin m)) fun j _ => h2 j
  simpa using h1.sub h3

end Indep

section Readout

variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [MeasurableSpace T] [FiniteDimensional ℝ T] [BorelSpace T]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]

lemma exch_comp {Ω α S' T' : Type*} [MeasurableSpace Ω] [MeasurableSpace S'] [MeasurableSpace T']
    [Fintype α] {P : Measure Ω} {Y : Ω → α → S'} (hY : Measurable Y) (hex : Exch P Y) {π : S' → T'}
    (hπ : Measurable π) : Exch P (fun ω => π ∘ Y ω) := fun σ => by
  have hc : Measurable fun y : α → S' => π ∘ y := measurable_pi_iff.2 fun i => hπ.comp (measurable_pi_apply i)
  have e1 : (fun ω => (π ∘ Y ω) ∘ σ) = (fun y : α → S' => π ∘ y) ∘ fun ω => Y ω ∘ σ := rfl
  have e2 : (fun ω => π ∘ Y ω) = (fun y : α → S' => π ∘ y) ∘ Y := rfl
  have hYσ : Measurable fun ω => Y ω ∘ σ := measurable_pi_iff.2 fun i => (measurable_pi_apply (σ i)).comp hY
  rw [e1, e2, ← Measure.map_map hc hYσ, ← Measure.map_map hc hY, hex σ]

/-- **Convergence in law of a continuous readout of `m` fixed rows**: the law of `(π(Y_{e 1}), …, π(Y_{e m}))`
converges weakly to `(π_* μ)^{⊗m}`. -/
theorem chaos_readout (hP : ∀ n, IsProbabilityMeasure (P n)) (Y : ∀ n, Ω n → ι n → E)
    (hY : ∀ n i, Measurable fun ω => Y n ω i) (hex : ∀ n, Exch (P n) (Y n))
    (hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop)
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hbc : ∀ (g : E → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
      ConvP P (fun n ω => Bridge.empM (Y n ω)) μ g)
    {π : E → T} (hπ : Continuous π) {m : ℕ} (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n))
    [∀ n, IsProbabilityMeasure (P n)] :
    haveI : IsProbabilityMeasure (μ.map π) := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
    Tendsto (fun n => tupPM (P n) (fun ω j => π (Y n ω (e n j)))) atTop (𝓝 (piPM (μ.map π) m)) := by
  haveI : IsProbabilityMeasure (μ.map π) := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  refine chaos_weak hP (fun n ω i => π (Y n ω i)) (fun n i => hπ.measurable.comp (hY n i))
    (fun n => exch_comp (measurable_pi_iff.2 (hY n)) (hex n) hπ.measurable) hn ?_ e he
  intro g M hg hM t ht
  have h := hbc (g ∘ π) M (hg.comp hπ) (fun x => hM (π x)) t ht
  refine h.congr' (Eventually.of_forall fun n => ?_)
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [Bridge.integral_empM, Bridge.integral_empM, integral_map hπ.aemeasurable hg.aestronglyMeasurable]
  rfl

end Readout

end FrozenCGMT.W2

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Consts)
open W2 (piLaw tupPM piPM ConvP)

section SeqDyn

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
  {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [MeasurableSpace T] [FiniteDimensional ℝ T]
  [BorelSpace T]

/-- **Dynamical reading, `L`-rows**: for a continuous readout `π`, the law of `(π(ℓ_{e_n 1}(x₁)), …,
π(ℓ_{e_n m}(x₁)))` converges weakly to `m` independent copies of `π(ℓ*)`. -/
theorem seq_traj_weak (S : SeqHyp F PL PR) {π : EuclideanSpace ℝ K → T} (hπ : Continuous π) {m : ℕ}
    (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n)) :
    haveI : IsProbabilityMeasure ((rowLaw FL (F 0).C₀.QR PL).map π) :=
      (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
    Tendsto (fun n => tupPM (Pn PL PR n) (fun ω j => π (rowv F n ω (e n j)))) atTop
      (𝓝 (piPM ((rowLaw FL (F 0).C₀.QR PL).map π) m)) :=
  W2.chaos_readout (fun n => inferInstance) (rowv F) (fun n i => measurable_rowv n i) seq_exch_L S.hn
    (fun g M hg hM => (seq_rowlaw_weak' S).1 g M hg hM) hπ e he

/-- **Dynamical reading, `R`-rows** (the single-coordinate trajectories of the dynamical applications): the law
of `(π(ρ_{e_n 1}(x₁)), …, π(ρ_{e_n m}(x₁)))` converges weakly to `m` independent copies of `π(ρ*)`. -/
theorem seq_trajR_weak (S : SeqHyp F PL PR) {π : EuclideanSpace ℝ K → T} (hπ : Continuous π) {m : ℕ}
    (e : ∀ n, Fin m → κ n) (he : ∀ n, Function.Injective (e n)) :
    haveI : IsProbabilityMeasure ((rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR).map π) :=
      (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
    Tendsto (fun n => tupPM (Pn PL PR n) (fun ω j => π (rowvR F n ω (e n j)))) atTop
      (𝓝 (piPM ((rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR).map π) m)) :=
  W2.chaos_readout (fun n => inferInstance) (rowvR F) (fun n j => measurable_rowvR n j) seq_exch_R S.hp
    (fun g M hg hM => (seq_rowlawR_weak' S).1 g M hg hM) hπ e he

/-- **Asymptotic independence, `L`-rows**: for bounded continuous `ψ_j` and a continuous readout `π`,
`E Π_j ψ_j(π(ℓ_{e_n j})) − Π_j E ψ_j(π(ℓ_{e_n j})) → 0`. -/
theorem seq_traj_indep (S : SeqHyp F PL PR) {π : EuclideanSpace ℝ K → T} (hπ : Continuous π) {m : ℕ}
    (ψ : Fin m → T → ℝ) (hψ : ∀ j, Continuous (ψ j)) {M : ℝ} (hM : ∀ j x, |ψ j x| ≤ M)
    (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => ∫ ω, ∏ j, ψ j (π (rowv F n ω (e n j))) ∂(Pn PL PR n) -
      ∏ j, ∫ ω, ψ j (π (rowv F n ω (e n j))) ∂(Pn PL PR n)) atTop (𝓝 0) :=
  W2.chaos_indep (fun n => inferInstance) (rowv F) (fun n i => measurable_rowv n i) seq_exch_L S.hn
    (μ := rowLaw FL (F 0).C₀.QR PL) (fun j x => ψ j (π x)) (fun j => ((hψ j).comp hπ).measurable)
    (fun j x => hM j (π x)) (fun j => (seq_rowlaw_weak' S).1 _ M ((hψ j).comp hπ) fun x => hM j (π x)) e he

/-- **Asymptotic independence, `R`-rows.** -/
theorem seq_trajR_indep (S : SeqHyp F PL PR) {π : EuclideanSpace ℝ K → T} (hπ : Continuous π) {m : ℕ}
    (ψ : Fin m → T → ℝ) (hψ : ∀ j, Continuous (ψ j)) {M : ℝ} (hM : ∀ j x, |ψ j x| ≤ M)
    (e : ∀ n, Fin m → κ n) (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => ∫ ω, ∏ j, ψ j (π (rowvR F n ω (e n j))) ∂(Pn PL PR n) -
      ∏ j, ∫ ω, ψ j (π (rowvR F n ω (e n j))) ∂(Pn PL PR n)) atTop (𝓝 0) :=
  W2.chaos_indep (fun n => inferInstance) (rowvR F) (fun n j => measurable_rowvR n j) seq_exch_R S.hp
    (μ := rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR) (fun j x => ψ j (π x)) (fun j => ((hψ j).comp hπ).measurable)
    (fun j x => hM j (π x)) (fun j => (seq_rowlawR_weak' S).1 _ M ((hψ j).comp hπ) fun x => hM j (π x)) e he

end SeqDyn

end FrozenCGMT.Bridge
