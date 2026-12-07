/-
**`thm:convex` with a linear teacher `y = Xθ + ε` (`sec:convex`, `rem:ridge-noreg`)**, for merely convex smooth
losses `l` and regularisers `r` (`LossHyp`, including `r ≡ 0`), with **both `L`-row inputs `ε_i` and `R`-row
inputs `θ_j`**.

Builds on `BEN/CtTeach` (`GalFamT`, `regFamT_exists`, `goodT`, `labT_sq`, `GalFamT.crit`) and `Convex/Core`:
* `CvxFamT`, `convexFamT_exists`: the teacher-shifted Galerkin problems and their fixed points exist for every
  `(ε, δ, K)`.
* `GalFamT.convLJ`, `GalFamT.convRJ`, `GalFamT.w2L`, `GalFamT.w2R`: at fixed `K`, the empirical laws of
  `(ε_i, y^L_i)` and `(θ_j, y^R_j − θ_j c_L)` converge in `W₂` in probability on `Ωt`.
* `GalFamT.rate4`: on `goodT`, the normalised `L²(0, T)` distance of all four Galerkin trajectories to the
  regularised gradient flow is at most `c_K → 0`, uniformly in `n`.
* **`convex_teach_core`**: `thm:convex` with a linear teacher for any uniformly continuous observable (`UCObsT`).
* **`convex_teach_a`**: `thm:convex` class (a) (`UCW2T Φ`) for functionals of the empirical trajectory laws
  `μ̂^L = n⁻¹ Σ_i δ_{(ε_i, (v_i, v_i))}` and `μ̂^R = p⁻¹ Σ_j δ_{(θ_j, (w_j, −w_j))}`.
* **`convex_teach_corr`**: correlation functions `p⁻¹ w(t)·w(t')` and `n⁻¹ v(t)·v(t')` in `L²((0,T)²)`.
* **`convex_teach_overlap`**: teacher-student overlap `p⁻¹ Σ_j θ_j w_j` in `L²(0, T)` (explicit `R`-input readout).
-/
import FrozenCGMT.BEN.CtTeach
import FrozenCGMT.Convex.ClassA

open MeasureTheory RealInnerProductSpace Filter Topology ProbabilityTheory Set
  FrozenCGMT.Bridge FrozenCGMT.Gauss FrozenCGMT.BENP
open scoped ENNReal NNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

/-- The map (teacher coordinate, shifted `R`-row) ↦ (teacher coordinate, trajectories `(w, ρ)`). -/
noncomputable def mapR {Kg : ℕ} {T : ℝ} (hT : 0 < T) :
    ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) →L[ℝ] ℝ × Tr2 T :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (rdRR hT)

/-! ### Teacher-shifted Galerkin family: joint `W₂` convergence and `rate4` -/

namespace GalFamT

variable {ψ r' : ℝ → ℝ} {T α : ℝ} {PL PR : Measure ℝ} [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
  {N M : ℕ → ℕ} (D : GalFamT ψ r' T α PL PR N M)

/-- The limit law of `(ε, L-row)` at Galerkin dimension `K + 1`. -/
noncomputable def νJL (K : ℕ) : Measure (ℝ × EKg K) :=
  jointLaw ((D.FL K).withT (D.S K).tL) (D.S K).QR PL

/-- The limit law of `(θ, shifted R-row)` at Galerkin dimension `K + 1`. -/
noncomputable def νJR (K : ℕ) : Measure (ℝ × EKg K) :=
  (jointLaw ((D.FR K).withT (D.S K).tR) (α • (D.S K).QL) PR).map fun q => (q.1, q.2 - q.1 • cL T)

instance νJL_prob (K : ℕ) : IsProbabilityMeasure (D.νJL K) := by unfold νJL; infer_instance

instance νJR_prob (K : ℕ) : IsProbabilityMeasure (D.νJR K) := by
  unfold νJR
  have : IsProbabilityMeasure (jointLaw ((D.FR K).withT (D.S K).tR) (α • (D.S K).QL) PR) := by
    unfold jointLaw; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Continuous fun q : ℝ × EKg K =>
    (q.1, q.2 - q.1 • cL T)).measurable.aemeasurable).2 inferInstance

lemma int_νJL (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL) (K : ℕ) :
    Integrable (fun q => ‖q‖ ^ 2) (D.νJL K) := by
  set FL := (D.FL K).withT (D.S K).tL
  have h1 : Integrable (fun q : ℝ × EKg K => ‖q.1‖ ^ 2) (D.νJL K) := by
    have := (memLp_normSq hm4).integrable one_le_two
    rw [← jointLaw_fst FL (D.S K).QR PL] at this
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_fst.aemeasurable).1 this
  have h2 : Integrable (fun q : ℝ × EKg K => ‖q.2‖ ^ 2) (D.νJL K) := by
    have := integrable_sq_of_one_add (integrable_sq_rowLaw FL (D.S K).QR PL (D.h4L K))
    rw [← jointLaw_snd FL (D.S K).QR PL] at this
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_snd.aemeasurable).1 this
  refine (h1.add h2).mono' (cont_nsq _).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  simp only [Function.comp_apply, Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact prod_sq_le q

lemma int_νJR (hθ4 : Integrable (fun θ : ℝ => ‖θ‖ ^ 4) PR) (K : ℕ) :
    Integrable (fun q => ‖q‖ ^ 2) (D.νJR K) := by
  set FR := (D.FR K).withT (D.S K).tR
  set J := jointLaw FR (α • (D.S K).QL) PR
  have hc : Continuous fun q : ℝ × EKg K => (q.1, q.2 - q.1 • cL T) := by fun_prop
  rw [νJR, integrable_map_measure (cont_nsq _).aestronglyMeasurable hc.measurable.aemeasurable]
  have h1 : Integrable (fun q : ℝ × EKg K => ‖q.1‖ ^ 2) J := by
    have := (memLp_normSq hθ4).integrable one_le_two
    rw [← jointLaw_fst FR (α • (D.S K).QL) PR] at this
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_fst.aemeasurable).1 this
  have h2 : Integrable (fun q : ℝ × EKg K => ‖q.2‖ ^ 2) J := by
    have := integrable_sq_of_one_add (integrable_sq_rowLaw FR (α • (D.S K).QL) PR (D.h4R K))
    rw [← jointLaw_snd FR (α • (D.S K).QL) PR] at this
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_snd.aemeasurable).1 this
  refine ((h1.const_mul (1 + 2 * ‖cL (Kg := K + 1) T‖ ^ 2)).add (h2.const_mul 2)).mono'
    ((cont_nsq _).comp hc).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  simp only [Function.comp_apply, Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hp := prod_sq_le (q.1, q.2 - q.1 • cL T)
  have hs : ‖q.2 - q.1 • cL (Kg := K + 1) T‖ ≤ ‖q.2‖ + ‖q.1‖ * ‖cL (Kg := K + 1) T‖ := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_smul]
  have hs2 : ‖q.2 - q.1 • cL (Kg := K + 1) T‖ ^ 2 ≤ 2 * ‖q.2‖ ^ 2 + 2 * (‖q.1‖ ^ 2 * ‖cL (Kg := K + 1) T‖ ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg _) hs 2
    nlinarith [sq_nonneg (‖q.2‖ - ‖q.1‖ * ‖cL (Kg := K + 1) T‖)]
  show ‖(q.1, q.2 - q.1 • cL (Kg := K + 1) T)‖ ^ 2 ≤
      (1 + 2 * ‖cL (Kg := K + 1) T‖ ^ 2) * ‖q.1‖ ^ 2 + 2 * ‖q.2‖ ^ 2
  nlinarith

/-- The decoupled law of `(ε, (v₁, v₂))` at Galerkin dimension `K + 1`. -/
noncomputable def lawLT (hT : 0 < T) (K : ℕ) : Measure (ℝ × Tr2 T) := (D.νJL K).map (mapL hT)

/-- The decoupled law of `(θ, (w, ρ))` at Galerkin dimension `K + 1`. -/
noncomputable def lawRT (hT : 0 < T) (K : ℕ) : Measure (ℝ × Tr2 T) := (D.νJR K).map (mapR hT)

/-- **Joint convergence of `(ε_i, y^L_i)` on `Ωt`.** -/
theorem convLJ (hM : Tendsto M atTop atTop) (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL) (K : ℕ) :
    RowConv (fun n => Pt (Fin (N n)) (Fin (M n)) PL PR)
      (fun n ω i => (ω.1.1 i, D.yL K n ω i)) (D.νJL K) := by
  intro f C hf hC hb t ht
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hS := (D.S K).seqHyp (D.H K) (D.h4L K) (D.h4R K) (D.Q K) (D.same K) (0:ℝ) (0:ℝ) (D.card_tendsto hM)
  have h := (seq_joint_weak hS).2 hm4 f C hf hC (fun q => (hb q).trans
      (mul_le_mul_of_nonneg_left (by linarith [prod_sq_le q]) hC)) t ht
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h'.congr fun n => ?_
  set S' := (D.S K).transfer (D.Q K n) (D.same K n)
  set H' := (D.H K).transfer (D.same K n)
  let Z : ((Fin (N n) → ℝ) × (Fin (M n) → ℝ)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => avg fun i => f (ω.1.1 i, rowL (Sum.inl i) (sadT S' H' ω))
  have hZ : Continuous Z := by
    have h1 : ∀ i, Continuous fun ω : ((Fin (N n) → ℝ) × (Fin (M n) → ℝ)) ×
        (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) =>
        f (ω.1.1 i, rowL (Sum.inl i) (sadT S' H' ω)) := fun i =>
      hf.comp (((continuous_apply i).comp continuous_fst.fst).prodMk
        ((rowL (Sum.inl i)).continuous.comp (continuous_sadT S' H')))
    exact continuous_avg h1
  have htr := transferT PL PR hZ (fun ω => by simp only [Z, sadT_inv]; rfl) (∫ y, f y ∂(D.νJL K)) t
  have hl : Pt (Fin (N n)) (Fin (M n)) PL PR
      {ω | t ≤ |avg (fun i => f (ω.1.1 i, D.yL K n ω i)) - ∫ y, f y ∂(D.νJL K)|} =
    Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL PR n
      {ω | t ≤ |Z ω - ∫ y, f y ∂(D.νJL K)|} := htr
  show (_ : ENNReal).toReal = (_ : Measure _).real _
  rw [measureReal_def, hl]
  refine congrArg (fun B => ENNReal.toReal ((Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL PR n) B)) ?_
  ext ω
  have e1 := integral_empJ (F := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0:ℝ) (0:ℝ)) n ω
    (f := f) hf.measurable
  simp only [Set.mem_ofPred_eq]
  rw [e1]
  exact Iff.rfl

/-- **Joint convergence of `(θ_j, y^R_j − θ_j c_L)` on `Ωt`.** -/
theorem convRJ (hM : Tendsto M atTop atTop) (hθ4 : Integrable (fun θ : ℝ => ‖θ‖ ^ 4) PR) (K : ℕ) :
    RowConv (fun n => Pt (Fin (N n)) (Fin (M n)) PL PR)
      (fun n ω j => (ω.1.2 j, D.yR K n ω j)) (D.νJR K) := by
  intro f C hf hC hb t ht
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  set c : EKg K := cL T
  have hS := (D.S K).seqHyp (D.H K) (D.h4L K) (D.h4R K) (D.Q K) (D.same K) (0:ℝ) (0:ℝ) (D.card_tendsto hM)
  have hfc : Continuous fun q : ℝ × EKg K => f (q.1, q.2 - q.1 • c) := by fun_prop
  have hbd : ∀ q : ℝ × EKg K, |f (q.1, q.2 - q.1 • c)| ≤ (C * (2 + 2 * ‖c‖ ^ 2)) * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
    intro q
    refine (hb _).trans ?_
    have hp := prod_sq_le (q.1, q.2 - q.1 • c)
    have h1 : ‖q.2 - q.1 • c‖ ≤ ‖q.2‖ + ‖q.1‖ * ‖c‖ := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_smul]
    have h2 : ‖q.2 - q.1 • c‖ ^ 2 ≤ 2 * ‖q.2‖ ^ 2 + 2 * (‖q.1‖ ^ 2 * ‖c‖ ^ 2) := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖q.2‖ - ‖q.1‖ * ‖c‖)]
    have hq1 := sq_nonneg ‖q.1‖
    have hq2 := sq_nonneg ‖q.2‖
    have hc2 := sq_nonneg ‖c‖
    have : 1 + ‖(q.1, q.2 - q.1 • c)‖ ^ 2 ≤ (2 + 2 * ‖c‖ ^ 2) * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
      nlinarith [mul_nonneg hq1 hc2, mul_nonneg hq2 hc2]
    calc C * (1 + ‖(q.1, q.2 - q.1 • c)‖ ^ 2)
        ≤ C * ((2 + 2 * ‖c‖ ^ 2) * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) := mul_le_mul_of_nonneg_left this hC
      _ = _ := by ring
  have h := (seqR_joint_weak hS).2 hθ4 (fun q => f (q.1, q.2 - q.1 • c)) (C * (2 + 2 * ‖c‖ ^ 2)) hfc
    (by positivity) hbd t ht
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h'.congr fun n => ?_
  set S' := (D.S K).transfer (D.Q K n) (D.same K n)
  set H' := (D.H K).transfer (D.same K n)
  let Z : ((Fin (N n) → ℝ) × (Fin (M n) → ℝ)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => avg fun j => f (ω.1.2 j, rowL (Sum.inr j) (sadT S' H' ω) - ω.1.2 j • c)
  have hZ : Continuous Z := by
    have h1 : ∀ j, Continuous fun ω : ((Fin (N n) → ℝ) × (Fin (M n) → ℝ)) ×
        (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) =>
        f (ω.1.2 j, rowL (Sum.inr j) (sadT S' H' ω) - ω.1.2 j • c) := fun j =>
      hf.comp (((continuous_apply j).comp (continuous_snd.comp continuous_fst)).prodMk
        ((((rowL (Sum.inr j)).continuous.comp (continuous_sadT S' H'))).sub
          (((continuous_apply j).comp (continuous_snd.comp continuous_fst)).smul continuous_const)))
    exact continuous_avg h1
  have htr := transferT PL PR hZ (fun ω => by simp only [Z, sadT_inv]; rfl) (∫ y, f y ∂(D.νJR K)) t
  have hl : Pt (Fin (N n)) (Fin (M n)) PL PR
      {ω | t ≤ |avg (fun j => f (ω.1.2 j, D.yR K n ω j)) - ∫ y, f y ∂(D.νJR K)|} =
    Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL PR n
      {ω | t ≤ |Z ω - ∫ y, f y ∂(D.νJR K)|} := htr
  show (_ : ENNReal).toReal = (_ : Measure _).real _
  rw [measureReal_def, hl]
  refine congrArg (fun B => ENNReal.toReal ((Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL PR n) B)) ?_
  ext ω
  have e1 := integral_empJRR (F := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0:ℝ) (0:ℝ)) n ω
    (f := fun q => f (q.1, q.2 - q.1 • c)) hfc.measurable
  have e2 : ∫ q, f (q.1, q.2 - q.1 • c) ∂(jointLaw ((D.FR K).withT (D.S K).tR) ((D.Q K 0).α • (D.S K).QL) PR) =
      ∫ y, f y ∂(D.νJR K) := by
    rw [D.hα K, νJR, integral_map (by fun_prop) hf.aestronglyMeasurable]
  simp only [Set.mem_ofPred_eq]
  rw [e1]
  exact iff_of_eq (congrArg₂ (fun u v : ℝ => t ≤ |u - v|) rfl e2)

theorem w2L (hM : Tendsto M atTop atTop) (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL) (K : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Pt (Fin (N n)) (Fin (M n)) PL PR).real
      {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM fun i => (ω.1.1 i, D.yL K n ω i)) (D.νJL K)})
      atTop (𝓝 0) := by
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  exact RowConv.w2 (fun n => Pt (Fin (N n)) (Fin (M n)) PL PR) (D.convLJ hM hm4 K) (D.int_νJL hm4 K) hε

theorem w2R (hM : Tendsto M atTop atTop) (hθ4 : Integrable (fun θ : ℝ => ‖θ‖ ^ 4) PR) (K : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Pt (Fin (N n)) (Fin (M n)) PL PR).real
      {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM fun j => (ω.1.2 j, D.yR K n ω j)) (D.νJR K)})
      atTop (𝓝 0) := by
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  exact RowConv.w2 (fun n => Pt (Fin (N n)) (Fin (M n)) PL PR) (D.convRJ hM hθ4 K) (D.int_νJR hθ4 K) hε

/-- **`lem:galerkin` for all four trajectories with a linear teacher, uniformly in `n`.** -/
theorem rate4 {lp : ℝ → ℝ} {A κ' B₃ B₄ μ L : ℝ} (hT : 0 < T)
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (hμ : 0 < μ) (hL : 0 < L)
    (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r') (hlc : Continuous lp)
    (γ : ∀ n, Ωt (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm (prC ω)) lp r' (labT ω) (γ n ω))
    (cv : ∀ n (ω : Ωt (Fin (N n)) (Fin (M n))), Continuous fun t => dualV (Xm (prC ω)) lp (labT ω) (γ n ω t)) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ K n, ∀ ω ∈ goodT α PL PR (N n) (M n),
      avg (fun i => ‖rdLL hT (D.yL K n ω i) - trL hT (cv n ω) i‖ ^ 2) ≤ c K ∧
      avg (fun j => ‖rdRR hT (D.yR K n ω j) - trR hT (IsGF.cont (labT ω) (hγ n ω)) j‖ ^ 2) ≤ c K := by
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hα := D.α_pos
  set s : ℝ := √α + 2
  have hs : 0 ≤ s := by positivity
  set mε : ℝ := (∫ ξ, ξ ^ 2 ∂PL) + 1
  set mθ : ℝ := (∫ θ, θ ^ 2 ∂PR) + 1
  set mT : ℝ := 2 * mε + 2 * s ^ 2 * (mθ / α)
  have hmε : 0 ≤ mε := add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  have hmθ : 0 ≤ mθ := add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  have hmT : 0 ≤ mT := by positivity
  have hA := H.hA
  set B₀ : ℝ := B0c α mT A (lp 0) s (r' 0)
  have hB₀ : 0 ≤ B₀ := by simp only [B₀]; unfold B0c V0c; positivity
  set cd : ℝ := T * (T ^ 2 * (A * s ^ 2 + L) ^ 2 + 2 * (A * s) ^ 2 + 1)
  have hcd : 0 ≤ cd := by positivity
  set dK : ℕ → ℝ := fun K => T ^ 2 * (cd * B₀) / ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1))
  have hden : ∀ K : ℕ, ((K:ℝ) + 1) ≤ (2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1) := fun K => by
    push_cast; nlinarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  have hden0 : ∀ K : ℕ, (0:ℝ) < (2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1) := fun K =>
    lt_of_lt_of_le (by positivity) (hden K)
  have hdK : Tendsto dK atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ => ((K:ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact (tendsto_atTop_mono hden h1).const_div_atTop _
  have hdK0 : ∀ K, 0 ≤ dK K := fun K => div_nonneg (by positivity) (hden0 K).le
  set c1 : ℝ := 2 * ((L + s) ^ 2 / μ ^ 2) + 2
  have hc1 : 0 ≤ c1 := by positivity
  have hnp : ∀ n, (Fintype.card (Fin (N n)) : ℝ) = α * Fintype.card (Fin (M n)) := fun n => by
    rw [Fintype.card_fin, Fintype.card_fin]; exact D.hNM n
  refine ⟨fun K => (1 + α⁻¹) * (c1 * dK K), by simpa using (hdK.const_mul c1).const_mul (1 + α⁻¹),
    fun K n ω hω => ?_⟩
  have hX : OpB (Xm (prC ω)) s := hω.1.1
  have hξ : ∑ i, labT ω i ^ 2 ≤ mT * Fintype.card (Fin (N n)) := by
    rw [Fintype.card_fin]
    exact labT_sq hα hs (D.hNM n) hX hω.1.2 hω.2
  have hsm := gf_smooth H hlp (labT ω) hr1 (hγ n ω)
  have hfl := gf_flow H hlp (labT ω) hr1 (hγ n ω) hT
  obtain ⟨g1, -⟩ := galerkin_rate_path (Kg := K + 1) hμ hL hs hT (by omega) hX (labT ω) hψ hr (D.hgR K)
    (D.crit K n ω) hfl hsm
  set z := gfPath (Xm (prC ω)) lp r' (labT ω) (γ n ω)
  set d := gfD (Xm (prC ω)) lp r' (labT ω) (γ n ω)
  have hD : Dapp (K + 1) T d ≤ dK K * Fintype.card (Fin (M n)) := by
    have e1 := gf_dsq H hlp (labT ω) hs hX hμ.le hL.le hr hr1 (hγ n ω) hT
    have e2 := mul_le_mul_of_nonneg_left
      (gradF0_le (r' := r') H hlp (labT ω) hs hX (hnp n) hξ) hcd
    have e3 : dsq T d ≤ cd * B₀ * Fintype.card (Fin (M n)) :=
      e1.trans (e2.trans (le_of_eq (by ring)))
    calc Dapp (K + 1) T d = T ^ 2 * dsq T d /
          ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) := rfl
      _ ≤ T ^ 2 * (cd * B₀ * Fintype.card (Fin (M n))) /
          ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e3 (sq_nonneg T)) (hden0 K).le
      _ = _ := by simp only [dK]; ring
  set zK := cpath T (D.yL K n ω) (D.yR K n ω)
  have hb : ∫ t in (0:ℝ)..T, (zK.sub z).sq t ≤ c1 * dK K * Fintype.card (Fin (M n)) :=
    g1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD hc1)
  have hw : ∀ j t, (zK.sub z).w j t = wpath T (Ac T (D.yR K n ω j)) t - γ n ω t j := fun j t => by
    rw [← gf_w H hlp (labT ω) hr1 (hγ n ω) j t]
    exact int_sub (continuous_ser _ _) (cont_of_deriv (hsm.a j)) 0 t
  have hc := IsGF.cont (labT ω) (hγ n ω)
  have cγ : ∀ j, Continuous fun t => γ n ω t j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hc
  have cvi : ∀ i, Continuous fun t => dualV (Xm (prC ω)) lp (labT ω) (γ n ω t) i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (cv n ω)
  have hsum := int_sq_eq hT (z := zK.sub z)
    (fun j => by rw [show (zK.sub z).w j = _ from funext (hw j)]; exact (continuous_wpath hT _).sub (cγ j))
    (fun i => (continuous_ser _ _).sub (cont_of_deriv (hsm.v2 i)))
    (fun i => (continuous_ser _ _).sub (cont_of_deriv (hsm.v1 i)))
    (fun j => (continuous_ser _ _).sub (cont_of_deriv (hsm.ρ j)))
  rw [hsum] at hb
  simp only [hw] at hb
  have n1 : ∀ j, ‖rdW hT (D.yR K n ω j) - trW hT hc j‖ ^ 2 =
      ∫ t in (0:ℝ)..T, (wpath T (Ac T (D.yR K n ω j)) t - γ n ω t j) ^ 2 := fun j =>
    norm_sub_toLp hT (memW hT _) (memLp_cont hT (cγ j).continuousOn)
  have n2 : ∀ j, ‖rdV hT (D.yR K n ω j) - -trW hT hc j‖ ^ 2 =
      ∫ t in (0:ℝ)..T, (zK.sub z).ρ j t ^ 2 := fun j => by
    rw [trW_neg]
    exact norm_sub_toLp hT (memV hT _) (memLp_cont hT (cγ j).neg.continuousOn)
  have n3 : ∀ i, ‖rdV1 hT (D.yL K n ω i) - trW hT (cv n ω) i‖ ^ 2 =
      ∫ t in (0:ℝ)..T, (zK.sub z).v1 i t ^ 2 := fun i =>
    norm_sub_toLp hT (memV1 hT _) (memLp_cont hT (cvi i).continuousOn)
  have n4 : ∀ i, ‖rdV hT (D.yL K n ω i) - trW hT (cv n ω) i‖ ^ 2 =
      ∫ t in (0:ℝ)..T, (zK.sub z).v2 i t ^ 2 := fun i =>
    norm_sub_toLp hT (memV hT _) (memLp_cont hT (cvi i).continuousOn)
  simp only [← n1, ← n2, ← n3, ← n4] at hb
  have q1 : 0 ≤ ∑ j, ‖rdW hT (D.yR K n ω j) - trW hT hc j‖ ^ 2 := by positivity
  have q2 : 0 ≤ ∑ j, ‖rdV hT (D.yR K n ω j) - -trW hT hc j‖ ^ 2 := by positivity
  have q3 : 0 ≤ ∑ i, ‖rdV1 hT (D.yL K n ω i) - trW hT (cv n ω) i‖ ^ 2 := by positivity
  have q4 : 0 ≤ ∑ i, ‖rdV hT (D.yL K n ω i) - trW hT (cv n ω) i‖ ^ 2 := by positivity
  have hcK : 0 ≤ c1 * dK K := mul_nonneg hc1 (hdK0 K)
  have hαi : 0 ≤ α⁻¹ := (inv_pos.2 hα).le
  constructor
  · refine avg_le _ ?_
    have hle : ∑ i, ‖rdLL hT (D.yL K n ω i) - trL hT (cv n ω) i‖ ^ 2 ≤
        (∑ i, ‖rdV1 hT (D.yL K n ω i) - trW hT (cv n ω) i‖ ^ 2) +
          ∑ i, ‖rdV hT (D.yL K n ω i) - trW hT (cv n ω) i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => prod_sq_le _
    have e : (1 + α⁻¹) * (c1 * dK K) * Fintype.card (Fin (N n)) =
        c1 * dK K * Fintype.card (Fin (N n)) + c1 * dK K * Fintype.card (Fin (M n)) := by
      rw [hnp]; field_simp
    have : 0 ≤ c1 * dK K * Fintype.card (Fin (N n)) := mul_nonneg hcK (Nat.cast_nonneg _)
    rw [e]; linarith
  · refine avg_le _ ?_
    have hle : ∑ j, ‖rdRR hT (D.yR K n ω j) - trR hT hc j‖ ^ 2 ≤
        (∑ j, ‖rdW hT (D.yR K n ω j) - trW hT hc j‖ ^ 2) +
          ∑ j, ‖rdV hT (D.yR K n ω j) - -trW hT hc j‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => prod_sq_le _
    have : 0 ≤ α⁻¹ * (c1 * dK K) * Fintype.card (Fin (M n)) :=
      mul_nonneg (mul_nonneg hαi hcK) (Nat.cast_nonneg _)
    have e : (1 + α⁻¹) * (c1 * dK K) * Fintype.card (Fin (M n)) =
        c1 * dK K * Fintype.card (Fin (M n)) + α⁻¹ * (c1 * dK K) * Fintype.card (Fin (M n)) := by ring
    rw [e]; linarith

end GalFamT

/-! ### Teacher-shifted `CvxFamT` and `UCObsT` / `UCW2T` -/

/-- The teacher-shifted Galerkin problems at all `(ε, δ, K, n)`. -/
abbrev CvxFamT {l r : ℝ → ℝ} {A B₃ B₄ : ℝ} (Hl : LossHyp l A B₃ B₄)
    (T α : ℝ) (PL PR : Measure ℝ) (N M : ℕ → ℕ) : Type _ :=
  ∀ e : Idx, GalFamT (psiD Hl e.hδ) (iteratedDeriv 1 (regl r e.ε)) T α PL PR N M

/-- **The teacher-shifted fixed points exist for every `(ε, δ, K)`.** -/
theorem convexFamT_exists {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄)
    (Hr : LossHyp r L C₃ C₄) {T : ℝ} (hT : 0 < T) {α : ℝ} (hα : 0 < α)
    {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n) (hNM : ∀ n, (N n : ℝ) = α * M n)
    (PL PR : Measure ℝ) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL) (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL)
    (hθ2 : Integrable (fun θ : ℝ => θ ^ 2) PR) (hθ4 : Integrable (fun θ : ℝ => θ ^ 4) PR) :
    ∃ D : CvxFamT (r := r) Hl T α PL PR N M, ∀ e K,
      (D e).FL K = sideL (psiD_hyp Hl e.hδ) hT (Hr.reg e.hε).inv_pos (Kg := K + 1) ∧
      (D e).FR K = sideRT (psiD_hyp Hl e.hδ) hT (Hr.reg e.hε) K := by
  have h := fun e : Idx => regFamT_exists (psiD_hyp Hl e.hδ) hT (Hr.reg e.hε) hα hN hNM PL PR h2 hm4 hθ2 hθ4
  exact ⟨fun e => (h e).choose, fun e K => ⟨(h e).choose_spec.1 K, (h e).choose_spec.2 K⟩⟩

/-- **Uniform continuity on normalised balls**, with both `L`-inputs `ε` and `R`-inputs `θ`. -/
def UCObsT {𝒜 : Type*} [PseudoMetricSpace 𝒜] {T : ℝ} {N M : ℕ → ℕ}
    (ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (M n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → 𝒜) : Prop :=
  ∀ m τ : ℝ, 0 < τ → ∃ d : ℝ, 0 < d ∧ ∀ n (ε : Fin (N n) → ℝ) (θ : Fin (M n) → ℝ)
    (x x' : Fin (N n) → Tr2 T) (y y' : Fin (M n) → Tr2 T),
    avg (fun i => ‖ε i‖ ^ 2) ≤ m → avg (fun j => ‖θ j‖ ^ 2) ≤ m →
    avg (fun i => ‖x i‖ ^ 2) ≤ m → avg (fun i => ‖x' i‖ ^ 2) ≤ m →
    avg (fun j => ‖y j‖ ^ 2) ≤ m → avg (fun j => ‖y' j‖ ^ 2) ≤ m →
    avg (fun i => ‖x i - x' i‖ ^ 2) ≤ d → avg (fun j => ‖y j - y' j‖ ^ 2) ≤ d →
    dist (ζ n ε θ x y) (ζ n ε θ x' y') ≤ τ

/-- **Uniform continuity for `W₂` on sets of bounded second moment**, with both `L`- and `R`-inputs. -/
def UCW2T {𝒜 : Type*} [PseudoMetricSpace 𝒜] {T : ℝ}
    (Φ : Measure (ℝ × Tr2 T) → Measure (ℝ × Tr2 T) → 𝒜) : Prop :=
  ∀ (m : ℝ≥0) (τ : ℝ), 0 < τ → ∃ d : ℝ, 0 < d ∧ ∀ (μ μ' ν ν' : Measure (ℝ × Tr2 T)),
    IsProbabilityMeasure μ → IsProbabilityMeasure μ' → IsProbabilityMeasure ν → IsProbabilityMeasure ν' →
    ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ ≤ m → ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ' ≤ m → ∫⁻ x, ‖x‖ₑ ^ 2 ∂ν ≤ m → ∫⁻ x, ‖x‖ₑ ^ 2 ∂ν' ≤ m →
    W2.W2sq μ μ' ≤ ENNReal.ofReal d → W2.W2sq ν ν' ≤ ENNReal.ofReal d → dist (Φ μ ν) (Φ μ' ν') ≤ τ

/-- The observable `Φ(μ̂^L, μ̂^R)` with both `L`- and `R`-inputs. -/
noncomputable def obsΦT {𝒜 : Type*} {T : ℝ} (Φ : Measure (ℝ × Tr2 T) → Measure (ℝ × Tr2 T) → 𝒜)
    {N M : ℕ → ℕ} (n : ℕ) (ε : Fin (N n) → ℝ) (θ : Fin (M n) → ℝ)
    (x : Fin (N n) → Tr2 T) (y : Fin (M n) → Tr2 T) : 𝒜 :=
  Φ (empM fun i => (ε i, x i)) (empM fun j => (θ j, y j))

/-- **Class (a) with both `L`- and `R`-inputs consists of uniformly continuous observables.** -/
theorem UCW2T.ucObsT {𝒜 : Type*} [PseudoMetricSpace 𝒜] {T : ℝ}
    {Φ : Measure (ℝ × Tr2 T) → Measure (ℝ × Tr2 T) → 𝒜}
    (h : UCW2T Φ) {N M : ℕ → ℕ} (hN : ∀ n, 0 < N n) (hM : ∀ n, 0 < M n) :
    UCObsT (N := N) (M := M) fun n => obsΦT Φ n := by
  intro m τ hτ
  obtain ⟨d, hd, hu⟩ := h (2 * m).toNNReal τ hτ
  refine ⟨d, hd, fun n ε θ x x' y y' hε hθ h1 h1' h2 h2' d1 d2 => ?_⟩
  haveI : Nonempty (Fin (N n)) := ⟨⟨0, hN n⟩⟩
  haveI : Nonempty (Fin (M n)) := ⟨⟨0, hM n⟩⟩
  have hm : 0 ≤ m := (avg_nonneg fun i => sq_nonneg _).trans hε
  have hJL : ∀ z : Fin (N n) → Tr2 T, avg (fun i => ‖z i‖ ^ 2) ≤ m →
      ∫⁻ q, ‖q‖ₑ ^ 2 ∂(empM fun i => (ε i, z i)) ≤ ((2 * m).toNNReal : ℝ≥0∞) := fun z hz => by
    rw [lint_empM]
    refine ENNReal.ofReal_le_ofReal ((avg_mono fun i => prod_sq_le (ε i, z i)).trans ?_)
    rw [avg_add]; linarith
  have hJR : ∀ z : Fin (M n) → Tr2 T, avg (fun j => ‖z j‖ ^ 2) ≤ m →
      ∫⁻ q, ‖q‖ₑ ^ 2 ∂(empM fun j => (θ j, z j)) ≤ ((2 * m).toNNReal : ℝ≥0∞) := fun z hz => by
    rw [lint_empM]
    refine ENNReal.ofReal_le_ofReal ((avg_mono fun j => prod_sq_le (θ j, z j)).trans ?_)
    rw [avg_add]; linarith
  refine hu _ _ _ _ (empM_prob _) (empM_prob _) (empM_prob _) (empM_prob _)
    (hJL x h1) (hJL x' h1') (hJR y h2) (hJR y' h2') (W2_emp _ _ ?_) (W2_emp _ _ ?_)
  · refine le_trans (le_of_eq ?_) d1
    congr 1; funext i; simp [Prod.norm_def]
  · refine le_trans (le_of_eq ?_) d2
    congr 1; funext j; simp [Prod.norm_def]

/-- **The limit at fixed `K`**, for functionals of class (a) on `Ωt`. -/
theorem GalFamT.fixT {ψ r' : ℝ → ℝ} {T α : ℝ} {PL PR : Measure ℝ} [IsProbabilityMeasure PL]
    [IsProbabilityMeasure PR] {N M : ℕ → ℕ} (D : GalFamT ψ r' T α PL PR N M)
    (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL) (hθ4 : Integrable (fun θ : ℝ => ‖θ‖ ^ 4) PR)
    {𝒜 : Type*} [PseudoMetricSpace 𝒜]
    {Φ : Measure (ℝ × Tr2 T) → Measure (ℝ × Tr2 T) → 𝒜} (hΦ : UCW2T Φ) (K : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => (Pt (Fin (N n)) (Fin (M n)) PL PR).real
      {ω | τ < dist (obsΦT Φ n ω.1.1 ω.1.2 (fun i => rdLL hT (D.yL K n ω i))
        fun j => rdRR hT (D.yR K n ω j)) (Φ (D.lawLT hT K) (D.lawRT hT K))}) atTop (𝓝 0) := by
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  set f1 : ℝ × EKg K →L[ℝ] ℝ × Tr2 T := mapL hT
  set f2 : ℝ × EKg K →L[ℝ] ℝ × Tr2 T := mapR hT
  have hf1 : Measurable f1 := f1.continuous.measurable
  have hf2 : Measurable f2 := f2.continuous.measurable
  set a := ∫⁻ x, ‖x‖ₑ ^ 2 ∂(D.lawLT hT K)
  set b := ∫⁻ x, ‖x‖ₑ ^ 2 ∂(D.lawRT hT K)
  have ha : a < ⊤ := lint_map_lt_top f1 (lint_lt_top (D.int_νJL hm4 K))
  have hb : b < ⊤ := lint_map_lt_top f2 (lint_lt_top (D.int_νJR hθ4 K))
  set m' : ℝ≥0∞ := 2 * a + 2 * b + 2
  have hm' : m' ≠ ⊤ := by simp [m', ENNReal.mul_eq_top, ha.ne, hb.ne]
  have em : ((m'.toNNReal : ℝ≥0) : ℝ≥0∞) = m' := ENNReal.coe_toNNReal hm'
  obtain ⟨d, hd, hu⟩ := hΦ m'.toNNReal τ hτ
  rw [em] at hu
  set d' := min d (1 / 2)
  have hd' : 0 < d' := lt_min hd (by norm_num)
  set ε := d' / (‖f1‖ ^ 2 + ‖f2‖ ^ 2 + 1)
  have hε : 0 < ε := by positivity
  have hfe : ∀ (f : ℝ × EKg K →L[ℝ] ℝ × Tr2 T), ‖f‖ ^ 2 ≤ ‖f1‖ ^ 2 + ‖f2‖ ^ 2 + 1 →
      ‖f‖ₑ ^ 2 * ENNReal.ofReal ε ≤ ENNReal.ofReal d' := fun f hf => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ε]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hf hd'.le
  have hlt1 : ENNReal.ofReal d' < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ((min_le_right _ _).trans_lt (by norm_num))
  have hsum := (D.w2L hM hm4 K hε).add (D.w2R hM hθ4 K hε)
  rw [add_zero] at hsum
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hsum
  refine (measureReal_mono (show _ ⊆
    {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM fun i => (ω.1.1 i, D.yL K n ω i)) (D.νJL K)} ∪
    {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM fun j => (ω.1.2 j, D.yR K n ω j)) (D.νJR K)} from fun ω hω => ?_)).trans
    (measureReal_union_le _ _)
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn hω
  refine absurd hω (not_lt.2 ?_)
  have w1 := (W2sq_map_le f1 hn.1).trans (hfe f1 (by nlinarith [sq_nonneg ‖f2‖]))
  have w2 := (W2sq_map_le f2 hn.2).trans (hfe f2 (by nlinarith [sq_nonneg ‖f1‖]))
  rw [map_empM hf1] at w1
  rw [map_empM hf2] at w2
  have k1 := moment_of_W2 (w1.trans_lt hlt1)
  have k2 := moment_of_W2 (w2.trans_lt hlt1)
  have g1 : 2 * a + 2 * 1 ≤ m' := by simp only [m', mul_one]; gcongr; exact le_self_add
  have g2 : 2 * b + 2 * 1 ≤ m' := by simp only [m', mul_one]; gcongr; exact le_add_self
  have g3 : a ≤ m' := le_trans (by rw [two_mul]; exact le_add_right le_self_add) g1
  have g4 : b ≤ m' := le_trans (by rw [two_mul]; exact le_add_right le_self_add) g2
  have pL : IsProbabilityMeasure (D.lawLT hT K) :=
    (Measure.isProbabilityMeasure_map_iff hf1.aemeasurable).2 inferInstance
  have pR : IsProbabilityMeasure (D.lawRT hT K) :=
    (Measure.isProbabilityMeasure_map_iff hf2.aemeasurable).2 inferInstance
  have hdd : ENNReal.ofReal d' ≤ ENNReal.ofReal d := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  exact hu _ _ _ _ (empM_prob _) pL (empM_prob _) pR (k1.trans g1) g3 (k2.trans g2) g4 (w1.trans hdd) (w2.trans hdd)

/-! ### `thm:convex` with a linear teacher -/

section MainTeach

variable {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
  {T α : ℝ} {PL PR : Measure ℝ} [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] {N M : ℕ → ℕ}

include Hr in
/-- **`thm:convex` with a linear teacher `y = Xθ + ε`, general uniformly continuous observables (`UCObsT`).** -/
theorem convex_teach_core (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL) (hθ4 : Integrable (fun θ : ℝ => θ ^ 4) PR)
    (D : CvxFamT (r := r) Hl T α PL PR N M) {𝒜 : Type*} [MetricSpace 𝒜] [CompleteSpace 𝒜]
    (ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (M n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → 𝒜)
    (hζ : UCObsT ζ) (Lim : Idx → ℕ → 𝒜)
    (hfix : ∀ e K, ∀ τ > 0, Tendsto (fun n => (Pt (Fin (N n)) (Fin (M n)) PL PR).real
      {ω | τ < dist (ζ n ω.1.1 ω.1.2 (fun i => rdLL hT ((D e).yL K n ω i))
        fun j => rdRR hT ((D e).yR K n ω j)) (Lim e K)}) atTop (𝓝 0))
    (γ : ∀ n, Ωt (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm (prC ω)) (iteratedDeriv 1 l) (iteratedDeriv 1 r) (labT ω) (γ n ω)) :
    ∃ (Le : Idx → 𝒜) (ℓ : 𝒜), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pt (Fin (N n)) (Fin (M n)) PL PR).real
        {ω | τ < dist (ζ n ω.1.1 ω.1.2
          (trL hT (cont_dual (X := Xm (prC ω)) Hl.cd1 (labT ω) (IsGF.cont (labT ω) (hγ n ω))))
          (trR hT (IsGF.cont (labT ω) (hγ n ω)))) ℓ}) atTop (𝓝 0) := by
  let e₁ : Idx := ⟨1, 1, one_pos, le_rfl, one_pos, le_rfl⟩
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, (D e₁).N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, (D e₁).M_pos n⟩⟩
  have hα := (D e₁).α_pos
  have hA := Hl.hA
  set s : ℝ := √α + 2
  have hs : 0 ≤ s := by positivity
  set mε : ℝ := (∫ ξ, ξ ^ 2 ∂PL) + 1
  set mθ : ℝ := (∫ θ, θ ^ 2 ∂PR) + 1
  set mT : ℝ := 2 * mε + 2 * s ^ 2 * (mθ / α)
  have hmε : 0 ≤ mε := add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  have hmθ : 0 ≤ mθ := add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  have hmT : 0 ≤ mT := by positivity
  have hnp : ∀ n, (Fintype.card (Fin (N n)) : ℝ) = α * Fintype.card (Fin (M n)) := fun n => by
    rw [Fintype.card_fin, Fintype.card_fin]; exact (D e₁).hNM n
  have hpn : ∀ (n : ℕ) (B : ℝ), B * Fintype.card (Fin (M n)) = B / α * Fintype.card (Fin (N n)) := fun n B => by
    rw [hnp]; field_simp
  set G : ∀ n, Set (Ωt (Fin (N n)) (Fin (M n))) := fun n => goodT α PL PR (N n) (M n)
  have hG : Tendsto (fun n => (Pt (Fin (N n)) (Fin (M n)) PL PR).real (G n)ᶜ) atTop (𝓝 0) :=
    goodT_tendsto hα (D e₁).hNM (D e₁).N_pos (D e₁).M_pos hM (norm4 hm4) (norm4 hθ4)
  have hlab : ∀ n, ∀ ω ∈ G n, ∑ i, labT ω i ^ 2 ≤ mT * Fintype.card (Fin (N n)) := fun n ω hω => by
    rw [Fintype.card_fin]
    exact labT_sq hα hs ((D e₁).hNM n) hω.1.1 hω.1.2 hω.2
  -- regularised flows
  have hex : ∀ (e : Idx) n (ω : Ωt (Fin (N n)) (Fin (M n))),
      ∃ g, IsGF (Xm (prC ω)) (iteratedDeriv 1 (regl l e.δ)) (iteratedDeriv 1 (regl r e.ε)) (labT ω) g :=
    fun e n ω => gf_exists' (psiD_hyp Hl e.hδ) (psiD_inv Hl e.hδ) (labT ω) (add_nonneg Hr.hA e.hε.le)
      (Hr.reg e.hε).ml ((Hr.reg e.hε).cd1.of_le (by norm_num))
  choose g hg using hex
  have clp : ∀ e : Idx, ContDiff ℝ 1 (iteratedDeriv 1 (regl l e.δ)) := fun e =>
    (Hl.reg e.hδ).cd1.of_le (by norm_num)
  have cg : ∀ e n ω, Continuous (g e n ω) := fun e n ω => IsGF.cont (labT ω) (hg e n ω)
  have cgv : ∀ (e : Idx) n (ω : Ωt (Fin (N n)) (Fin (M n))),
      Continuous fun t => dualV (Xm (prC ω)) (iteratedDeriv 1 (regl l e.δ)) (labT ω) (g e n ω t) :=
    fun e n ω => cont_dual (clp e) (labT ω) (cg e n ω)
  have c0 : ∀ n ω, Continuous (γ n ω) := fun n ω => IsGF.cont (labT ω) (hγ n ω)
  have c0v : ∀ n (ω : Ωt (Fin (N n)) (Fin (M n))),
      Continuous fun t => dualV (Xm (prC ω)) (iteratedDeriv 1 l) (labT ω) (γ n ω t) :=
    fun n ω => cont_dual Hl.cd1 (labT ω) (c0 n ω)
  -- constants
  set cw := Cw2 α mT A (iteratedDeriv 1 l 0) s (iteratedDeriv 1 r 0) T
  set cv := Cv2 α mT A (iteratedDeriv 1 l 0) s (iteratedDeriv 1 r 0) T
  obtain ⟨hcw, hcv, -, -⟩ : 0 ≤ cw ∧ 0 ≤ cv ∧ _ ∧ _ := consts_mono hα.le hmT hA hs zero_le_one le_rfl
  set dw := (Dw α mT cw s T) ^ 2
  set dv := (Dv α mT cw s T A) ^ 2
  set mm := T * cw + T * (cv / α)
  have p1 : 0 ≤ T * cw := by positivity
  have p2 : 0 ≤ T * (cv / α) := by positivity
  set DD := T * dw + T * (dv / α)
  have p3 : 0 ≤ T * dw := by positivity
  have p4 : 0 ≤ T * (dv / α) := by positivity
  -- bounds on G n
  have bR : ∀ e n, ∀ ω ∈ G n, avg (fun j => ‖trR hT (cg e n ω) j‖ ^ 2) ≤ mm := fun e n ω hω => by
    simp only [norm_trR]
    refine (avg_trW hT (cg e n ω) (B := cw) fun t ht => (reg_bounds Hl Hr hs hω.1.1 hα.le hmT (hnp n) (hlab n ω hω)
      e.hε e.hδ e.hδ1 (hg e n ω) ht).1).trans ?_
    simp only [mm]; linarith
  have bL : ∀ e n, ∀ ω ∈ G n, avg (fun i => ‖trL hT (cgv e n ω) i‖ ^ 2) ≤ mm := fun e n ω hω => by
    simp only [norm_trL]
    refine (avg_trW hT (cgv e n ω) (B := cv / α) fun t ht => ((reg_bounds Hl Hr hs hω.1.1 hα.le hmT (hnp n)
      (hlab n ω hω) e.hε e.hδ e.hδ1 (hg e n ω) ht).2).trans (le_of_eq (hpn n cv))).trans ?_
    simp only [mm]; linarith
  have dR : ∀ (e : Idx) n, ∀ ω ∈ G n, avg (fun j => ‖trR hT (cg e n ω) j - trR hT (c0 n ω) j‖ ^ 2) ≤
      DD * (e.ε + e.δ) ^ 2 := fun e n ω hω => by
    simp only [norm_trR_sub]
    refine (avg_trW_sub hT (cg e n ω) (c0 n ω) (B := dw * (e.ε + e.δ) ^ 2) fun t ht =>
      (stab Hl Hr hs hω.1.1 hα.le hmT (hnp n) (hlab n ω hω) e.hε e.hδ e.hδ1 hT (hγ n ω) (hg e n ω) ht).1).trans ?_
    have := mul_nonneg p4 (sq_nonneg (e.ε + e.δ))
    simp only [DD]; linarith
  have dL : ∀ (e : Idx) n, ∀ ω ∈ G n, avg (fun i => ‖trL hT (cgv e n ω) i - trL hT (c0v n ω) i‖ ^ 2) ≤
      DD * (e.ε + e.δ) ^ 2 := fun e n ω hω => by
    simp only [norm_trL_sub]
    refine (avg_trW_sub hT (cgv e n ω) (c0v n ω) (B := dv * (e.ε + e.δ) ^ 2 / α) fun t ht =>
      ((stab Hl Hr hs hω.1.1 hα.le hmT (hnp n) (hlab n ω hω) e.hε e.hδ e.hδ1 hT (hγ n ω) (hg e n ω) ht).2).trans
        (le_of_eq (hpn n _))).trans ?_
    have h1 := mul_nonneg p3 (sq_nonneg (e.ε + e.δ))
    have h2 : T * (dv * (e.ε + e.δ) ^ 2 / α) = T * (dv / α) * (e.ε + e.δ) ^ 2 := by ring
    rw [h2]; simp only [DD]; linarith
  -- uniform ball bound
  set m₁ := 2 * mm + 8 * DD + mε + mθ
  have hmm : 0 ≤ mm := add_nonneg p1 p2
  have hDD : 0 ≤ DD := add_nonneg p3 p4
  have hεm : ∀ n, ∀ ω ∈ G n, avg (fun i => ‖ω.1.1 i‖ ^ 2) ≤ m₁ := fun n ω hω => by
    refine (avg_le _ (B := mε) ?_).trans (by simp only [m₁]; linarith)
    simp only [Real.norm_eq_abs, sq_abs, Fintype.card_fin]
    exact hω.1.2
  have hθm : ∀ n, ∀ ω ∈ G n, avg (fun j => ‖ω.1.2 j‖ ^ 2) ≤ m₁ := fun n ω hω => by
    refine (avg_le _ (B := mθ) ?_).trans (by simp only [m₁]; linarith)
    simp only [Real.norm_eq_abs, sq_abs, Fintype.card_fin]
    exact hω.2
  have b0R : ∀ n, ∀ ω ∈ G n, avg (fun j => ‖trR hT (c0 n ω) j‖ ^ 2) ≤ m₁ := fun n ω hω => by
    have h1 := avg_sq_tri (trR hT (c0 n ω)) (trR hT (cg e₁ n ω))
    have h2 := bR e₁ n ω hω
    have h3 := dR e₁ n ω hω
    simp only [norm_sub_rev (trR hT (cg e₁ n ω) _)] at h3
    have e4 : (e₁.ε + e₁.δ) ^ 2 = 4 := by norm_num [e₁]
    rw [e4] at h3; simp only [m₁]; linarith
  have b0L : ∀ n, ∀ ω ∈ G n, avg (fun i => ‖trL hT (c0v n ω) i‖ ^ 2) ≤ m₁ := fun n ω hω => by
    have h1 := avg_sq_tri (trL hT (c0v n ω)) (trL hT (cgv e₁ n ω))
    have h2 := bL e₁ n ω hω
    have h3 := dL e₁ n ω hω
    simp only [norm_sub_rev (trL hT (cgv e₁ n ω) _)] at h3
    have e4 : (e₁.ε + e₁.δ) ^ 2 = 4 := by norm_num [e₁]
    rw [e4] at h3; simp only [m₁]; linarith
  have hmm1 : mm ≤ m₁ := by simp only [m₁]; linarith
  have hm1 : 0 ≤ m₁ := hmm.trans hmm1
  have hbad : ∀ {S : ∀ n, Set (Ωt (Fin (N n)) (Fin (M n)))}, (∀ n, ∀ ω ∈ G n, ω ∉ S n) →
      Tendsto (fun n => (Pt (Fin (N n)) (Fin (M n)) PL PR).real (S n)) atTop (𝓝 0) := fun {S} h =>
    squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => measureReal_mono (show S n ⊆ (G n)ᶜ from fun ω hω hω' => h n ω hω' hω)) hG
  -- `K → ∞` at fixed `(ε, δ)`
  have inner : ∀ e : Idx, ∃ Linf : 𝒜, Tendsto (Lim e) atTop (𝓝 Linf) ∧
      ∀ τ > 0, Tendsto (fun n => (Pt (Fin (N n)) (Fin (M n)) PL PR).real
        {ω | τ < dist (ζ n ω.1.1 ω.1.2 (trL hT (cgv e n ω)) (trR hT (cg e n ω))) Linf}) atTop (𝓝 0) := by
    intro e
    obtain ⟨c, hc, hrate⟩ := (D e).rate4 hT (psiD_hyp Hl e.hδ) (psiD_inv Hl e.hδ)
      (μ := min (1 / (1 / e.ε)) (1 / (A + e.δ))) (L := max (L + e.ε) (1 / e.δ))
      (lt_min (Hr.reg e.hε).inv_pos (one_div_pos.2 (psiD_hyp Hl e.hδ).hA))
      (lt_max_of_lt_left (Hr.reg e.hε).κ_pos)
      ((psiD_hyp Hl e.hδ).ml.weaken (min_le_right _ _) (le_max_right _ _))
      ((Hr.reg e.hε).ml.weaken (min_le_left _ _) (le_max_left _ _)) ((Hr.reg e.hε).cd1.of_le (by norm_num))
      (clp e).continuous (g e) (hg e) (cgv e)
    refine mo_unif (fun n => Pt (Fin (N n)) (Fin (M n)) PL PR) atTop
      (fun K n ω => ζ n ω.1.1 ω.1.2 (fun i => rdLL hT ((D e).yL K n ω i))
        fun j => rdRR hT ((D e).yR K n ω j))
      (fun n ω => ζ n ω.1.1 ω.1.2 (trL hT (cgv e n ω)) (trR hT (cg e n ω))) (Lim e)
      (fun τ hτ => ?_) (hfix e)
    obtain ⟨d, hd, hu⟩ := hζ (2 * m₁ + 2) τ hτ
    filter_upwards [hc.eventually (gt_mem_nhds (lt_min hd one_pos))] with K hK
    have hK1 : c K ≤ d := hK.le.trans (min_le_left _ _)
    have hK2 : c K ≤ 1 := hK.le.trans (min_le_right _ _)
    refine hbad fun n ω hω hn => hn ?_
    obtain ⟨r1, r2⟩ := hrate K n ω hω
    have t1 := avg_sq_tri (fun i => rdLL hT ((D e).yL K n ω i)) (trL hT (cgv e n ω))
    have t2 := avg_sq_tri (fun j => rdRR hT ((D e).yR K n ω j)) (trR hT (cg e n ω))
    have u1 := bL e n ω hω
    have u2 := bR e n ω hω
    exact hu n ω.1.1 ω.1.2 _ _ _ _ ((hεm n ω hω).trans (by linarith)) ((hθm n ω hω).trans (by linarith))
      (by linarith) (by linarith) (by linarith) (by linarith) (r1.trans hK1) (r2.trans hK1)
  choose Le hLe hYe using inner
  -- `(ε, δ) → 0`
  obtain ⟨ℓ, h1, h2⟩ := mo_unif (fun n => Pt (Fin (N n)) (Fin (M n)) PL PR) idxF
    (fun e n ω => ζ n ω.1.1 ω.1.2 (trL hT (cgv e n ω)) (trR hT (cg e n ω)))
    (fun n ω => ζ n ω.1.1 ω.1.2 (trL hT (c0v n ω)) (trR hT (c0 n ω))) Le (fun τ hτ => by
      obtain ⟨d, hd, hu⟩ := hζ m₁ τ hτ
      have hlim : Tendsto (fun e : Idx => DD * (e.ε + e.δ) ^ 2) idxF (𝓝 0) := by
        simpa using idxF_sum.const_mul DD
      filter_upwards [hlim.eventually (gt_mem_nhds hd)] with e he
      refine hbad fun n ω hω hn => hn ?_
      exact hu n ω.1.1 ω.1.2 _ _ _ _ (hεm n ω hω) (hθm n ω hω) ((bL e n ω hω).trans hmm1) (b0L n ω hω)
        ((bR e n ω hω).trans hmm1) (b0R n ω hω) ((dL e n ω hω).trans he.le) ((dR e n ω hω).trans he.le)) hYe
  exact ⟨Le, ℓ, hLe, h1, h2⟩

include Hr in
/-- **`thm:convex` class (a) with a linear teacher `y = Xθ + ε`**, for functionals of both
`μ̂^L = n⁻¹ Σ_i δ_{(ε_i, (v_i, v_i))}` and `μ̂^R = p⁻¹ Σ_j δ_{(θ_j, (w_j, −w_j))}`. -/
theorem convex_teach_a (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL) (hθ4 : Integrable (fun θ : ℝ => θ ^ 4) PR)
    (D : CvxFamT (r := r) Hl T α PL PR N M) {𝒜 : Type*} [MetricSpace 𝒜] [CompleteSpace 𝒜]
    (Φ : Measure (ℝ × Tr2 T) → Measure (ℝ × Tr2 T) → 𝒜) (hΦ : UCW2T Φ)
    (γ : ∀ n, Ωt (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm (prC ω)) (iteratedDeriv 1 l) (iteratedDeriv 1 r) (labT ω) (γ n ω)) :
    ∃ (Le : Idx → 𝒜) (ℓ : 𝒜),
      (∀ e, Tendsto (fun K => Φ ((D e).lawLT hT K) ((D e).lawRT hT K)) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pt (Fin (N n)) (Fin (M n)) PL PR).real
        {ω | τ < dist (Φ
          (empM fun i => (ω.1.1 i, trL hT (cont_dual (X := Xm (prC ω)) Hl.cd1 (labT ω)
            (IsGF.cont (labT ω) (hγ n ω))) i))
          (empM fun j => (ω.1.2 j, trR hT (IsGF.cont (labT ω) (hγ n ω)) j))) ℓ}) atTop (𝓝 0) := by
  let e₁ : Idx := ⟨1, 1, one_pos, le_rfl, one_pos, le_rfl⟩
  exact convex_teach_core Hl Hr hT hM hm4 hθ4 D (fun n => obsΦT Φ n)
    (hΦ.ucObsT (D e₁).N_pos (D e₁).M_pos)
    (fun e K => Φ ((D e).lawLT hT K) ((D e).lawRT hT K))
    (fun e K τ hτ => (D e).fixT hT hM (norm4 hm4) (norm4 hθ4) hΦ K hτ) γ hγ

/-- `n⁻¹ Σ_i Θ(ε_i, (v₁, v₂)_i)` is in `UCW2T` for pseudo-Lipschitz `Θ`. -/
theorem UCW2T.intL {𝒜 : Type*} [NormedAddCommGroup 𝒜] [NormedSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {Θ : ℝ × Tr2 T → 𝒜} {C : ℝ} (hC : 0 ≤ C) (hΘ : PLip Θ C) :
    UCW2T fun (μ _ : Measure (ℝ × Tr2 T)) => ∫ x, Θ x ∂μ := by
  intro m τ hτ
  obtain ⟨d, hd, hu⟩ := plip_W2 hC hΘ m hτ
  exact ⟨d, hd, fun μ μ' _ _ p1 p2 _ _ m1 m2 _ _ w1 _ => hu μ μ' p1 p2 m1 m2 w1⟩

/-- `p⁻¹ Σ_j Θ(θ_j, (w, ρ)_j)` is in `UCW2T` for pseudo-Lipschitz `Θ`. -/
theorem UCW2T.intR {𝒜 : Type*} [NormedAddCommGroup 𝒜] [NormedSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {Θ : ℝ × Tr2 T → 𝒜} {C : ℝ} (hC : 0 ≤ C) (hΘ : PLip Θ C) :
    UCW2T fun (_ ν : Measure (ℝ × Tr2 T)) => ∫ x, Θ x ∂ν := by
  intro m τ hτ
  obtain ⟨d, hd, hu⟩ := plip_W2 hC hΘ m hτ
  exact ⟨d, hd, fun _ _ ν ν' _ _ p1 p2 _ _ m1 m2 _ w2 => hu ν ν' p1 p2 m1 m2 w2⟩

include Hr in
/-- **`thm:convex` with a linear teacher: correlation functions** `p⁻¹ w(t)·w(t')` and `n⁻¹ v(t)·v(t')`
in `L²((0,T)²)`. -/
theorem convex_teach_corr (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL) (hθ4 : Integrable (fun θ : ℝ => θ ^ 4) PR)
    (D : CvxFamT (r := r) Hl T α PL PR N M)
    (γ : ∀ n, Ωt (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm (prC ω)) (iteratedDeriv 1 l) (iteratedDeriv 1 r) (labT ω) (γ n ω)) :
    (∃ Le ℓ, (∀ e, Tendsto (fun K => bilLim (tens (μT T)) (rdW hT) (momM ((D e).νR K))) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 ℓ) ∧ ∀ τ > 0, Tendsto (fun n => (Pt (Fin (N n)) (Fin (M n)) PL PR).real
        {ω | τ < dist (avg fun j => tens (μT T) (trW hT (IsGF.cont (labT ω) (hγ n ω)) j)
          (trW hT (IsGF.cont (labT ω) (hγ n ω)) j)) ℓ}) atTop (𝓝 0)) ∧
    (∃ Le ℓ, (∀ e, Tendsto (fun K => bilLim (tens (μT T)) (rdV hT) (momM ((D e).νL K))) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 ℓ) ∧ ∀ τ > 0, Tendsto (fun n => (Pt (Fin (N n)) (Fin (M n)) PL PR).real
        {ω | τ < dist (avg fun i =>
          tens (μT T) (trW hT (cont_dual (X := Xm (prC ω)) Hl.cd1 (labT ω) (IsGF.cont (labT ω) (hγ n ω))) i)
            (trW hT (cont_dual (X := Xm (prC ω)) Hl.cd1 (labT ω) (IsGF.cont (labT ω) (hγ n ω))) i)) ℓ})
        atTop (𝓝 0)) := by
  have hB := lip_bilin (tens (μT T))
  have hBc : Continuous fun f : L2T T => tens (μT T) f f := PLip.continuous hB
  constructor
  · have hΘ : PLip (fun x : ℝ × Tr2 T => tens (μT T) x.2.1 x.2.1) ‖tens (μT T)‖ :=
      PLip.comp_le (norm_nonneg _) hB (π := fun x : ℝ × Tr2 T => x.2.1)
        (fun x => (norm_fst_le x.2).trans (norm_snd_le x))
        fun x y => (norm_fst_le (x.2 - y.2)).trans (norm_snd_le (x - y))
    obtain ⟨Le, ℓ, h1, h2, h3⟩ := convex_teach_a Hl Hr hT hM hm4 hθ4 D _
      (UCW2T.intR (norm_nonneg _) hΘ) γ hγ
    refine ⟨Le, ℓ, fun e => (h1 e).congr fun K => ?_, h2, fun τ hτ => (h3 τ hτ).congr fun n => ?_⟩
    · have hc : Continuous fun x : ℝ × Tr2 T => tens (μT T) x.2.1 x.2.1 := hBc.comp continuous_snd.fst
      have hc2 : Continuous fun y : EKg K => tens (μT T) (rdW hT y) (rdW hT y) :=
        hBc.comp (rdW hT).continuous_of_finiteDimensional
      rw [GalFamT.lawRT, integral_map (mapR hT).continuous.measurable.aemeasurable hc.aestronglyMeasurable]
      have hν : Integrable (fun y => ‖y‖ ^ 2) ((D e).νR K) := by
        have hm : ((D e).νJR K).map Prod.snd = (D e).νR K := by
          rw [GalFamT.νJR, GalFamT.νR, Measure.map_map measurable_snd (by fun_prop)]; rfl
        rw [← hm]
        exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_snd.aemeasurable).2
          (((D e).int_νJR (norm4 hθ4) K).mono' ((cont_nsq _).comp continuous_snd).aestronglyMeasurable
            (Eventually.of_forall fun q => by
              simp only [Function.comp_apply]
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le q) 2))
      have hm : ((D e).νJR K).map Prod.snd = (D e).νR K := by
        rw [GalFamT.νJR, GalFamT.νR, Measure.map_map measurable_snd (by fun_prop)]; rfl
      rw [momM, ← integral_bilLim (tens (μT T)) (rdW hT) hν, ← hm,
        integral_map measurable_snd.aemeasurable hc2.aestronglyMeasurable]
      rfl
    · congr 1; ext ω; simp only [Set.mem_ofPred_eq]
      have hc : Continuous fun x : ℝ × Tr2 T => tens (μT T) x.2.1 x.2.1 := hBc.comp continuous_snd.fst
      rw [integral_empM_vec _ hc]; rfl
  · have hΘ : PLip (fun x : ℝ × Tr2 T => tens (μT T) x.2.2 x.2.2) ‖tens (μT T)‖ :=
      PLip.comp_le (norm_nonneg _) hB (π := fun x : ℝ × Tr2 T => x.2.2)
        (fun x => (norm_snd_le x.2).trans (norm_snd_le x))
        fun x y => (norm_snd_le (x.2 - y.2)).trans (norm_snd_le (x - y))
    obtain ⟨Le, ℓ, h1, h2, h3⟩ := convex_teach_a Hl Hr hT hM hm4 hθ4 D _
      (UCW2T.intL (norm_nonneg _) hΘ) γ hγ
    refine ⟨Le, ℓ, fun e => (h1 e).congr fun K => ?_, h2, fun τ hτ => (h3 τ hτ).congr fun n => ?_⟩
    · have hc : Continuous fun x : ℝ × Tr2 T => tens (μT T) x.2.2 x.2.2 := hBc.comp continuous_snd.snd
      have hc2 : Continuous fun y : EKg K => tens (μT T) (rdV hT y) (rdV hT y) :=
        hBc.comp (rdV hT).continuous_of_finiteDimensional
      rw [GalFamT.lawLT, integral_map (mapL hT).continuous.measurable.aemeasurable hc.aestronglyMeasurable]
      have : IsProbabilityMeasure ((D e).νL K) := by unfold GalFamT.νL; infer_instance
      have hν : Integrable (fun y => ‖y‖ ^ 2) ((D e).νL K) :=
        integrable_sq_of_one_add (integrable_sq_rowLaw _ _ _ ((D e).h4L K))
      rw [momM, ← integral_bilLim (tens (μT T)) (rdV hT) hν, GalFamT.νL, ← jointLaw_snd,
        integral_map measurable_snd.aemeasurable hc2.aestronglyMeasurable]
      rfl
    · congr 1; ext ω; simp only [Set.mem_ofPred_eq]
      have hc : Continuous fun x : ℝ × Tr2 T => tens (μT T) x.2.2 x.2.2 := hBc.comp continuous_snd.snd
      rw [integral_empM_vec _ hc]; rfl

include Hr in
/-- **`thm:convex` with a linear teacher: teacher-student overlap** `p⁻¹ Σ_j θ_j w_j` in `L²(0, T)`. -/
theorem convex_teach_overlap (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL) (hθ4 : Integrable (fun θ : ℝ => θ ^ 4) PR)
    (D : CvxFamT (r := r) Hl T α PL PR N M)
    (γ : ∀ n, Ωt (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm (prC ω)) (iteratedDeriv 1 l) (iteratedDeriv 1 r) (labT ω) (γ n ω)) :
    ∃ (Le : Idx → L2T T) (ℓ : L2T T),
      (∀ e, Tendsto (fun K => ∫ q : ℝ × Tr2 T, q.1 • q.2.1 ∂((D e).lawRT hT K)) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pt (Fin (N n)) (Fin (M n)) PL PR).real
        {ω | τ < dist (avg fun j => ω.1.2 j • trW hT (IsGF.cont (labT ω) (hγ n ω)) j) ℓ}) atTop (𝓝 0) := by
  have hΘ : PLip (fun q : ℝ × Tr2 T => q.1 • q.2.1) 1 := fun x y => by
    have e : x.1 • x.2.1 - y.1 • y.2.1 = (x.1 - y.1) • x.2.1 + y.1 • (x.2.1 - y.2.1) := by
      rw [sub_smul, smul_sub]; abel
    rw [e, one_mul]
    have h1 : ‖(x.1 - y.1) • x.2.1‖ ≤ ‖x - y‖ * ‖x‖ := by
      rw [norm_smul]
      exact mul_le_mul (norm_fst_le (x - y)) ((norm_fst_le x.2).trans (norm_snd_le x))
        (norm_nonneg _) (norm_nonneg _)
    have h2 : ‖y.1 • (x.2.1 - y.2.1)‖ ≤ ‖y‖ * ‖x - y‖ := by
      rw [norm_smul]
      exact mul_le_mul (norm_fst_le y) ((norm_fst_le (x.2 - y.2)).trans (norm_snd_le (x - y)))
        (norm_nonneg _) (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    nlinarith [norm_nonneg (x - y)]
  obtain ⟨Le, ℓ, h1, h2, h3⟩ := convex_teach_a Hl Hr hT hM hm4 hθ4 D _
    (UCW2T.intR zero_le_one hΘ) γ hγ
  refine ⟨Le, ℓ, h1, h2, fun τ hτ => (h3 τ hτ).congr fun n => ?_⟩
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  have hc : Continuous fun q : ℝ × Tr2 T => q.1 • q.2.1 := continuous_fst.smul continuous_snd.fst
  rw [integral_empM_vec _ hc]; rfl

end MainTeach

end FrozenCGMT.BENRow
