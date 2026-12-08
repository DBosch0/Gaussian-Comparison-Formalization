/-
**`thm:convex` in continuous time for general smooth convex parametric losses `ℓ(y, z)`**.

Assembles the full three-index `(ε, δ, K)` Moore–Osgood continuous-time limit for arbitrary smooth convex
parametric losses `GenLossHyp ℓ A B₃ B₄` (with labels `y` in any finite-dimensional real normed space `Y`, covering non-residual losses such as the
GLM logistic loss `ℓ(y, z) = log(1 + e^z) − y z`) and merely convex regularisers `LossHyp r L C₃ C₄`:

* `GalFamGen`, `regGenFam_exists`, `CvxFamGen`, `convexGenFam_exists`: Galerkin fixed points at every `(ε, δ, K)`.
* `goodGen`, `goodGen_tendsto`: good event `‖X‖ ≤ √α + 2`, `avg ξ² ≤ m_ξ`, `avg ℓ'(ξ, 0)² ≤ m_g` (probability `→ 1`).
* `gfGen_rate4`: uniform-in-`n` `O(1/K²)` Galerkin error for all four trajectories `(v₁, v₂, w, ρ)` at fixed `(ε, δ)`
  via `galerkin_rate_path_gen` and the monotone flow speed bound.
* **`convexGen_core`**: `thm:convex` for any `UCObs` observable.
* **`convexGen_a`**: `thm:convex` Class (a) for any `UCW2` functional of `(μ̂^L, μ̂^R)`.
* **`convexGen_corr`**: convergence of the correlation functions `p⁻¹ w(t)·w(t')` and `n⁻¹ v(t)·v(t')` in `L²((0, T)²)`.
* **`convex_glmLogLoss_a`**: concrete instance for GLM logistic loss `ℓ(y, z) = log(1 + e^z) − y z` with arbitrary
  continuous labels `y ∈ ℝ` (`E y⁴ < ∞`).
-/
import FrozenCGMT.Convex.ClassA
import FrozenCGMT.Convex.GenLossFlow
import FrozenCGMT.BEN.RowLGenW2

open MeasureTheory RealInnerProductSpace Filter Topology ProbabilityTheory Set
open FrozenCGMT.Bridge FrozenCGMT.Gauss FrozenCGMT.BENP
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

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y]


/-! ### Part 1: Galerkin families for parametric `L`-rows -/

/-- **Galerkin problems at all dimensions `K + 1` and sizes `(N n, M n)`** for parametric `L`-rows
`gL (ψ y) T 0` with labels `y ∈ Y`. -/
structure GalFamGen (ψ : Y → ℝ → ℝ) (r' : ℝ → ℝ) (T α : ℝ) (PL : Measure Y) (N M : ℕ → ℕ) where
  Q : ℕ → ∀ n, Est.Consts (Fin (N n)) (Fin (M n))
  same : ∀ K n, SameScalars (Q K n) (Q K 0)
  hα : ∀ K, (Q K 0).α = α
  FL : ∀ K, RowSide Y (Fin (K + 1) ⊕ Fin (K + 1))
  FR : ∀ K, RowSide Unit (Fin (K + 1) ⊕ Fin (K + 1))
  H : ∀ K, PopHyp (Q K 0) (FL K) (FR K) PL (Measure.dirac ())
  S : ∀ K, PopSol (Q K 0) (FL K) (FR K) PL (Measure.dirac ())
  hgL : ∀ K, (FL K).g = fun y => gL (ψ y) T 0
  hgR : ∀ K, RPair T ((FR K).g ()) r'
  h4L : ∀ K, Integrable (fun ξ => ‖(FL K).g ξ 0‖ ^ 4) PL
  h4R : ∀ K, Integrable (fun ς => ‖(FR K).g ς 0‖ ^ 4) (Measure.dirac ())

namespace GalFamGen

variable {ψ : Y → ℝ → ℝ} {r' : ℝ → ℝ} {T α : ℝ} {PL : Measure Y} [IsProbabilityMeasure PL] {N M : ℕ → ℕ}
  (D : GalFamGen ψ r' T α PL N M)

/-- The limit law of the `L`-rows. -/
noncomputable def νL (K : ℕ) : Measure (EKg K) := rowLaw ((D.FL K).withT (D.S K).tL) (D.S K).QR PL

/-- The limit law of the `R`-rows. -/
noncomputable def νR (K : ℕ) : Measure (EKg K) :=
  rowLaw ((D.FR K).withT (D.S K).tR) (α • (D.S K).QL) (Measure.dirac ())

/-- The limit law of `(label, L-row)`. -/
noncomputable def νJ (K : ℕ) : Measure (Y × EKg K) := jointLaw ((D.FL K).withT (D.S K).tL) (D.S K).QR PL

instance νJ_prob (K : ℕ) : IsProbabilityMeasure (D.νJ K) := by unfold νJ; infer_instance
instance νL_prob (K : ℕ) : IsProbabilityMeasure (D.νL K) := by unfold νL; infer_instance
instance νR_prob (K : ℕ) : IsProbabilityMeasure (D.νR K) := by unfold νR; infer_instance

theorem momL (K : ℕ) : (Matrix.of fun a b => ∫ y, y a * y b ∂(D.νL K)) = (D.S K).QL := by
  ext a b
  exact (rowLaw_moment ((D.FL K).withT (D.S K).tL) (D.S K).QR PL (D.h4L K) a b).trans ((D.S K).eQL a b)

theorem momR (K : ℕ) : (Matrix.of fun a b => ∫ y, y a * y b ∂(D.νR K)) = (D.S K).QR := by
  ext a b
  have h := rowLaw_moment ((D.FR K).withT (D.S K).tR) (α • (D.S K).QL) (Measure.dirac ()) (D.h4R K) a b
  have h2 := (D.S K).eQR a b
  rw [D.hα K] at h2
  exact h.trans h2

/-- The decoupled law of `(label, (v₁, v₂))` at Galerkin dimension `K + 1`. -/
noncomputable def lawL (hT : 0 < T) (K : ℕ) : Measure (Y × Tr2 T) := (D.νJ K).map (mapL hT)

/-- The decoupled law of `(w, ρ)` at Galerkin dimension `K + 1`. -/
noncomputable def lawR (hT : 0 < T) (K : ℕ) : Measure (Tr2 T) := (D.νR K).map (rdRR hT)

include D in
lemma N_pos (n : ℕ) : 0 < N n := by
  have := (D.Q 0 n).hn
  rw [Fintype.card_fin] at this
  exact_mod_cast lt_of_lt_of_le one_pos this

include D in
lemma hNM (n : ℕ) : (N n : ℝ) = α * M n := by
  have := (D.Q 0 n).hnp
  rwa [Fintype.card_fin, Fintype.card_fin, (D.same 0 n).hα, D.hα] at this

include D in
lemma α_pos : 0 < α := by rw [← D.hα 0]; exact (D.Q 0 0).hα

include D in
lemma M_pos (n : ℕ) : 0 < M n := by
  rcases Nat.eq_zero_or_pos (M n) with h | h
  · have h1 := D.hNM n
    have h2 : (0 : ℝ) < N n := by exact_mod_cast D.N_pos n
    rw [h] at h1; simp at h1; rw [h1] at h2; simp at h2
  · exact h

include D in
lemma card_tendsto (hM : Tendsto M atTop atTop) : Tendsto (fun n => (Fintype.card (Fin (N n)) : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun n => (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
  have h2 := h1.const_mul_atTop D.α_pos
  exact h2.congr fun n => by rw [Fintype.card_fin, D.hNM n]

/-- The `L`-rows of the Galerkin saddle at `s = 1`, on the common space `Ωc`. -/
noncomputable def yL (K n : ℕ) (ω : ΩcY (Fin (N n)) (Fin (M n)) Y) (i : Fin (N n)) : EKg K :=
  rowL (Sum.inl i) (sad ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (Sm ω))

/-- The `R`-rows of the Galerkin saddle at `s = 1`, on the common space `Ωc`. -/
noncomputable def yR (K n : ℕ) (ω : ΩcY (Fin (N n)) (Fin (M n)) Y) (j : Fin (M n)) : EKg K :=
  rowL (Sum.inr j) (sad ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (Sm ω))

/-- The Galerkin saddle solves the parametric row equations with `X = Xm ω`. -/
lemma crit (K n : ℕ) (ω : ΩcY (Fin (N n)) (Fin (M n)) Y) :
    Crit (Xm ω) (fun i => gL (ψ (ω.1 i)) T 0) ((D.FR K).g ()) (D.yL K n ω) (D.yR K n ω) := by
  have h := crit_model ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (Sm ω)
  have eT : Tm (K := Fin (K + 1) ⊕ Fin (K + 1)) (Sm ω) = ω := GalFam.Tm_Sm ω
  rw [eT] at h
  have eL : ∀ i, (D.FL K).g (ω.1 i) = gL (ψ (ω.1 i)) T 0 := fun i => congrFun (D.hgL K) (ω.1 i)
  refine ⟨fun i => ?_, h.r⟩
  have hl := h.l i
  simp only [Sm] at hl
  rwa [eL i] at hl

/-- Convergence of the `R`-row averages on the common space. -/
theorem convR (hM : Tendsto M atTop atTop) (K : ℕ) :
    RowConv (fun n => Pc (Fin (N n)) (Fin (M n)) PL) (D.yR K) (D.νR K) := by
  intro f C hf hC hb t ht
  have : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  have : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hS := (D.S K).seqHyp (D.H K) (D.h4L K) (D.h4R K) (D.Q K) (D.same K) (0 : Y) () (D.card_tendsto hM)
  have h := (seqR_joint_weak hS).2 (integrable_const (‖(() : Unit)‖ ^ 4)) (fun q => f q.2) C
    (hf.comp continuous_snd) hC (fun q => (hb q.2).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖q.1‖]) hC)) t ht
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h'.congr fun n => ?_
  set S' := (D.S K).transfer (D.Q K n) (D.same K n)
  set H' := (D.H K).transfer (D.same K n)
  let Z : ((Fin (N n) → Y) × (Fin (M n) → Unit)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => avg fun j => f (rowL (Sum.inr j) (sad S' H' ω))
  have hZ : Continuous Z := continuous_avg fun j =>
    hf.comp ((rowL (Sum.inr j)).continuous.comp (GalFam.continuous_sad S' H'))
  have htr := transfer PL hZ (fun ω => by simp only [Z, sad_inv]) (∫ y, f y ∂(D.νR K)) t
  have hl : Pc (Fin (N n)) (Fin (M n)) PL {ω | t ≤ |avg (fun j => f (D.yR K n ω j)) - ∫ y, f y ∂(D.νR K)|} =
    Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL (Measure.dirac ()) n
      {ω | t ≤ |Z ω - ∫ y, f y ∂(D.νR K)|} := htr
  show (_ : ENNReal).toReal = (_ : Measure _).real _
  rw [measureReal_def, hl]
  refine congrArg (fun B => ENNReal.toReal ((Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL (Measure.dirac ()) n) B)) ?_
  ext ω
  have e1 := integral_empJRR (F := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0 : Y) ()) n ω
    (f := fun q => f q.2) (hf.measurable.comp measurable_snd)
  have e2 : ∫ q, f q.2 ∂(jointLaw ((D.FR K).withT (D.S K).tR) ((D.Q K 0).α • (D.S K).QL) (Measure.dirac ())) =
      ∫ y, f y ∂(D.νR K) := by
    rw [D.hα K, νR, ← jointLaw_snd, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  simp only [Set.mem_setOf_eq]
  rw [e1]
  exact iff_of_eq (congrArg₂ (fun u v : ℝ => t ≤ |u - v|) rfl e2)

/-- Joint convergence of `(label, L-row)` on the common space. -/
theorem convLJ (hM : Tendsto M atTop atTop) (hm4 : Integrable (fun ξ : Y => ‖ξ‖ ^ 4) PL) (K : ℕ) :
    RowConv (fun n => Pc (Fin (N n)) (Fin (M n)) PL) (fun n ω i => (ω.1 i, D.yL K n ω i)) (D.νJ K) := by
  intro f C hf hC hb t ht
  have : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  have : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hS := (D.S K).seqHyp (D.H K) (D.h4L K) (D.h4R K) (D.Q K) (D.same K) (0 : Y) () (D.card_tendsto hM)
  have h := (seq_joint_weak hS).2 hm4 f C hf hC (fun q => (hb q).trans
      (mul_le_mul_of_nonneg_left (by linarith [prod_sq_le q]) hC)) t ht
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h'.congr fun n => ?_
  set S' := (D.S K).transfer (D.Q K n) (D.same K n)
  set H' := (D.H K).transfer (D.same K n)
  let Z : ((Fin (N n) → Y) × (Fin (M n) → Unit)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => avg fun i => f (ω.1.1 i, rowL (Sum.inl i) (sad S' H' ω))
  have hZ : Continuous Z := continuous_avg fun i =>
    hf.comp (((continuous_apply i).comp continuous_fst.fst).prodMk
      ((rowL (Sum.inl i)).continuous.comp (GalFam.continuous_sad S' H')))
  have htr := transfer PL hZ (fun ω => by simp only [Z, sad_inv]; rfl) (∫ y, f y ∂(D.νJ K)) t
  have hl : Pc (Fin (N n)) (Fin (M n)) PL {ω | t ≤ |avg (fun i => f (ω.1 i, D.yL K n ω i)) - ∫ y, f y ∂(D.νJ K)|} =
    Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL (Measure.dirac ()) n
      {ω | t ≤ |Z ω - ∫ y, f y ∂(D.νJ K)|} := htr
  show (_ : ENNReal).toReal = (_ : Measure _).real _
  rw [measureReal_def, hl]
  refine congrArg (fun B => ENNReal.toReal ((Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL (Measure.dirac ()) n) B)) ?_
  ext ω
  have e1 := integral_empJ (F := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0 : Y) ()) n ω (f := f) hf.measurable
  simp only [Set.mem_setOf_eq]
  rw [e1]
  exact Iff.rfl

lemma int_νR (K : ℕ) : Integrable (fun y => ‖y‖ ^ 2) (D.νR K) :=
  integrable_sq_of_one_add (integrable_sq_rowLaw _ _ _ (D.h4R K))

lemma int_νJ (hm4 : Integrable (fun ξ : Y => ‖ξ‖ ^ 4) PL) (K : ℕ) : Integrable (fun q => ‖q‖ ^ 2) (D.νJ K) := by
  set FL := (D.FL K).withT (D.S K).tL
  have h1 : Integrable (fun q : Y × EKg K => ‖q.1‖ ^ 2) (D.νJ K) := by
    have := (memLp_normSq hm4).integrable one_le_two
    rw [← jointLaw_fst FL (D.S K).QR PL] at this
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_fst.aemeasurable).1 this
  have h2 : Integrable (fun q : Y × EKg K => ‖q.2‖ ^ 2) (D.νJ K) := by
    have := integrable_sq_of_one_add (integrable_sq_rowLaw FL (D.S K).QR PL (D.h4L K))
    rw [← jointLaw_snd FL (D.S K).QR PL] at this
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_snd.aemeasurable).1 this
  refine (h1.add h2).mono' (cont_nsq _).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact prod_sq_le q

/-- **`thm:obs-w2`(i) on the common space**, for `(label, L-row)`. -/
theorem w2L (hM : Tendsto M atTop atTop) (hm4 : Integrable (fun ξ : Y => ‖ξ‖ ^ 4) PL) (K : ℕ) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
      {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM fun i => (ω.1 i, D.yL K n ω i)) (D.νJ K)}) atTop (𝓝 0) := by
  have : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  exact RowConv.w2 (fun n => Pc (Fin (N n)) (Fin (M n)) PL) (D.convLJ hM hm4 K) (D.int_νJ hm4 K) hε

/-- **`thm:obs-w2`(i) on the common space**, for the `R`-rows. -/
theorem w2R (hM : Tendsto M atTop atTop) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
      {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM (D.yR K n ω)) (D.νR K)}) atTop (𝓝 0) := by
  have : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  exact RowConv.w2 (fun n => Pc (Fin (N n)) (Fin (M n)) PL) (D.convR hM K) (D.int_νR K) hε

/-- **At fixed `K`, `Φ(μ̂^L_K, μ̂^R_K) → Φ(law^L_K, law^R_K)` in probability** for every `UCW2 Φ`. -/
theorem fix {𝒜 : Type*} [PseudoMetricSpace 𝒜] (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (hm4 : Integrable (fun ξ : Y => ‖ξ‖ ^ 4) PL) {Φ : Measure (Y × Tr2 T) → Measure (Tr2 T) → 𝒜}
    (hΦ : UCW2 Φ) (K : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
      {ω | τ < dist (obsΦ Φ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j))
        (Φ (D.lawL hT K) (D.lawR hT K))}) atTop (𝓝 0) := by
  have : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  have : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  set f1 : Y × EKg K →L[ℝ] Y × Tr2 T := mapL hT
  set f2 : EKg K →L[ℝ] Tr2 T := rdRR hT
  have hf1 : Measurable f1 := f1.continuous.measurable
  have hf2 : Measurable f2 := f2.continuous.measurable
  set a := ∫⁻ x, ‖x‖ₑ ^ 2 ∂(D.lawL hT K)
  set b := ∫⁻ x, ‖x‖ₑ ^ 2 ∂(D.lawR hT K)
  have ha : a < ⊤ := lint_map_lt_top f1 (lint_lt_top (D.int_νJ hm4 K))
  have hb : b < ⊤ := lint_map_lt_top f2 (lint_lt_top (D.int_νR K))
  set m' : ℝ≥0∞ := 2 * a + 2 * b + 2
  have hm' : m' ≠ ⊤ := by simp [m', ENNReal.mul_eq_top, ha.ne, hb.ne]
  have em : ((m'.toNNReal : ℝ≥0) : ℝ≥0∞) = m' := ENNReal.coe_toNNReal hm'
  obtain ⟨d, hd, hu⟩ := hΦ m'.toNNReal τ hτ
  rw [em] at hu
  set d' := min d (1 / 2)
  have hd' : 0 < d' := lt_min hd (by norm_num)
  set ε := d' / (‖f1‖ ^ 2 + ‖f2‖ ^ 2 + 1)
  have hε : 0 < ε := by positivity
  have hfe : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : E →L[ℝ] F), ‖f‖ ^ 2 ≤ ‖f1‖ ^ 2 + ‖f2‖ ^ 2 + 1 → ‖f‖ₑ ^ 2 * ENNReal.ofReal ε ≤ ENNReal.ofReal d' := by
    intro E F _ _ _ _ f hf
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ε]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hf hd'.le
  have hlt1 : ENNReal.ofReal d' < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ((min_le_right _ _).trans_lt (by norm_num))
  have hsum := (D.w2L hM hm4 K hε).add (D.w2R hM K hε)
  rw [add_zero] at hsum
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hsum
  refine (measureReal_mono (show _ ⊆ {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM fun i => (ω.1 i, D.yL K n ω i)) (D.νJ K)} ∪
    {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM (D.yR K n ω)) (D.νR K)} from fun ω hω => ?_)).trans
    (measureReal_union_le _ _)
  by_contra hn
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hn hω
  refine absurd hω (not_lt.2 ?_)
  have w1 := (W2sq_map_le f1 hn.1).trans (hfe f1 (by nlinarith [sq_nonneg ‖f2‖]))
  have w2 := (W2sq_map_le f2 hn.2).trans (hfe f2 (by nlinarith [sq_nonneg ‖f1‖]))
  rw [map_empM hf1] at w1
  rw [map_empM hf2] at w2
  have k1 := moment_of_W2 (w1.trans_lt hlt1)
  have k2 := moment_of_W2 (w2.trans_lt hlt1)
  have g1 : 2 * a + 2 * 1 ≤ m' := by
    simp only [m', mul_one]; gcongr; exact le_self_add
  have g2 : 2 * b + 2 * 1 ≤ m' := by
    simp only [m', mul_one]; gcongr; exact le_add_self
  have g3 : a ≤ m' := le_trans (by rw [two_mul]; exact le_add_right le_self_add) g1
  have g4 : b ≤ m' := le_trans (by rw [two_mul]; exact le_add_right le_self_add) g2
  have pL : IsProbabilityMeasure (D.lawL hT K) :=
    (Measure.isProbabilityMeasure_map_iff hf1.aemeasurable).2 inferInstance
  have pR : IsProbabilityMeasure (D.lawR hT K) :=
    (Measure.isProbabilityMeasure_map_iff hf2.aemeasurable).2 inferInstance
  have hdd : ENNReal.ofReal d' ≤ ENNReal.ofReal d := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  exact hu _ _ _ _ (empM_prob _) pL (empM_prob _) pR (k1.trans g1) g3 (k2.trans g2) g4 (w1.trans hdd) (w2.trans hdd)

end GalFamGen

/-! ### Part 2: Existence of `GalFamGen` and `CvxFamGen` -/

/-- **Existence of a `GalFamGen`** for any `PsiFamHyp ψ` and strongly convex `PsiHyp r`. -/
theorem regGenFam_exists {ψ : Y → ℝ → ℝ} {A κ' B₃ B₄ T α : ℝ}
    (Hψ : PsiFamHyp ψ A κ' B₃ B₄) (hT : 0 < T) (hα : 0 < α)
    {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n) (hNM : ∀ n, (N n : ℝ) = α * M n)
    (PL : Measure Y) [IsProbabilityMeasure PL]
    (hψ1_2 : Integrable (fun y => (iteratedDeriv 1 (ψ y) 0) ^ 2) PL)
    (hψ1_4 : Integrable (fun y => (iteratedDeriv 1 (ψ y) 0) ^ 4) PL)
    {r : ℝ → ℝ} {Ar κr Cr3 Cr4 : ℝ} (Hr : PsiHyp r Ar κr Cr3 Cr4) :
    ∃ D : GalFamGen ψ (iteratedDeriv 1 r) T α PL N M, ∀ K,
      D.FL K = sideLGen Hψ hT Hr.inv_pos (Kg := K + 1) ∧
      D.FR K = sideRreg Hr T Hψ.hA hT (Kg := K + 1) := by
  let Q : ℕ → ∀ n, Est.Consts (Fin (N n)) (Fin (M n)) := fun K n =>
    mkQ (c₃ := max (c3L T B₃ (Kg := K + 1)) (c3R (Kg := K + 1) T Cr3))
      (c₄ := max (c4L T B₄ (Kg := K + 1)) (c4R (Kg := K + 1) T Cr4))
      (lt_min Hr.inv_pos (one_div_pos.2 Hψ.hA))
      (le_max_of_le_left ((Hψ.pt 0).c3L_nonneg hT.le (Kg := K + 1)))
      (le_max_of_le_left ((Hψ.pt 0).c4L_nonneg hT.le (Kg := K + 1))) hα (hN n) (hNM n)
  have h2abs : Integrable (fun ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ 2) PL := by
    simpa only [sq_abs] using hψ1_2
  have HP : ∀ K, PopHyp (Q K 0) (sideLGen Hψ hT Hr.inv_pos (Kg := K + 1))
      (sideRreg Hr T Hψ.hA hT (Kg := K + 1)) PL (Measure.dirac ()) := fun K =>
    popHypRegGen Hr T Hψ hT (Q K 0) rfl (le_max_left _ _) (le_max_left _ _)
      (le_max_right _ _) (le_max_right _ _) (mkQ_ok _ _ _ _ _ _) PL h2abs
  have h4L : ∀ K, Integrable (fun ξ => ‖(sideLGen Hψ hT Hr.inv_pos (Kg := K + 1)).g ξ 0‖ ^ 4) PL := fun K => by
    have hcont : Continuous fun ξ : Y => ‖(sideLGen Hψ hT Hr.inv_pos (Kg := K + 1)).g ξ 0‖ ^ 4 :=
      ((sideLGen Hψ hT Hr.inv_pos (Kg := K + 1)).hcont.comp (continuous_id.prodMk continuous_const)).norm.pow 4
    set CK : ℝ := T * (‖∫ s in (0 : ℝ)..1, Phi (Kg := K + 1) T Sum.inr s‖ +
        ‖∫ s in (0 : ℝ)..1, Phi (Kg := K + 1) T Sum.inl s‖)
    have hCK : 0 ≤ CK := by positivity
    refine (hψ1_4.const_mul (CK ^ 4)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := norm_gLGen_zero_le Hψ hT Hr.inv_pos (Kg := K + 1) ξ
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 4
    have ea : |iteratedDeriv 1 (ψ ξ) 0| ^ 4 = (iteratedDeriv 1 (ψ ξ) 0) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [mul_pow, ea] at h2
    exact h2
  have hS := fun K => popSol_exists (HP K)
  let S := fun K => (hS K).some
  exact ⟨{
    Q := Q
    same := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    hα := fun _ => rfl
    FL := fun K => sideLGen Hψ hT Hr.inv_pos (Kg := K + 1)
    FR := fun K => sideRreg Hr T Hψ.hA hT (Kg := K + 1)
    H := HP
    S := S
    hgL := fun _ => rfl
    hgR := fun K => rpair_reg (Hr.cont 1 (by norm_num)) hT
    h4L := h4L
    h4R := fun K => hg4Rreg Hr (Hψ.pt 0) hT }, fun _ => ⟨rfl, rfl⟩⟩

/-- The Galerkin problems of the regularised general-loss problems, at all `(ε, δ, K, n)`. -/
abbrev CvxFamGen {ℓ : Y → ℝ → ℝ} {A B₃ B₄ : ℝ} (Hl : GenLossHyp ℓ A B₃ B₄) (r : ℝ → ℝ)
    (T α : ℝ) (PL : Measure Y) (N M : ℕ → ℕ) : Type _ :=
  ∀ e : Idx, GalFamGen (psiGenD Hl e.hδ) (iteratedDeriv 1 (regl r e.ε)) T α PL N M

/-- **The fixed points exist for every `(ε, δ, K)`** for any smooth convex parametric loss
`GenLossHyp ℓ A B₃ B₄` and merely convex regulariser `LossHyp r L C₃ C₄`. -/
theorem convexGenFam_exists {ℓ : Y → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
    {T : ℝ} (hT : 0 < T) {α : ℝ} (hα : 0 < α)
    {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n) (hNM : ∀ n, (N n : ℝ) = α * M n)
    (PL : Measure Y) [IsProbabilityMeasure PL]
    (hgp2 : Integrable (fun y => (iteratedDeriv 1 (ℓ y) 0) ^ 2) PL)
    (hgp4 : Integrable (fun y => (iteratedDeriv 1 (ℓ y) 0) ^ 4) PL) :
    ∃ D : CvxFamGen Hl r T α PL N M, ∀ e K,
      (D e).FL K = sideLGen (psiGenD_famHyp Hl e.hδ) hT (Hr.reg e.hε).inv_pos (Kg := K + 1) ∧
      (D e).FR K = sideRreg (Hr.reg e.hε) T (psiGenD_famHyp Hl e.hδ).hA hT (Kg := K + 1) := by
  have hex : ∀ e : Idx, ∃ D : GalFamGen (psiGenD Hl e.hδ) (iteratedDeriv 1 (regl r e.ε)) T α PL N M,
      ∀ K, D.FL K = sideLGen (psiGenD_famHyp Hl e.hδ) hT (Hr.reg e.hε).inv_pos (Kg := K + 1) ∧
        D.FR K = sideRreg (Hr.reg e.hε) T (psiGenD_famHyp Hl e.hδ).hA hT (Kg := K + 1) := fun e => by
    have hψ1_2 : Integrable (fun y => (iteratedDeriv 1 (psiGenD Hl e.hδ y) 0) ^ 2) PL := by
      have hc : Continuous fun y : Y => (iteratedDeriv 1 (psiGenD Hl e.hδ y) 0) ^ 2 :=
        ((psiGenD_famHyp Hl e.hδ).c1.comp (f := fun y : Y => (y, (0 : ℝ))) (continuous_id.prodMk continuous_const)).pow 2
      refine (hgp2.const_mul (1 / e.δ ^ 2)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := abs_psiGenD_deriv1_zero_le Hl e.hδ y
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, div_pow, sq_abs] at h2
      linarith [show (iteratedDeriv 1 (ℓ y) 0) ^ 2 / e.δ ^ 2 = 1 / e.δ ^ 2 * (iteratedDeriv 1 (ℓ y) 0) ^ 2 by ring]
    have hψ1_4 : Integrable (fun y => (iteratedDeriv 1 (psiGenD Hl e.hδ y) 0) ^ 4) PL := by
      have hc : Continuous fun y : Y => (iteratedDeriv 1 (psiGenD Hl e.hδ y) 0) ^ 4 :=
        ((psiGenD_famHyp Hl e.hδ).c1.comp (f := fun y : Y => (y, (0 : ℝ))) (continuous_id.prodMk continuous_const)).pow 4
      refine (hgp4.const_mul (1 / e.δ ^ 4)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 := abs_psiGenD_deriv1_zero_le Hl e.hδ y
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 4
      have ea : ∀ a : ℝ, |a| ^ 4 = a ^ 4 := fun a => by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
      rw [ea, div_pow, ea] at h2
      linarith [show (iteratedDeriv 1 (ℓ y) 0) ^ 4 / e.δ ^ 4 = 1 / e.δ ^ 4 * (iteratedDeriv 1 (ℓ y) 0) ^ 4 by ring]
    exact regGenFam_exists (psiGenD_famHyp Hl e.hδ) hT hα hN hNM PL hψ1_2 hψ1_4 (Hr.reg e.hε)
  exact ⟨fun e => (hex e).choose, fun e K => (hex e).choose_spec K⟩

/-! ### Part 3: Good event and uniform-in-`n` bounds for general parametric losses -/

/-- The good event on `Ωc`: `‖X‖ ≤ √α + 2`, `avg ξ² ≤ m_ξ`, `avg ℓ'(ξ, 0)² ≤ m_g`. -/
def goodGen (α : ℝ) (PL : Measure Y) (ℓ : Y → ℝ → ℝ) (N M : ℕ) : Set (ΩcY (Fin N) (Fin M) Y) :=
  {ω | OpB (Xm ω) (√α + 2) ∧
    ∑ i, ‖ω.1 i‖ ^ 2 ≤ ((∫ ξ, ‖ξ‖ ^ 2 ∂PL) + 1) * N ∧
    ∑ i, (iteratedDeriv 1 (ℓ (ω.1 i)) 0) ^ 2 ≤ ((∫ ξ, (iteratedDeriv 1 (ℓ ξ) 0) ^ 2 ∂PL) + 1) * N}

/-- The good event has probability `→ 1`. -/
lemma goodGen_tendsto {α : ℝ} (hα : 0 < α) {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n)
    (hNM : ∀ n, (N n : ℝ) = α * M n) (hM : Tendsto M atTop atTop)
    {PL : Measure Y} [IsProbabilityMeasure PL]
    {ℓ : Y → ℝ → ℝ} (hc1 : Continuous fun y : Y => iteratedDeriv 1 (ℓ y) 0)
    (hm4 : Integrable (fun ξ : Y => ‖ξ‖ ^ 4) PL)
    (hgp4 : Integrable (fun ξ : Y => (iteratedDeriv 1 (ℓ ξ) 0) ^ 4) PL) :
    Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real (goodGen α PL ℓ (N n) (M n))ᶜ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real {ω | ¬OpB (Xm ω) (√α + 2)}) atTop (𝓝 0) :=
    opB_tendsto hα N M hNM hM PL
  have hN_top : Tendsto (fun n => (N n : ℝ)) atTop atTop := by
    have := (tendsto_natCast_atTop_atTop.comp hM).const_mul_atTop hα
    exact this.congr fun n => (hNM n).symm
  have hlln : ∀ {f : Y → ℝ}, Continuous f → Integrable (fun ξ => (f ξ) ^ 4) PL →
      Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | ¬(∑ i, (f (ω.1 i)) ^ 2 ≤ ((∫ ξ, (f ξ) ^ 2 ∂PL) + 1) * N n)}) atTop (𝓝 0) := by
    intro f hf hf4
    have hmem : MemLp (fun ξ => (f ξ) ^ 2) 2 PL := by
      refine (memLp_two_iff_integrable_sq_norm (hf.pow 2).aestronglyMeasurable).2 ?_
      refine hf4.congr (Eventually.of_forall fun ξ => ?_)
      show (f ξ) ^ 4 = ‖(f ξ) ^ 2‖ ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]; ring
    have hlim : Tendsto (fun n => variance (fun ξ => (f ξ) ^ 2) PL / (N n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN_top
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hlim
    have hNp : (0 : ℝ) < N n := Nat.cast_pos.2 (hN n)
    have hsub : {ω : ΩcY (Fin (N n)) (Fin (M n)) Y | ¬(∑ i, (f (ω.1 i)) ^ 2 ≤ ((∫ ξ, (f ξ) ^ 2 ∂PL) + 1) * N n)} ⊆
        {ω | (1 : ℝ) ≤ |((N n : ℝ)⁻¹ * ∑ i, (f (ω.1 i)) ^ 2) - ∫ ξ, (f ξ) ^ 2 ∂PL|} := fun ω hω => by
      simp only [mem_setOf_eq, not_le] at hω ⊢
      have hgt : (∫ ξ, (f ξ) ^ 2 ∂PL) + 1 < (N n : ℝ)⁻¹ * ∑ i, (f (ω.1 i)) ^ 2 := by
        rw [inv_mul_eq_div, lt_div_iff₀ hNp]; exact hω
      exact (le_abs_self _).trans' (by linarith)
    refine (measureReal_mono hsub).trans ?_
    have hfst : (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | (1 : ℝ) ≤ |((N n : ℝ)⁻¹ * ∑ i, (f (ω.1 i)) ^ 2) - ∫ ξ, (f ξ) ^ 2 ∂PL|} =
        (Measure.pi fun _ : Fin (N n) => PL).real
        {w | (1 : ℝ) ≤ |((N n : ℝ)⁻¹ * ∑ i, (f (w i)) ^ 2) - ∫ ξ, (f ξ) ^ 2 ∂PL|} := by
      have hm : MeasurableSet {w : Fin (N n) → Y |
          (1 : ℝ) ≤ |((N n : ℝ)⁻¹ * ∑ i, (f (w i)) ^ 2) - ∫ ξ, (f ξ) ^ 2 ∂PL|} :=
        (isClosed_le continuous_const
          (((continuous_const.mul (continuous_finsetSum _ fun i _ => (hf.comp (continuous_apply i)).pow 2)).sub
            continuous_const).abs)).measurableSet
      rw [measureReal_def, measureReal_def]
      congr 1
      have := measurePreserving_fst (μ := Measure.pi fun _ : Fin (N n) => PL)
        (ν := Measure.pi fun _ : Fin (N n) × Fin (M n) => gaussianReal 0 1)
      exact this.measure_preimage hm.nullMeasurableSet
    rw [hfst]
    have : Nonempty (Fin (N n)) := ⟨⟨0, hN n⟩⟩
    have hch := lln_cheb (τ := Fin (N n)) (P := PL) (Y := fun ξ => (f ξ) ^ 2) hmem (c := 1) one_pos
    rw [Fintype.card_fin, one_pow, mul_one] at hch
    rw [measureReal_def]
    exact (ENNReal.toReal_mono (by simp) hch).trans (by
      rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) hNp.le)])
  have h2 := hlln continuous_norm hm4
  have h3 := hlln hc1 hgp4
  have hsum : Tendsto (fun n =>
      (Pc (Fin (N n)) (Fin (M n)) PL).real {ω | ¬OpB (Xm ω) (√α + 2)} +
      (Pc (Fin (N n)) (Fin (M n)) PL).real {ω | ¬(∑ i, ‖ω.1 i‖ ^ 2 ≤ ((∫ ξ, ‖ξ‖ ^ 2 ∂PL) + 1) * N n)} +
      (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | ¬(∑ i, (iteratedDeriv 1 (ℓ (ω.1 i)) 0) ^ 2 ≤ ((∫ ξ, (iteratedDeriv 1 (ℓ ξ) 0) ^ 2 ∂PL) + 1) * N n)})
      atTop (𝓝 0) := by
    simpa using (h1.add h2).add h3
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hsum
  have hsub : (goodGen α PL ℓ (N n) (M n))ᶜ ⊆
      ({ω | ¬OpB (Xm ω) (√α + 2)} ∪ {ω | ¬(∑ i, ‖ω.1 i‖ ^ 2 ≤ ((∫ ξ, ‖ξ‖ ^ 2 ∂PL) + 1) * N n)}) ∪
      {ω | ¬(∑ i, (iteratedDeriv 1 (ℓ (ω.1 i)) 0) ^ 2 ≤ ((∫ ξ, (iteratedDeriv 1 (ℓ ξ) 0) ^ 2 ∂PL) + 1) * N n)} := by
    intro ω hω
    simp only [goodGen, mem_compl_iff, mem_setOf_eq, mem_union, not_and] at hω ⊢
    by_cases a : OpB (Xm ω) (√α + 2)
    · by_cases b : ∑ i, ‖ω.1 i‖ ^ 2 ≤ ((∫ ξ, ‖ξ‖ ^ 2 ∂PL) + 1) * N n
      · exact Or.inr (hω a b)
      · exact Or.inl (Or.inr b)
    · exact Or.inl (Or.inl a)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))

/-- `‖Xclm X‖ ≤ s` from `OpB X s`. -/
lemma opNorm_Xclm_le {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → κ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hX : OpB X s) : ‖Xclm X‖ ≤ s := by
  refine ContinuousLinearMap.opNorm_le_bound _ hs fun w => ?_
  have hsq : ‖Xclm X w‖ ^ 2 ≤ (s * ‖w‖) ^ 2 := by
    rw [nsq]
    exact Xw_le hs hX w
  exact le_of_sq_le_sq hsq (by positivity)

/-- `‖(Xclm X)† u‖ ≤ ‖Xclm X‖ * ‖u‖` via Cauchy–Schwarz (avoids `LinearIsometryEquiv.norm_map` whnf). -/
private lemma norm_adjoint_Xclm_le {ι κ : Type*} [Fintype ι] [Fintype κ] (X : ι → κ → ℝ)
    (u : EuclideanSpace ℝ ι) : ‖(ContinuousLinearMap.adjoint (Xclm X)) u‖ ≤ ‖Xclm X‖ * ‖u‖ := by
  set v := (ContinuousLinearMap.adjoint (Xclm X)) u
  rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv0
  · rw [← hv0]; positivity
  · have h1 : ‖v‖ ^ 2 = ⟪v, v⟫ := (real_inner_self_eq_norm_sq v).symm
    have h2 : ⟪v, v⟫ = ⟪u, Xclm X v⟫ := ContinuousLinearMap.adjoint_inner_left (Xclm X) v u
    have h3 : ⟪u, Xclm X v⟫ ≤ ‖u‖ * ‖Xclm X v‖ := real_inner_le_norm u (Xclm X v)
    have h4 : ‖Xclm X v‖ ≤ ‖Xclm X‖ * ‖v‖ := (Xclm X).le_opNorm v
    have h5 : ‖v‖ * ‖v‖ ≤ (‖Xclm X‖ * ‖u‖) * ‖v‖ := by
      have : ‖u‖ * ‖Xclm X v‖ ≤ ‖u‖ * (‖Xclm X‖ * ‖v‖) := mul_le_mul_of_nonneg_left h4 (norm_nonneg u)
      nlinarith
    exact le_of_mul_le_mul_right h5 hv0

/-- `‖GGen ℓ r X y 0‖² ≤ 2 (s² ∑_i ℓ'(y_i, 0)² + p r'(0)²)` when `OpB X s`. -/
lemma norm_GGen_zero_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ] {ℓ : Y → ℝ → ℝ} {r : ℝ → ℝ}
    {X : ι → κ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hX : OpB X s) (y : ι → Y) :
    ‖GGen ℓ r X y 0‖ ^ 2 ≤
      2 * (s ^ 2 * (∑ i, (iteratedDeriv 1 (ℓ (y i)) 0) ^ 2) + (Fintype.card κ : ℝ) * (iteratedDeriv 1 r 0) ^ 2) := by
  set a : EuclideanSpace ℝ κ := (ContinuousLinearMap.adjoint (Xclm X)) (vGen ℓ y (Xclm X 0))
  set b : EuclideanSpace ℝ κ := WithLp.toLp 2 fun _ : κ => iteratedDeriv 1 r 0
  have h1 : ‖a‖ ≤ s * ‖vGen ℓ y 0‖ := by
    have ha : a = (ContinuousLinearMap.adjoint (Xclm X)) (vGen ℓ y 0) := by simp [a]
    rw [ha]
    exact (norm_adjoint_Xclm_le X _).trans (mul_le_mul_of_nonneg_right (opNorm_Xclm_le hs hX) (norm_nonneg _))
  have h2 : ‖b‖ ^ 2 = (Fintype.card κ : ℝ) * (iteratedDeriv 1 r 0) ^ 2 := by
    simp only [b, nsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 : ‖vGen ℓ y 0‖ ^ 2 = ∑ i, (iteratedDeriv 1 (ℓ (y i)) 0) ^ 2 := by
    rw [nsq]; rfl
  have htri : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have hn := norm_add_le a b
    have hsq := pow_le_pow_left₀ (norm_nonneg (a + b)) hn 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have h1sq : ‖a‖ ^ 2 ≤ s ^ 2 * ∑ i, (iteratedDeriv 1 (ℓ (y i)) 0) ^ 2 := by
    rw [← h3, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have heq : GGen ℓ r X y 0 = a + b := rfl
  rw [heq]
  linarith

/-! ### Part 4: Galerkin rate for all four trajectories of the regularised general-loss flow -/

section RateGen

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The unregularised gradient flow predicate for `ΦGen ℓ r X y`. -/
def IsGFGen (ℓ : Y → ℝ → ℝ) (r : ℝ → ℝ) (X : ι → κ → ℝ) (y : ι → Y)
    (w : ℝ → EuclideanSpace ℝ κ) : Prop :=
  w 0 = 0 ∧ ∀ t, HasDerivAt w (-GGen ℓ r X y (w t)) t

/-- The regularised dual field `v_{δ}(w) = vGen ℓ y (Xw) + δ • Xw`. -/
noncomputable def vGenReg (ℓ : Y → ℝ → ℝ) (δ : ℝ) (X : ι → κ → ℝ) (y : ι → Y)
    (w : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  vGen ℓ y (Xclm X w) + δ • Xclm X w

/-- The regularised gradient field `G_{ε,δ}(w) = GGen ℓ r X y w + ε • w + δ • Xᵀ X w`. -/
noncomputable def GGenReg (ℓ : Y → ℝ → ℝ) (r : ℝ → ℝ) (ε δ : ℝ) (X : ι → κ → ℝ) (y : ι → Y)
    (w : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  GGen ℓ r X y w + ε • w + δ • (ContinuousLinearMap.adjoint (Xclm X)) (Xclm X w)

private lemma adjoint_Xclm_apply (X : ι → κ → ℝ) (u : EuclideanSpace ℝ ι) (j : κ) :
    (ContinuousLinearMap.adjoint (Xclm X) u) j = ∑ i, X i j * u i := by
  have h1 := ContinuousLinearMap.adjoint_inner_left (Xclm X) (EuclideanSpace.single j (1 : ℝ)) u
  have h2 : ⟪(ContinuousLinearMap.adjoint (Xclm X)) u, EuclideanSpace.single j (1 : ℝ)⟫ =
      (ContinuousLinearMap.adjoint (Xclm X) u) j := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  have h3 : ⟪u, Xclm X (EuclideanSpace.single j (1 : ℝ))⟫ = ∑ i, X i j * u i := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hx : (Xclm X (EuclideanSpace.single j (1 : ℝ))) i = X i j := by
      simp [Xclm, Pi.single_apply]
    rw [hx, mul_comm]
  rw [← h2, h1, h3]

private lemma GGenReg_eq_grad {ℓ : Y → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ ε δ : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄) (X : ι → κ → ℝ) (y : ι → Y)
    (w : EuclideanSpace ℝ κ) (j : κ) :
    GGenReg ℓ r ε δ X y w j =
      ∑ i, X i j * vGenReg ℓ δ X y w i + iteratedDeriv 1 (regl r ε) (w j) := by
  have hr1 : iteratedDeriv 1 (regl r ε) (w j) = iteratedDeriv 1 r (w j) + ε * w j :=
    congrFun (Hr.reg1 ε) (w j)
  simp only [GGenReg, GGen, vGenReg, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    adjoint_Xclm_apply, hr1, mul_add, Finset.sum_add_distrib]
  have hs : δ * ∑ i, X i j * (Xclm X w) i = ∑ i, X i j * (δ * (Xclm X w) i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  linarith

private lemma vGenReg_eq {ℓ : Y → ℝ → ℝ} {A B₃ B₄ δ : ℝ} (Hl : GenLossHyp ℓ A B₃ B₄)
    (X : ι → κ → ℝ) (y : ι → Y) (w : EuclideanSpace ℝ κ) (i : ι) :
    vGenReg ℓ δ X y w i = iteratedDeriv 1 (regl (ℓ (y i)) δ) (∑ j, X i j * w j) := by
  have hx : (Xclm X w) i = ∑ j, X i j * w j := rfl
  have hl1 := congrFun ((Hl.pt (y i)).reg1 δ) (∑ j, X i j * w j)
  simp only [vGenReg, vGen, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, hl1]

private lemma contDiff_vGenReg {ℓ : Y → ℝ → ℝ} {A B₃ B₄ δ : ℝ} (Hl : GenLossHyp ℓ A B₃ B₄)
    (X : ι → κ → ℝ) (y : ι → Y) : ContDiff ℝ 1 (vGenReg ℓ δ X y) := by
  have hv : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ κ => vGen ℓ y (Xclm X w)) := by
    have e : (fun w : EuclideanSpace ℝ κ => vGen ℓ y (Xclm X w)) =
        fun w => ∑ i : ι, iteratedDeriv 1 (ℓ (y i)) ((Xclm X w) i) • EuclideanSpace.single i (1 : ℝ) := by
      funext w; ext i; simp [vGen, Pi.single_apply]
    rw [e]
    exact ContDiff.sum fun i _ =>
      ((Hl.pt (y i)).cd1.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (Xclm X)).contDiff).smul contDiff_const
  exact hv.add ((contDiff_const (c := δ)).smul (Xclm X).contDiff)

private lemma contDiff_GGenReg {ℓ : Y → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ ε δ : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄) (X : ι → κ → ℝ) (y : ι → Y) :
    ContDiff ℝ 1 (GGenReg ℓ r ε δ X y) := by
  have hv := contDiff_vGenReg Hl (δ := δ) X y
  have hr : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ κ => WithLp.toLp 2 fun j : κ => iteratedDeriv 1 (regl r ε) (w j)) := by
    have e : (fun w : EuclideanSpace ℝ κ => WithLp.toLp 2 fun j : κ => iteratedDeriv 1 (regl r ε) (w j)) =
        fun w => ∑ j : κ, iteratedDeriv 1 (regl r ε) (w j) • EuclideanSpace.single j (1 : ℝ) := by
      funext w; ext j; simp [Pi.single_apply]
    rw [e]
    have hrc : ContDiff ℝ 1 (iteratedDeriv 1 (regl r ε)) := by
      rw [Hr.reg1 ε]
      exact Hr.cd1.add (contDiff_const.mul contDiff_id)
    exact ContDiff.sum fun j _ =>
      (hrc.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).smul contDiff_const
  have e : GGenReg ℓ r ε δ X y = fun w =>
      (ContinuousLinearMap.adjoint (Xclm X)) (vGenReg ℓ δ X y w) +
      (WithLp.toLp 2 fun j : κ => iteratedDeriv 1 (regl r ε) (w j)) := by
    funext w; ext j
    simp only [GGenReg_eq_grad Hl Hr X y, PiLp.add_apply, adjoint_Xclm_apply]
  rw [e]
  exact ((ContinuousLinearMap.adjoint (Xclm X)).contDiff.comp hv).add hr

private lemma vGenReg_lip {ℓ : Y → ℝ → ℝ} {A B₃ B₄ δ s : ℝ} (Hl : GenLossHyp ℓ A B₃ B₄)
    (hδ : 0 < δ) (hs : 0 ≤ s) {X : ι → κ → ℝ} (hX : OpB X s) (y : ι → Y) (w w' : EuclideanSpace ℝ κ) :
    ‖vGenReg ℓ δ X y w - vGenReg ℓ δ X y w'‖ ≤ (A + δ) * s * ‖w - w'‖ := by
  have hA := Hl.hA
  have hsq : ‖vGenReg ℓ δ X y w - vGenReg ℓ δ X y w'‖ ^ 2 ≤ ((A + δ) * s * ‖w - w'‖) ^ 2 := by
    rw [nsq, mul_pow, mul_pow]
    have hXw : ∑ i, (∑ j, X i j * (w - w') j) ^ 2 ≤ s ^ 2 * ‖w - w'‖ ^ 2 := by
      have := Xw_le hs hX (w - w')
      rwa [mul_pow] at this
    calc ∑ i, (vGenReg ℓ δ X y w - vGenReg ℓ δ X y w') i ^ 2
        ≤ ∑ i, ((A + δ) ^ 2 * (∑ j, X i j * (w - w') j) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [PiLp.sub_apply, vGenReg_eq Hl X y]
          have hl := ((Hl.pt (y i)).reg hδ).ml.lip (∑ j, X i j * w j) (∑ j, X i j * w' j)
          have he : ∑ j, X i j * w j - ∑ j, X i j * w' j = ∑ j, X i j * (w - w') j := by
            simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
          rw [he] at hl
          have h2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
          rwa [sq_abs, mul_pow, sq_abs] at h2
      _ = (A + δ) ^ 2 * ∑ i, (∑ j, X i j * (w - w') j) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ (A + δ) ^ 2 * (s ^ 2 * ‖w - w'‖ ^ 2) := mul_le_mul_of_nonneg_left hXw (sq_nonneg _)
      _ = (A + δ) ^ 2 * s ^ 2 * ‖w - w'‖ ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

private lemma GGenReg_lip {ℓ : Y → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ ε δ s : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄) (hε : 0 < ε) (hδ : 0 < δ)
    (hs : 0 ≤ s) {X : ι → κ → ℝ} (hX : OpB X s) (y : ι → Y) (w w' : EuclideanSpace ℝ κ) :
    ‖GGenReg ℓ r ε δ X y w - GGenReg ℓ r ε δ X y w'‖ ≤ ((A + δ) * s ^ 2 + (L + ε)) * ‖w - w'‖ := by
  have hA := Hl.hA; have hL := Hr.hA
  have hv := vGenReg_lip Hl hδ hs hX y w w'
  have h1 : ‖(ContinuousLinearMap.adjoint (Xclm X)) (vGenReg ℓ δ X y w - vGenReg ℓ δ X y w')‖ ≤
      (A + δ) * s ^ 2 * ‖w - w'‖ := by
    calc ‖(ContinuousLinearMap.adjoint (Xclm X)) (vGenReg ℓ δ X y w - vGenReg ℓ δ X y w')‖
        ≤ ‖Xclm X‖ * ‖vGenReg ℓ δ X y w - vGenReg ℓ δ X y w'‖ := norm_adjoint_Xclm_le X _
      _ ≤ s * ((A + δ) * s * ‖w - w'‖) := mul_le_mul (opNorm_Xclm_le hs hX) hv (norm_nonneg _) hs
      _ = (A + δ) * s ^ 2 * ‖w - w'‖ := by ring
  have h2 : ‖(WithLp.toLp 2 fun j : κ => iteratedDeriv 1 (regl r ε) (w j) -
      iteratedDeriv 1 (regl r ε) (w' j) : EuclideanSpace ℝ κ)‖ ≤ (L + ε) * ‖w - w'‖ := by
    have hsq : ‖(WithLp.toLp 2 fun j : κ => iteratedDeriv 1 (regl r ε) (w j) -
        iteratedDeriv 1 (regl r ε) (w' j) : EuclideanSpace ℝ κ)‖ ^ 2 ≤ ((L + ε) * ‖w - w'‖) ^ 2 := by
      rw [nsq, mul_pow, nsq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hl := (Hr.reg hε).ml.lip (w j) (w' j)
      have h2' := pow_le_pow_left₀ (abs_nonneg _) hl 2
      rwa [sq_abs, mul_pow, sq_abs] at h2'
    exact le_of_sq_le_sq hsq (by positivity)
  have e : GGenReg ℓ r ε δ X y w - GGenReg ℓ r ε δ X y w' =
      (ContinuousLinearMap.adjoint (Xclm X)) (vGenReg ℓ δ X y w - vGenReg ℓ δ X y w') +
      (WithLp.toLp 2 fun j : κ => iteratedDeriv 1 (regl r ε) (w j) - iteratedDeriv 1 (regl r ε) (w' j)) := by
    ext j
    simp only [PiLp.sub_apply, PiLp.add_apply, GGenReg_eq_grad Hl Hr X y, map_sub, adjoint_Xclm_apply]
    ring
  rw [e]
  calc ‖_‖ ≤ _ := norm_add_le _ _
    _ ≤ (A + δ) * s ^ 2 * ‖w - w'‖ + (L + ε) * ‖w - w'‖ := add_le_add h1 h2
    _ = ((A + δ) * s ^ 2 + (L + ε)) * ‖w - w'‖ := by ring

private lemma lip_neg_GGen {ℓ : Y → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄) (X : ι → κ → ℝ) (y : ι → Y) :
    LipschitzWith (A * ‖Xclm X‖ ^ 2 + L).toNNReal (fun w => -GGen ℓ r X y w) := by
  have hA := Hl.hA; have hL := Hr.hA
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [dist_eq_norm, dist_eq_norm, neg_sub_neg, norm_sub_rev, Real.coe_toNNReal _ (by positivity)]
  have hv_lip : ‖vGen ℓ y (Xclm X u) - vGen ℓ y (Xclm X v)‖ ≤ A * ‖Xclm X u - Xclm X v‖ := by
    have hsq : ‖vGen ℓ y (Xclm X u) - vGen ℓ y (Xclm X v)‖ ^ 2 ≤ (A * ‖Xclm X u - Xclm X v‖) ^ 2 := by
      rw [nsq, mul_pow, nsq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [PiLp.sub_apply, vGen]
      have hl := (Hl.pt (y i)).ml.lip ((Xclm X u) i) ((Xclm X v) i)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
      rwa [sq_abs, mul_pow, sq_abs] at h2
    exact le_of_sq_le_sq hsq (by positivity)
  have hr_lip : ‖(WithLp.toLp 2 fun j => iteratedDeriv 1 r (u j)) -
      (WithLp.toLp 2 fun j => iteratedDeriv 1 r (v j))‖ ≤ L * ‖u - v‖ := by
    have hsq : ‖(WithLp.toLp 2 fun j => iteratedDeriv 1 r (u j)) -
        (WithLp.toLp 2 fun j => iteratedDeriv 1 r (v j))‖ ^ 2 ≤ (L * ‖u - v‖) ^ 2 := by
      rw [nsq, mul_pow, nsq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [PiLp.sub_apply]
      have hl := Hr.ml.lip (u j) (v j)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
      rwa [sq_abs, mul_pow, sq_abs] at h2
    exact le_of_sq_le_sq hsq (by positivity)
  have h1 : ‖(ContinuousLinearMap.adjoint (Xclm X)) (vGen ℓ y (Xclm X u) - vGen ℓ y (Xclm X v))‖ ≤
      A * ‖Xclm X‖ ^ 2 * ‖u - v‖ := by
    calc _ ≤ ‖Xclm X‖ * ‖vGen ℓ y (Xclm X u) - vGen ℓ y (Xclm X v)‖ := norm_adjoint_Xclm_le X _
      _ ≤ ‖Xclm X‖ * (A * (‖Xclm X‖ * ‖u - v‖)) := by
          refine mul_le_mul_of_nonneg_left (hv_lip.trans ?_) (norm_nonneg _)
          rw [← map_sub]; exact mul_le_mul_of_nonneg_left ((Xclm X).le_opNorm _) hA
      _ = A * ‖Xclm X‖ ^ 2 * ‖u - v‖ := by ring
  have esub : GGen ℓ r X y u - GGen ℓ r X y v =
      (ContinuousLinearMap.adjoint (Xclm X)) (vGen ℓ y (Xclm X u) - vGen ℓ y (Xclm X v)) +
      ((WithLp.toLp 2 fun j => iteratedDeriv 1 r (u j)) -
        (WithLp.toLp 2 fun j => iteratedDeriv 1 r (v j))) := by
    simp only [GGen, map_sub]; abel
  rw [esub]
  calc ‖_‖ ≤ _ := norm_add_le _ _
    _ ≤ A * ‖Xclm X‖ ^ 2 * ‖u - v‖ + L * ‖u - v‖ := add_le_add h1 hr_lip
    _ = (A * ‖Xclm X‖ ^ 2 + L) * ‖u - v‖ := by ring

private lemma GGenReg_mono {ℓ : Y → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ ε δ : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄) (hε : 0 < ε) (hδ : 0 < δ)
    (X : ι → κ → ℝ) (y : ι → Y) (w w' : EuclideanSpace ℝ κ) :
    0 ≤ ⟪GGenReg ℓ r ε δ X y w - GGenReg ℓ r ε δ X y w', w - w'⟫ := by
  have hv : 0 ≤ ∑ i, (vGenReg ℓ δ X y w i - vGenReg ℓ δ X y w' i) * (∑ j, X i j * (w - w') j) := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [vGenReg_eq Hl X y w i, vGenReg_eq Hl X y w' i]
    have he : ∑ j, X i j * (w - w') j = ∑ j, X i j * w j - ∑ j, X i j * w' j := by
      simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [he]
    have hm := ((Hl.pt (y i)).reg hδ).ml.mono (∑ j, X i j * w j) (∑ j, X i j * w' j)
    exact (by positivity : 0 ≤ 1 / (1 / δ) * (∑ j, X i j * w j - ∑ j, X i j * w' j) ^ 2).trans hm
  have hr : 0 ≤ ∑ j, (iteratedDeriv 1 (regl r ε) (w j) - iteratedDeriv 1 (regl r ε) (w' j)) * (w j - w' j) := by
    refine Finset.sum_nonneg fun j _ => ?_
    have hm := (Hr.reg hε).ml.mono (w j) (w' j)
    exact (by positivity : 0 ≤ 1 / (1 / ε) * (w j - w' j) ^ 2).trans hm
  have heq : ⟪GGenReg ℓ r ε δ X y w - GGenReg ℓ r ε δ X y w', w - w'⟫ =
      (∑ i, (vGenReg ℓ δ X y w i - vGenReg ℓ δ X y w' i) * (∑ j, X i j * (w - w') j)) +
      (∑ j, (iteratedDeriv 1 (regl r ε) (w j) - iteratedDeriv 1 (regl r ε) (w' j)) * (w j - w' j)) := by
    rw [inner_sum]
    have hswap : ∑ i, (vGenReg ℓ δ X y w i - vGenReg ℓ δ X y w' i) * (∑ j, X i j * (w - w') j) =
        ∑ j, (∑ i, X i j * (vGenReg ℓ δ X y w i - vGenReg ℓ δ X y w' i)) * (w j - w' j) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [PiLp.sub_apply]; ring
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.sub_apply, GGenReg_eq_grad Hl Hr X y, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [heq]
  exact add_nonneg hv hr

/-- The BEN path `(a = w', v, v, -w)` of the regularised general-loss flow. -/
private noncomputable def gfGenPath (ℓ : Y → ℝ → ℝ) (r : ℝ → ℝ) (ε δ : ℝ) (X : ι → κ → ℝ) (y : ι → Y)
    (w : ℝ → EuclideanSpace ℝ κ) : Path ι κ where
  a j t := -GGenReg ℓ r ε δ X y (w t) j
  v2 i t := vGenReg ℓ δ X y (w t) i
  v1 i t := vGenReg ℓ δ X y (w t) i
  ρ j t := -w t j

/-- Time derivatives of `gfGenPath`. -/
private noncomputable def gfGenD (ℓ : Y → ℝ → ℝ) (r : ℝ → ℝ) (ε δ : ℝ) (X : ι → κ → ℝ) (y : ι → Y)
    (w : ℝ → EuclideanSpace ℝ κ) : Path ι κ where
  a j t := -(fderiv ℝ (GGenReg ℓ r ε δ X y) (w t) (-GGenReg ℓ r ε δ X y (w t))) j
  v2 i t := (fderiv ℝ (vGenReg ℓ δ X y) (w t) (-GGenReg ℓ r ε δ X y (w t))) i
  v1 i t := (fderiv ℝ (vGenReg ℓ δ X y) (w t) (-GGenReg ℓ r ε δ X y (w t))) i
  ρ j t := GGenReg ℓ r ε δ X y (w t) j

private lemma gfGenPath_w {ℓ : Y → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ ε δ : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄) (X : ι → κ → ℝ) (y : ι → Y)
    {w : ℝ → EuclideanSpace ℝ κ} (hw0 : w 0 = 0)
    (hw : ∀ t, HasDerivAt w (-GGenReg ℓ r ε δ X y (w t)) t) (j : κ) (t : ℝ) :
    (gfGenPath ℓ r ε δ X y w).w j t = w t j := by
  have cw : Continuous w := continuous_iff_continuousAt.2 fun s => (hw s).continuousAt
  have cF := (contDiff_GGenReg Hl Hr (ε := ε) (δ := δ) X y).continuous.comp cw
  have hd : ∀ s, HasDerivAt (fun u => w u j) (-GGenReg ℓ r ε δ X y (w s) j) s := fun s =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s (hw s)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp cF).neg.intervalIntegrable 0 t)
  simp only [Path.w, prim, gfGenPath, hw0, PiLp.zero_apply, sub_zero] at hint ⊢
  exact hint

private lemma gfGen_smooth {ℓ : Y → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ ε δ : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄) (X : ι → κ → ℝ) (y : ι → Y)
    {w : ℝ → EuclideanSpace ℝ κ} (hw : ∀ t, HasDerivAt w (-GGenReg ℓ r ε δ X y (w t)) t) :
    Smooth (gfGenPath ℓ r ε δ X y w) (gfGenD ℓ r ε δ X y w) := by
  have cw : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
  have cF := contDiff_GGenReg Hl Hr (ε := ε) (δ := δ) X y
  have cV := contDiff_vGenReg Hl (δ := δ) X y
  have df : ∀ t, HasDerivAt (fun s => GGenReg ℓ r ε δ X y (w s))
      (fderiv ℝ (GGenReg ℓ r ε δ X y) (w t) (-GGenReg ℓ r ε δ X y (w t))) t := fun t =>
    (cF.differentiable one_ne_zero (w t)).hasFDerivAt.comp_hasDerivAt t (hw t)
  have dv : ∀ t, HasDerivAt (fun s => vGenReg ℓ δ X y (w s))
      (fderiv ℝ (vGenReg ℓ δ X y) (w t) (-GGenReg ℓ r ε δ X y (w t))) t := fun t =>
    (cV.differentiable one_ne_zero (w t)).hasFDerivAt.comp_hasDerivAt t (hw t)
  refine ⟨fun j t => ?_, fun i t => ?_, fun i t => ?_, fun j t => ?_,
    fun j => ?_, fun i => ?_, fun i => ?_, fun j => ?_⟩
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t (df t)).neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (dv t)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (dv t)
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t (hw t)).neg).congr_deriv
      (by simp [gfGenD])
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      ((cF.continuous_fderiv one_ne_zero).comp cw |>.clm_apply (cF.continuous.comp cw).neg)).neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((cV.continuous_fderiv one_ne_zero).comp cw |>.clm_apply (cF.continuous.comp cw).neg)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((cV.continuous_fderiv one_ne_zero).comp cw |>.clm_apply (cF.continuous.comp cw).neg)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (cF.continuous.comp cw)

private lemma gfGen_flow {ℓ : Y → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ ε δ T : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄) (hδ : 0 < δ) (hT : 0 < T)
    (X : ι → κ → ℝ) (y : ι → Y) {w : ℝ → EuclideanSpace ℝ κ}
    (hw0 : w 0 = 0) (hw : ∀ t, HasDerivAt w (-GGenReg ℓ r ε δ X y (w t)) t) :
    Flow X (fun i => iteratedDeriv 1 (psiGenD Hl hδ (y i))) (iteratedDeriv 1 (regl r ε)) T
      (gfGenPath ℓ r ε δ X y w) := by
  have cw : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
  have cF := (contDiff_GGenReg Hl Hr (ε := ε) (δ := δ) X y).continuous.comp cw
  have cV := (contDiff_vGenReg Hl (δ := δ) X y).continuous.comp cw
  have hw_eq := gfGenPath_w Hl Hr (ε := ε) (δ := δ) X y hw0 hw
  refine ⟨⟨fun j => memLp_cont hT ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp cF).neg.continuousOn,
    fun i => memLp_cont hT ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp cV).continuousOn,
    fun i => memLp_cont hT ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp cV).continuousOn,
    fun j => memLp_cont hT ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp cw).neg.continuousOn⟩,
    fun t _ i => ?_, fun t _ j => ?_, rfl, fun j t => ?_⟩
  · rw [show (gfGenPath ℓ r ε δ X y w).v2 i t = vGenReg ℓ δ X y (w t) i from rfl]
    simp_rw [hw_eq, vGenReg_eq Hl X y]
    exact psiGenD_inv Hl hδ (y i) (∑ j, X i j * w t j)
  · rw [show (gfGenPath ℓ r ε δ X y w).a j t = -GGenReg ℓ r ε δ X y (w t) j from rfl,
      hw_eq]
    have h := GGenReg_eq_grad (ε := ε) (δ := δ) Hl Hr X y (w t) j
    have hv : ∀ i, (gfGenPath ℓ r ε δ X y w).v2 i t = vGenReg ℓ δ X y (w t) i := fun _ => rfl
    simp_rw [hv]
    linarith
  · rw [hw_eq]; rfl

private lemma gfGen_dsq {ℓ : Y → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ ε δ s T : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄) (hε : 0 < ε) (hδ : 0 < δ)
    (hs : 0 ≤ s) (hT : 0 < T) {X : ι → κ → ℝ} (hX : OpB X s) (y : ι → Y)
    {w : ℝ → EuclideanSpace ℝ κ} (hw0 : w 0 = 0)
    (hw : ∀ t, HasDerivAt w (-GGenReg ℓ r ε δ X y (w t)) t) :
    dsq T (gfGenD ℓ r ε δ X y w) ≤
      T * (T ^ 2 * ((A + δ) * s ^ 2 + (L + ε)) ^ 2 + 2 * ((A + δ) * s) ^ 2 + 1) *
        ‖GGen ℓ r X y 0‖ ^ 2 := by
  have hA := Hl.hA; have hL := Hr.hA
  have hsm := gfGen_smooth Hl Hr (ε := ε) (δ := δ) X y hw
  have cw : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
  have cF := contDiff_GGenReg Hl Hr (ε := ε) (δ := δ) X y
  have cV := contDiff_vGenReg Hl (δ := δ) X y
  have hsp : ∀ t ∈ Icc 0 T, ‖GGenReg ℓ r ε δ X y (w t)‖ ≤ ‖GGen ℓ r X y 0‖ := fun t ht => by
    have h := gf_speed (F := GGenReg ℓ r ε δ X y)
      (fun u v => GGenReg_mono Hl Hr hε hδ X y u v) cw.continuousOn
      (fun s _ => (hw s).hasDerivWithinAt) ht.1
    simpa only [hw0, GGenReg, smul_zero, map_zero, add_zero] using h
  have fF : ∀ u, ‖fderiv ℝ (GGenReg ℓ r ε δ X y) u‖ ≤ (A + δ) * s ^ 2 + (L + ε) := fun u => by
    have hl : LipschitzWith ((A + δ) * s ^ 2 + (L + ε)).toNNReal (GGenReg ℓ r ε δ X y) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
      exact GGenReg_lip Hl Hr hε hδ hs hX y a b
    have := norm_fderiv_le_of_lipschitz ℝ hl (x₀ := u)
    rwa [Real.coe_toNNReal _ (by positivity)] at this
  have fV : ∀ u, ‖fderiv ℝ (vGenReg ℓ δ X y) u‖ ≤ (A + δ) * s := fun u => by
    have hl : LipschitzWith ((A + δ) * s).toNNReal (vGenReg ℓ δ X y) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
      exact vGenReg_lip Hl hδ hs hX y a b
    have := norm_fderiv_le_of_lipschitz ℝ hl (x₀ := u)
    rwa [Real.coe_toNNReal _ (by positivity)] at this
  have keyK : ∀ (x : ℝ → EuclideanSpace ℝ κ) (f : κ → ℝ → ℝ) (c : ℝ), 0 ≤ c →
      (∀ j, Continuous (f j)) → (∀ t, ∑ j, f j t ^ 2 = ‖x t‖ ^ 2) →
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ c * ‖GGenReg ℓ r ε δ X y (w t)‖) →
      ∑ j, ∫ t in (0 : ℝ)..T, f j t * f j t ≤ T * (c * ‖GGen ℓ r X y 0‖) ^ 2 := by
    intro x f c hc hf he hb
    have hi : ∀ j, IntervalIntegrable (fun t => f j t * f j t) volume 0 T := fun j =>
      ((hf j).mul (hf j)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_finsetSum fun j _ => hi j]
    have : ∫ t in (0 : ℝ)..T, ∑ j, f j t * f j t ≤ ∫ t in (0 : ℝ)..T, (c * ‖GGen ℓ r X y 0‖) ^ 2 := by
      refine intervalIntegral.integral_mono_on hT.le
        ((continuous_finsetSum _ fun j _ => (hf j).mul (hf j)).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t ht => ?_
      have e : ∑ j, f j t * f j t = ‖x t‖ ^ 2 := by rw [← he t]; exact Finset.sum_congr rfl fun j _ => (sq _).symm
      rw [e]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hb t ht).trans (mul_le_mul_of_nonneg_left (hsp t ht) hc)) 2
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have keyI : ∀ (x : ℝ → EuclideanSpace ℝ ι) (f : ι → ℝ → ℝ) (c : ℝ), 0 ≤ c →
      (∀ i, Continuous (f i)) → (∀ t, ∑ i, f i t ^ 2 = ‖x t‖ ^ 2) →
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ c * ‖GGenReg ℓ r ε δ X y (w t)‖) →
      ∑ i, ∫ t in (0 : ℝ)..T, f i t * f i t ≤ T * (c * ‖GGen ℓ r X y 0‖) ^ 2 := by
    intro x f c hc hf he hb
    have hi : ∀ i, IntervalIntegrable (fun t => f i t * f i t) volume 0 T := fun i =>
      ((hf i).mul (hf i)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_finsetSum fun i _ => hi i]
    have : ∫ t in (0 : ℝ)..T, ∑ i, f i t * f i t ≤ ∫ t in (0 : ℝ)..T, (c * ‖GGen ℓ r X y 0‖) ^ 2 := by
      refine intervalIntegral.integral_mono_on hT.le
        ((continuous_finsetSum _ fun i _ => (hf i).mul (hf i)).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t ht => ?_
      have e : ∑ i, f i t * f i t = ‖x t‖ ^ 2 := by rw [← he t]; exact Finset.sum_congr rfl fun i _ => (sq _).symm
      rw [e]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hb t ht).trans (mul_le_mul_of_nonneg_left (hsp t ht) hc)) 2
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have e1 := keyK (fun t => fderiv ℝ (GGenReg ℓ r ε δ X y) (w t) (-GGenReg ℓ r ε δ X y (w t)))
    (gfGenD ℓ r ε δ X y w).a ((A + δ) * s ^ 2 + (L + ε)) (by positivity) hsm.ca
    (fun t => by rw [nsq]; simp [gfGenD])
    (fun t _ => (ContinuousLinearMap.le_opNorm _ _).trans (by
      rw [norm_neg]; exact mul_le_mul_of_nonneg_right (fF _) (norm_nonneg _)))
  have e2 := keyI (fun t => fderiv ℝ (vGenReg ℓ δ X y) (w t) (-GGenReg ℓ r ε δ X y (w t)))
    (gfGenD ℓ r ε δ X y w).v2 ((A + δ) * s) (by positivity) hsm.cv2
    (fun t => by rw [nsq]; simp [gfGenD])
    (fun t _ => (ContinuousLinearMap.le_opNorm _ _).trans (by
      rw [norm_neg]; exact mul_le_mul_of_nonneg_right (fV _) (norm_nonneg _)))
  have e4 := keyK (fun t => GGenReg ℓ r ε δ X y (w t)) (gfGenD ℓ r ε δ X y w).ρ 1 zero_le_one hsm.cρ
    (fun t => by rw [nsq]; simp [gfGenD]) (fun t _ => by rw [one_mul])
  rw [dsq]
  have e3 : ∑ i, ∫ t in (0 : ℝ)..T, (gfGenD ℓ r ε δ X y w).v1 i t * (gfGenD ℓ r ε δ X y w).v1 i t ≤
      T * ((A + δ) * s * ‖GGen ℓ r X y 0‖) ^ 2 := e2
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left e1 (sq_nonneg T)) e2) e3) e4).trans
    (le_of_eq (by ring))

end RateGen

/-- **Uniform-in-`n` Galerkin rate for all four trajectories** at fixed `e : Idx` on `goodGen`. -/
lemma gfGen_rate4 {ℓ : Y → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ T α : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄) (hT : 0 < T)
    {PL : Measure Y} [IsProbabilityMeasure PL] {N M : ℕ → ℕ}
    (e : Idx) (D : GalFamGen (psiGenD Hl e.hδ) (iteratedDeriv 1 (regl r e.ε)) T α PL N M)
    (w : ∀ n, ΩcY (Fin (N n)) (Fin (M n)) Y → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hw0 : ∀ n ω, w n ω 0 = 0)
    (hw : ∀ n ω t, HasDerivAt (w n ω) (-GGenReg ℓ r e.ε e.δ (Xm ω) ω.1 (w n ω t)) t) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ K n, ∀ ω ∈ goodGen α PL ℓ (N n) (M n),
      have : Nonempty (Fin (N n)) := ⟨⟨0, D.N_pos n⟩⟩
      have : Nonempty (Fin (M n)) := ⟨⟨0, D.M_pos n⟩⟩
      avg (fun i => ‖rdLL hT (D.yL K n ω i) -
          trL hT ((contDiff_vGenReg Hl (δ := e.δ) (Xm ω) ω.1).continuous.comp
            (continuous_iff_continuousAt.2 fun t => (hw n ω t).continuousAt)) i‖ ^ 2) ≤ c K ∧
      avg (fun j => ‖rdRR hT (D.yR K n ω j) -
          trR hT (continuous_iff_continuousAt.2 fun t => (hw n ω t).continuousAt) j‖ ^ 2) ≤ c K := by
  have hα := D.α_pos
  have hA := Hl.hA; have hL := Hr.hA
  set s : ℝ := √α + 2
  have hs : 0 ≤ s := by positivity
  set mg : ℝ := (∫ ξ, (iteratedDeriv 1 (ℓ ξ) 0) ^ 2 ∂PL) + 1
  have hmg : 0 ≤ mg := add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  set μ : ℝ := min (1 / (1 / e.ε)) (1 / (A + e.δ))
  set Lr : ℝ := max (L + e.ε) (1 / e.δ)
  have hμ : 0 < μ := lt_min (Hr.reg e.hε).inv_pos (one_div_pos.2 (psiGenD_famHyp Hl e.hδ).hA)
  have hLr : 0 < Lr := lt_max_of_lt_left (Hr.reg e.hε).κ_pos
  set Bg : ℝ := 2 * (s ^ 2 * α * mg + (iteratedDeriv 1 r 0) ^ 2)
  have hBg : 0 ≤ Bg := by positivity
  set Cdsq : ℝ := T * (T ^ 2 * ((A + e.δ) * s ^ 2 + (L + e.ε)) ^ 2 + 2 * ((A + e.δ) * s) ^ 2 + 1) * Bg
  have hCdsq : 0 ≤ Cdsq := by positivity
  set Cgal : ℝ := (2 * (Lr + s) ^ 2 / μ ^ 2 + 2) * T ^ 2 * Cdsq
  set C0 : ℝ := max (Cgal / α) Cgal
  refine ⟨fun K => C0 / ((2 * (K + 1 : ℝ) - 1) * (2 * (K + 1 : ℝ) + 1)), ?_, fun K n ω hω => ?_⟩
  · have hq : Tendsto (fun K : ℕ => (2 * (K + 1 : ℝ) - 1) * (2 * (K + 1 : ℝ) + 1)) atTop atTop := by
      have h1 : Tendsto (fun K : ℕ => 2 * (K + 1 : ℝ) - 1) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop two_pos).atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun K : ℕ => 2 * (K + 1 : ℝ) + 1) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop two_pos).atTop_add tendsto_const_nhds
      exact h1.atTop_mul_atTop₀ h2
    exact tendsto_const_nhds.div_atTop hq
  · have : Nonempty (Fin (N n)) := ⟨⟨0, D.N_pos n⟩⟩
    have : Nonempty (Fin (M n)) := ⟨⟨0, D.M_pos n⟩⟩
    have cw : Continuous (w n ω) := continuous_iff_continuousAt.2 fun t => (hw n ω t).continuousAt
    have cv : Continuous fun t => vGenReg ℓ e.δ (Xm ω) ω.1 (w n ω t) :=
      (contDiff_vGenReg Hl (δ := e.δ) (Xm ω) ω.1).continuous.comp cw
    have hfl := gfGen_flow Hl Hr e.hδ hT (Xm ω) ω.1 (hw0 n ω) (hw n ω)
    have hsm := gfGen_smooth Hl Hr (ε := e.ε) (δ := e.δ) (Xm ω) ω.1 (hw n ω)
    have hrate := galerkin_rate_path_gen hμ hLr hs hT (by omega : 1 ≤ K + 1) hω.1
      (fun i => (psiGenD_hyp Hl e.hδ (ω.1 i)).ml.weaken (min_le_right _ _) (le_max_right _ _))
      ((Hr.reg e.hε).ml.weaken (min_le_left _ _) (le_max_left _ _))
      (D.hgR K) (D.crit K n ω) hfl hsm
    have hdsq_le : dsq T (gfGenD ℓ r e.ε e.δ (Xm ω) ω.1 (w n ω)) ≤ Cdsq * M n := by
      refine (gfGen_dsq Hl Hr e.hε e.hδ hs hT hω.1 ω.1 (hw0 n ω) (hw n ω)).trans ?_
      have hG0 : ‖GGen ℓ r (Xm ω) ω.1 0‖ ^ 2 ≤ Bg * M n := by
        refine (norm_GGen_zero_sq_le hs hω.1 ω.1).trans ?_
        have hsum : ∑ i, (iteratedDeriv 1 (ℓ (ω.1 i)) 0) ^ 2 ≤ mg * (α * M n) := by
          rw [← D.hNM n]; exact hω.2.2
        rw [Fintype.card_fin]
        have h1 : s ^ 2 * ∑ i, (iteratedDeriv 1 (ℓ (ω.1 i)) 0) ^ 2 ≤ s ^ 2 * (mg * (α * M n)) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg s)
        simp only [Bg]; linarith
      have hfac : 0 ≤ T * (T ^ 2 * ((A + e.δ) * s ^ 2 + (L + e.ε)) ^ 2 + 2 * ((A + e.δ) * s) ^ 2 + 1) := by
        positivity
      calc _ ≤ T * (T ^ 2 * ((A + e.δ) * s ^ 2 + (L + e.ε)) ^ 2 + 2 * ((A + e.δ) * s) ^ 2 + 1) * (Bg * M n) :=
            mul_le_mul_of_nonneg_left hG0 hfac
        _ = Cdsq * M n := by simp only [Cdsq]; ring
    have hden : 0 < (2 * (K + 1 : ℝ) - 1) * (2 * (K + 1 : ℝ) + 1) := by
      have hK1 : (0 : ℝ) < 2 * (K + 1 : ℝ) - 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
      have hK2 : (0 : ℝ) < 2 * (K + 1 : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
      exact mul_pos hK1 hK2
    have htotal : ∫ t in (0 : ℝ)..T, ((cpath T (D.yL K n ω) (D.yR K n ω)).sub
        (gfGenPath ℓ r e.ε e.δ (Xm ω) ω.1 (w n ω))).sq t ≤
        Cgal / ((2 * (K + 1 : ℝ) - 1) * (2 * (K + 1 : ℝ) + 1)) * M n := by
      refine hrate.1.trans ?_
      have h1 : 0 ≤ 2 * ((Lr + s) ^ 2 / μ ^ 2) + 2 := by positivity
      have hD : Dapp (K + 1) T (gfGenD ℓ r e.ε e.δ (Xm ω) ω.1 (w n ω)) ≤
          T ^ 2 * (Cdsq * M n) / ((2 * (K + 1 : ℝ) - 1) * (2 * (K + 1 : ℝ) + 1)) := by
        simp only [Dapp, Nat.cast_add, Nat.cast_one]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdsq_le (sq_nonneg T)) hden.le
      refine (mul_le_mul_of_nonneg_left hD h1).trans (le_of_eq ?_)
      simp only [Cgal]; ring
    set z := (cpath T (D.yL K n ω) (D.yR K n ω)).sub (gfGenPath ℓ r e.ε e.δ (Xm ω) ω.1 (w n ω))
    have hc_adm : (cpath T (D.yL K n ω) (D.yR K n ω)).Adm T :=
      ⟨fun j => memLp_cont hT (continuous_ser _ _).continuousOn,
       fun i => memLp_cont hT (continuous_ser _ _).continuousOn,
       fun i => memLp_cont hT (continuous_ser _ _).continuousOn,
       fun j => memLp_cont hT (continuous_ser _ _).continuousOn⟩
    have hzw_eq : ∀ j t, t ∈ Icc 0 T → z.w j t = wpath T (Ac T (D.yR K n ω j)) t - w n ω t j := fun j t ht => by
      rw [Path.w_sub hT hc_adm hfl.adm j ht, cpath_w, gfGenPath_w Hl Hr (ε := e.ε) (δ := e.δ) (Xm ω) ω.1 (hw0 n ω) (hw n ω)]
    have hzw : ∀ j, Continuous (z.w j) := fun j => by
      have hc1 : Continuous (z.a j) :=
        (continuous_ser _ _).sub (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
          ((contDiff_GGenReg Hl Hr (ε := e.ε) (δ := e.δ) (Xm ω) ω.1).continuous.comp cw)).neg)
      exact continuous_iff_continuousAt.2 fun t =>
        (intervalIntegral.continuous_primitive (fun a b => hc1.intervalIntegrable a b) 0).continuousAt
    have hzv2 : ∀ i, Continuous (z.v2 i) := fun i =>
      (continuous_ser _ _).sub ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp cv)
    have hzv1 : ∀ i, Continuous (z.v1 i) := fun i =>
      (continuous_ser _ _).sub ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp cv)
    have hzρ : ∀ j, Continuous (z.ρ j) := fun j =>
      (continuous_ser _ _).sub (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp cw).neg)
    have heq := int_sq_eq hT hzw hzv2 hzv1 hzρ
    have hnn : ∀ {τ : Type} [Fintype τ] (f : τ → ℝ → ℝ),
        0 ≤ ∑ j, ∫ t in (0 : ℝ)..T, f j t ^ 2 := fun f =>
      Finset.sum_nonneg fun j _ => intervalIntegral.integral_nonneg hT.le fun t _ => sq_nonneg _
    have hL_sum : ∑ i, ‖rdLL hT (D.yL K n ω i) - trL hT cv i‖ ^ 2 ≤
        (∑ i, ∫ t in (0 : ℝ)..T, z.v2 i t ^ 2) + ∑ i, ∫ t in (0 : ℝ)..T, z.v1 i t ^ 2 := by
      calc ∑ i, ‖rdLL hT (D.yL K n ω i) - trL hT cv i‖ ^ 2
          ≤ ∑ i, (‖rdV1 hT (D.yL K n ω i) - trW hT cv i‖ ^ 2 + ‖rdV hT (D.yL K n ω i) - trW hT cv i‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => prod_sq_le _
        _ = (∑ i, ‖rdV1 hT (D.yL K n ω i) - trW hT cv i‖ ^ 2) + ∑ i, ‖rdV hT (D.yL K n ω i) - trW hT cv i‖ ^ 2 :=
            Finset.sum_add_distrib
        _ = (∑ i, ∫ t in (0 : ℝ)..T, z.v1 i t ^ 2) + ∑ i, ∫ t in (0 : ℝ)..T, z.v2 i t ^ 2 := by
            congr 1
            · exact Finset.sum_congr rfl fun i _ =>
                norm_sub_toLp hT (memV1 hT _) (memLp_cont hT ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp cv).continuousOn)
            · exact Finset.sum_congr rfl fun i _ =>
                norm_sub_toLp hT (memV hT _) (memLp_cont hT ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp cv).continuousOn)
        _ = _ := add_comm _ _
    have hR_sum : ∑ j, ‖rdRR hT (D.yR K n ω j) - trR hT cw j‖ ^ 2 ≤
        (∑ j, ∫ t in (0 : ℝ)..T, z.w j t ^ 2) + ∑ j, ∫ t in (0 : ℝ)..T, z.ρ j t ^ 2 := by
      calc ∑ j, ‖rdRR hT (D.yR K n ω j) - trR hT cw j‖ ^ 2
          ≤ ∑ j, (‖rdW hT (D.yR K n ω j) - trW hT cw j‖ ^ 2 + ‖rdV hT (D.yR K n ω j) - -trW hT cw j‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => prod_sq_le _
        _ = (∑ j, ‖rdW hT (D.yR K n ω j) - trW hT cw j‖ ^ 2) + ∑ j, ‖rdV hT (D.yR K n ω j) - -trW hT cw j‖ ^ 2 :=
            Finset.sum_add_distrib
        _ = (∑ j, ∫ t in (0 : ℝ)..T, z.w j t ^ 2) + ∑ j, ∫ t in (0 : ℝ)..T, z.ρ j t ^ 2 := by
            congr 1
            · refine Finset.sum_congr rfl fun j _ => ?_
              have h1 := norm_sub_toLp hT (memW hT (D.yR K n ω j))
                (memLp_cont hT ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp cw).continuousOn)
              refine h1.trans (intervalIntegral.integral_congr fun t ht => ?_)
              rw [uIcc_of_le hT.le] at ht
              rw [hzw_eq j t ht]; rfl
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [trW_neg]
              exact norm_sub_toLp hT (memV hT _)
                (memLp_cont hT (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp cw.neg)).continuousOn)
    constructor
    · refine avg_le _ ?_
      rw [Fintype.card_fin]
      have h1 : ∑ i, ‖rdLL hT (D.yL K n ω i) - trL hT cv i‖ ^ 2 ≤
          Cgal / ((2 * (K + 1 : ℝ) - 1) * (2 * (K + 1 : ℝ) + 1)) * M n := by
        have := hnn z.w; have := hnn z.ρ; linarith
      refine h1.trans ?_
      rw [D.hNM n]
      have hle : Cgal / α ≤ C0 := le_max_left _ _
      calc Cgal / ((2 * (K + 1 : ℝ) - 1) * (2 * (K + 1 : ℝ) + 1)) * M n
          = (Cgal / α) / ((2 * (K + 1 : ℝ) - 1) * (2 * (K + 1 : ℝ) + 1)) * (α * M n) := by field_simp
        _ ≤ C0 / ((2 * (K + 1 : ℝ) - 1) * (2 * (K + 1 : ℝ) + 1)) * (α * M n) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hden.le) (by positivity)
    · refine avg_le _ ?_
      rw [Fintype.card_fin]
      have h1 : ∑ j, ‖rdRR hT (D.yR K n ω j) - trR hT cw j‖ ^ 2 ≤
          Cgal / ((2 * (K + 1 : ℝ) - 1) * (2 * (K + 1 : ℝ) + 1)) * M n := by
        have := hnn z.v1; have := hnn z.v2; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hden.le)
        (Nat.cast_nonneg _))

/-! ### Part 5: `thm:convex` core, Class (a), correlations, and GLM logistic loss -/

section MainGen

variable {ℓ : Y → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ}
  (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
  {T α : ℝ} {PL : Measure Y} [IsProbabilityMeasure PL] {N M : ℕ → ℕ}

include Hl in
/-- Continuity of the unregularised dual trajectory `t ↦ vGen ℓ y (Xclm X (γ t))`. -/
lemma cont_vGen {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {X : ι → κ → ℝ} (y : ι → Y) {γ : ℝ → EuclideanSpace ℝ κ} (hγ : Continuous γ) :
    Continuous fun t => vGen ℓ y (Xclm X (γ t)) := by
  have hv : Continuous fun w : EuclideanSpace ℝ κ => vGen ℓ y (Xclm X w) := by
    have e : (fun w : EuclideanSpace ℝ κ => vGen ℓ y (Xclm X w)) = vGenReg ℓ 0 X y :=
      funext fun w => by simp [vGenReg]
    rw [e]
    exact (contDiff_vGenReg Hl (δ := 0) X y).continuous
  exact hv.comp hγ

include Hr in
/-- **`thm:convex` (core) for arbitrary smooth convex parametric losses `ℓ(y, z)`**:
for any uniformly continuous observable `ζ` (`UCObs`) converging in probability at every fixed `(ε, δ, K)`
to `Lim e K`, the iterated limit `ℓ* = lim_{ε,δ→0} lim_{K→∞} Lim e K` exists and `ζ` at the unregularised
gradient flow `γ` converges to `ℓ*` in probability. -/
theorem convexGen_core (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (hm4 : Integrable (fun ξ : Y => ‖ξ‖ ^ 4) PL)
    (hgp4 : Integrable (fun ξ : Y => (iteratedDeriv 1 (ℓ ξ) 0) ^ 4) PL)
    (D : CvxFamGen Hl r T α PL N M)
    {𝒜 : Type*} [MetricSpace 𝒜] [CompleteSpace 𝒜]
    (ζ : ∀ n, (Fin (N n) → Y) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → 𝒜) (hζ : UCObs ζ)
    (Lim : Idx → ℕ → 𝒜)
    (hfix : ∀ e K, ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
      {ω | τ < dist (ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i)) fun j => rdRR hT ((D e).yR K n ω j))
        (Lim e K)}) atTop (𝓝 0))
    (γ : ∀ n, ΩcY (Fin (N n)) (Fin (M n)) Y → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGFGen ℓ r (Xm ω) ω.1 (γ n ω)) :
    ∃ (Le : Idx → 𝒜) (ℓ0 : 𝒜), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ0) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cont_vGen Hl (X := Xm ω) ω.1
            (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt)))
          (trR hT (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt))) ℓ0}) atTop (𝓝 0) := by
  let e₁ : Idx := ⟨1, 1, one_pos, le_rfl, one_pos, le_rfl⟩
  have : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, (D e₁).N_pos n⟩⟩
  have : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, (D e₁).M_pos n⟩⟩
  have hα := (D e₁).α_pos
  have hA := Hl.hA
  set s : ℝ := √α + 2
  have hs : 0 ≤ s := by positivity
  set mξ : ℝ := (∫ ξ, ‖ξ‖ ^ 2 ∂PL) + 1
  set mg : ℝ := (∫ ξ, (iteratedDeriv 1 (ℓ ξ) 0) ^ 2 ∂PL) + 1
  have hmξ : 0 ≤ mξ := add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  have hmg : 0 ≤ mg := add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  set G : ∀ n, Set (ΩcY (Fin (N n)) (Fin (M n)) Y) := fun n => goodGen α PL ℓ (N n) (M n)
  have hc1 : Continuous fun y : Y => iteratedDeriv 1 (ℓ y) 0 :=
    Hl.c1.comp (f := fun y : Y => (y, (0 : ℝ))) (continuous_id.prodMk continuous_const)
  have hG : Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real (G n)ᶜ) atTop (𝓝 0) :=
    goodGen_tendsto hα (fun n => (D e₁).N_pos n) (D e₁).hNM hM hc1 hm4 hgp4
  -- Regularised flows `g e n ω` and stability bounds via `gfstab_genLoss_exists`
  have hex : ∀ (e : Idx) n (ω : ΩcY (Fin (N n)) (Fin (M n)) Y),
      ∃ w1 : ℝ → EuclideanSpace ℝ (Fin (M n)), w1 0 = 0 ∧
        (∀ t, HasDerivAt w1 (-GGenReg ℓ r e.ε e.δ (Xm ω) ω.1 (w1 t)) t) ∧
        (∀ t ∈ Icc 0 T, ‖w1 t‖ ≤ t * ‖GGen ℓ r (Xm ω) ω.1 0‖) ∧
        (∀ t ∈ Icc 0 T, ‖w1 t - γ n ω t‖ ≤
          T * (T * (1 + ‖Xclm (Xm ω)‖) * (1 + ‖Xclm (Xm ω)‖ ^ 2) + ‖Xclm (Xm ω)‖) * (e.ε + e.δ) *
            ‖GGen ℓ r (Xm ω) ω.1 0‖) ∧
        (∀ t ∈ Icc 0 T, ‖vGenReg ℓ e.δ (Xm ω) ω.1 (w1 t) - vGen ℓ ω.1 (Xclm (Xm ω) (γ n ω t))‖ ≤
          A * ‖Xclm (Xm ω)‖ * ‖w1 t - γ n ω t‖ + e.δ * ‖Xclm (Xm ω) (w1 t)‖) := fun e n ω => by
    obtain ⟨w0, w1, h00, h10, hd0, hd1, _, g2, g3, g4⟩ :=
      gfstab_genLoss_exists Hl Hr (Xm ω) ω.1 (T := T) e.hε.le e.hδ.le
    have cw0 : Continuous w0 := continuous_iff_continuousAt.2 fun t => (hd0 t).continuousAt
    have cγ0 : Continuous (γ n ω) := continuous_iff_continuousAt.2 fun t => ((hγ n ω).2 t).continuousAt
    have heq0 : EqOn w0 (γ n ω) (Icc 0 T) :=
      flow_unique (lip_neg_GGen Hl Hr (Xm ω) ω.1) cw0.continuousOn (fun t _ => (hd0 t).hasDerivWithinAt)
        cγ0.continuousOn (fun t _ => ((hγ n ω).2 t).hasDerivWithinAt) (h00.trans (hγ n ω).1.symm)
    exact ⟨w1, h10, hd1, g2, fun t ht => by rw [← heq0 ht]; exact g3 e.hδ1 t ht,
      fun t ht => by rw [← heq0 ht]; exact g4 t⟩
  choose g hg0 hgd hgb hgs hgv using hex
  have cg : ∀ e n ω, Continuous (g e n ω) := fun e n ω =>
    continuous_iff_continuousAt.2 fun t => (hgd e n ω t).continuousAt
  have cgv : ∀ e n (ω : ΩcY (Fin (N n)) (Fin (M n)) Y),
      Continuous fun t => vGenReg ℓ e.δ (Xm ω) ω.1 (g e n ω t) := fun e n ω =>
    (contDiff_vGenReg Hl (δ := e.δ) (Xm ω) ω.1).continuous.comp (cg e n ω)
  have c0 : ∀ n ω, Continuous (γ n ω) := fun n ω =>
    continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt
  have c0v : ∀ n (ω : ΩcY (Fin (N n)) (Fin (M n)) Y),
      Continuous fun t => vGen ℓ ω.1 (Xclm (Xm ω) (γ n ω t)) := fun n ω =>
    cont_vGen Hl ω.1 (c0 n ω)
  -- Uniform-in-`(n, ε, δ)` constants on `G n`
  set Bg : ℝ := 2 * (s ^ 2 * α * mg + (iteratedDeriv 1 r 0) ^ 2)
  have hBg : 0 ≤ Bg := by positivity
  have hG0_le : ∀ n, ∀ ω ∈ G n, ‖GGen ℓ r (Xm ω) ω.1 0‖ ^ 2 ≤ Bg * M n := fun n ω hω => by
    refine (norm_GGen_zero_sq_le hs hω.1 ω.1).trans ?_
    have hsum : ∑ i, (iteratedDeriv 1 (ℓ (ω.1 i)) 0) ^ 2 ≤ mg * (α * M n) := by
      rw [← (D e₁).hNM n]; exact hω.2.2
    rw [Fintype.card_fin]
    have h1 := mul_le_mul_of_nonneg_left hsum (sq_nonneg s)
    simp only [Bg]; linarith
  set cw : ℝ := T ^ 2 * Bg
  set cv : ℝ := 2 * mg + 2 * ((A + 1) * s * T) ^ 2 * (Bg / α)
  set Cstab : ℝ := T * (T * (1 + s) * (1 + s ^ 2) + s)
  have hCstab : 0 ≤ Cstab := by positivity
  set dw : ℝ := Cstab ^ 2 * Bg
  set dv : ℝ := 2 * (A * s * Cstab + s * T) ^ 2 * (Bg / α)
  set mm : ℝ := T * cw + T * cv
  set DD : ℝ := T * dw + T * dv
  have hcw : 0 ≤ cw := by positivity
  have hcv : 0 ≤ cv := by positivity
  have hdw : 0 ≤ dw := by positivity
  have hdv : 0 ≤ dv := by positivity
  have hmm : 0 ≤ mm := by positivity
  have hDD : 0 ≤ DD := by positivity
  have bR : ∀ e n, ∀ ω ∈ G n, avg (fun j => ‖trR hT (cg e n ω) j‖ ^ 2) ≤ mm := fun e n ω hω => by
    simp only [norm_trR]
    refine (avg_trW hT (cg e n ω) (B := cw) fun t ht => ?_).trans (by simp only [mm]; linarith [mul_nonneg hT.le hcv])
    rw [Fintype.card_fin]
    have h1 := (hgb e n ω t ht).trans (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
    calc ‖g e n ω t‖ ^ 2 ≤ (T * ‖GGen ℓ r (Xm ω) ω.1 0‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = T ^ 2 * ‖GGen ℓ r (Xm ω) ω.1 0‖ ^ 2 := mul_pow _ _ _
      _ ≤ T ^ 2 * (Bg * M n) := mul_le_mul_of_nonneg_left (hG0_le n ω hω) (sq_nonneg T)
      _ = cw * M n := by simp only [cw]; ring
  have bL : ∀ e n, ∀ ω ∈ G n, avg (fun i => ‖trL hT (cgv e n ω) i‖ ^ 2) ≤ mm := fun e n ω hω => by
    simp only [norm_trL]
    refine (avg_trW hT (cgv e n ω) (B := cv) fun t ht => ?_).trans (by simp only [mm]; linarith [mul_nonneg hT.le hcw])
    rw [Fintype.card_fin]
    have h1 : ‖vGenReg ℓ e.δ (Xm ω) ω.1 (g e n ω t) - vGenReg ℓ e.δ (Xm ω) ω.1 0‖ ≤
        (A + 1) * s * T * ‖GGen ℓ r (Xm ω) ω.1 0‖ := by
      have hlip := vGenReg_lip Hl e.hδ hs hω.1 ω.1 (g e n ω t) 0
      rw [sub_zero] at hlip
      have hw1 := (hgb e n ω t ht).trans (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
      have hAd : A + e.δ ≤ A + 1 := by linarith [e.hδ1]
      calc ‖vGenReg ℓ e.δ (Xm ω) ω.1 (g e n ω t) - vGenReg ℓ e.δ (Xm ω) ω.1 0‖
          ≤ (A + e.δ) * s * ‖g e n ω t‖ := hlip
        _ ≤ (A + 1) * s * (T * ‖GGen ℓ r (Xm ω) ω.1 0‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hAd hs) hw1 (norm_nonneg _) (by positivity)
        _ = (A + 1) * s * T * ‖GGen ℓ r (Xm ω) ω.1 0‖ := by ring
    have h0v : vGenReg ℓ e.δ (Xm ω) ω.1 0 = vGen ℓ ω.1 0 := by simp [vGenReg]
    have htri : ‖vGenReg ℓ e.δ (Xm ω) ω.1 (g e n ω t)‖ ^ 2 ≤
        2 * ‖vGen ℓ ω.1 0‖ ^ 2 + 2 * ‖vGenReg ℓ e.δ (Xm ω) ω.1 (g e n ω t) - vGenReg ℓ e.δ (Xm ω) ω.1 0‖ ^ 2 := by
      have hn : ‖vGenReg ℓ e.δ (Xm ω) ω.1 (g e n ω t)‖ ≤
          ‖vGen ℓ ω.1 0‖ + ‖vGenReg ℓ e.δ (Xm ω) ω.1 (g e n ω t) - vGenReg ℓ e.δ (Xm ω) ω.1 0‖ := by
        rw [← h0v]
        calc ‖vGenReg ℓ e.δ (Xm ω) ω.1 (g e n ω t)‖
            = ‖vGenReg ℓ e.δ (Xm ω) ω.1 0 + (vGenReg ℓ e.δ (Xm ω) ω.1 (g e n ω t) - vGenReg ℓ e.δ (Xm ω) ω.1 0)‖ := by
              congr 1; abel
          _ ≤ _ := norm_add_le _ _
      nlinarith [sq_nonneg (‖vGen ℓ ω.1 0‖ - ‖vGenReg ℓ e.δ (Xm ω) ω.1 (g e n ω t) - vGenReg ℓ e.δ (Xm ω) ω.1 0‖),
        pow_le_pow_left₀ (norm_nonneg _) hn 2]
    have hv0sq : ‖vGen ℓ ω.1 0‖ ^ 2 ≤ mg * N n := by rw [nsq]; exact hω.2.2
    have h1sq : ‖vGenReg ℓ e.δ (Xm ω) ω.1 (g e n ω t) - vGenReg ℓ e.δ (Xm ω) ω.1 0‖ ^ 2 ≤
        ((A + 1) * s * T) ^ 2 * (Bg / α * N n) := by
      calc _ ≤ ((A + 1) * s * T * ‖GGen ℓ r (Xm ω) ω.1 0‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ((A + 1) * s * T) ^ 2 * ‖GGen ℓ r (Xm ω) ω.1 0‖ ^ 2 := mul_pow _ _ _
        _ ≤ ((A + 1) * s * T) ^ 2 * (Bg * M n) := mul_le_mul_of_nonneg_left (hG0_le n ω hω) (sq_nonneg _)
        _ = ((A + 1) * s * T) ^ 2 * (Bg / α * N n) := by rw [(D e₁).hNM n]; field_simp
    simp only [cv]; linarith
  have dR : ∀ (e : Idx) n, ∀ ω ∈ G n, avg (fun j => ‖trR hT (cg e n ω) j - trR hT (c0 n ω) j‖ ^ 2) ≤
      DD * (e.ε + e.δ) ^ 2 := fun e n ω hω => by
    simp only [norm_trR_sub]
    refine (avg_trW_sub hT (cg e n ω) (c0 n ω) (B := dw * (e.ε + e.δ) ^ 2) fun t ht => ?_).trans
      (by simp only [DD]; linarith [mul_nonneg (mul_nonneg hT.le hdv) (sq_nonneg (e.ε + e.δ))])
    rw [Fintype.card_fin]
    have hx : ‖Xclm (Xm ω)‖ ≤ s := opNorm_Xclm_le hs hω.1
    have hC : T * (T * (1 + ‖Xclm (Xm ω)‖) * (1 + ‖Xclm (Xm ω)‖ ^ 2) + ‖Xclm (Xm ω)‖) ≤ Cstab := by
      simp only [Cstab]
      have h1 : 1 + ‖Xclm (Xm ω)‖ ≤ 1 + s := by linarith
      have h2 : 1 + ‖Xclm (Xm ω)‖ ^ 2 ≤ 1 + s ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hx 2; linarith
      have h3 : (1 + ‖Xclm (Xm ω)‖) * (1 + ‖Xclm (Xm ω)‖ ^ 2) ≤ (1 + s) * (1 + s ^ 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 : T * ((1 + ‖Xclm (Xm ω)‖) * (1 + ‖Xclm (Xm ω)‖ ^ 2)) ≤ T * ((1 + s) * (1 + s ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 hT.le
      nlinarith
    have h1 : ‖g e n ω t - γ n ω t‖ ≤ Cstab * (e.ε + e.δ) * ‖GGen ℓ r (Xm ω) ω.1 0‖ :=
      (hgs e n ω t ht).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (add_pos e.hε e.hδ).le) (norm_nonneg _))
    calc ‖g e n ω t - γ n ω t‖ ^ 2 ≤ (Cstab * (e.ε + e.δ) * ‖GGen ℓ r (Xm ω) ω.1 0‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = Cstab ^ 2 * (e.ε + e.δ) ^ 2 * ‖GGen ℓ r (Xm ω) ω.1 0‖ ^ 2 := by ring
      _ ≤ Cstab ^ 2 * (e.ε + e.δ) ^ 2 * (Bg * M n) := mul_le_mul_of_nonneg_left (hG0_le n ω hω) (by positivity)
      _ = dw * (e.ε + e.δ) ^ 2 * M n := by simp only [dw]; ring
  have dL : ∀ (e : Idx) n, ∀ ω ∈ G n, avg (fun i => ‖trL hT (cgv e n ω) i - trL hT (c0v n ω) i‖ ^ 2) ≤
      DD * (e.ε + e.δ) ^ 2 := fun e n ω hω => by
    simp only [norm_trL_sub]
    refine (avg_trW_sub hT (cgv e n ω) (c0v n ω) (B := dv * (e.ε + e.δ) ^ 2) fun t ht => ?_).trans
      (by simp only [DD]; linarith [mul_nonneg (mul_nonneg hT.le hdw) (sq_nonneg (e.ε + e.δ))])
    rw [Fintype.card_fin]
    have hx : ‖Xclm (Xm ω)‖ ≤ s := opNorm_Xclm_le hs hω.1
    have hC : T * (T * (1 + ‖Xclm (Xm ω)‖) * (1 + ‖Xclm (Xm ω)‖ ^ 2) + ‖Xclm (Xm ω)‖) ≤ Cstab := by
      simp only [Cstab]
      have h1 : 1 + ‖Xclm (Xm ω)‖ ≤ 1 + s := by linarith
      have h2 : 1 + ‖Xclm (Xm ω)‖ ^ 2 ≤ 1 + s ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hx 2; linarith
      have h3 : (1 + ‖Xclm (Xm ω)‖) * (1 + ‖Xclm (Xm ω)‖ ^ 2) ≤ (1 + s) * (1 + s ^ 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h3 hT.le]
    have hdw1 : ‖g e n ω t - γ n ω t‖ ≤ Cstab * (e.ε + e.δ) * ‖GGen ℓ r (Xm ω) ω.1 0‖ :=
      (hgs e n ω t ht).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (add_pos e.hε e.hδ).le) (norm_nonneg _))
    have hw1 : ‖g e n ω t‖ ≤ T * ‖GGen ℓ r (Xm ω) ω.1 0‖ :=
      (hgb e n ω t ht).trans (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
    have h1 : ‖vGenReg ℓ e.δ (Xm ω) ω.1 (g e n ω t) - vGen ℓ ω.1 (Xclm (Xm ω) (γ n ω t))‖ ≤
        (A * s * Cstab + s * T) * (e.ε + e.δ) * ‖GGen ℓ r (Xm ω) ω.1 0‖ := by
      refine (hgv e n ω t ht).trans ?_
      have t1 : A * ‖Xclm (Xm ω)‖ * ‖g e n ω t - γ n ω t‖ ≤
          A * s * (Cstab * (e.ε + e.δ) * ‖GGen ℓ r (Xm ω) ω.1 0‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx hA) hdw1 (norm_nonneg _) (by positivity)
      have t2 : e.δ * ‖Xclm (Xm ω) (g e n ω t)‖ ≤ (e.ε + e.δ) * (s * (T * ‖GGen ℓ r (Xm ω) ω.1 0‖)) := by
        have hXw : ‖Xclm (Xm ω) (g e n ω t)‖ ≤ s * (T * ‖GGen ℓ r (Xm ω) ω.1 0‖) :=
          ((Xclm (Xm ω)).le_opNorm _).trans (mul_le_mul hx hw1 (norm_nonneg _) hs)
        exact mul_le_mul (by linarith [e.hε]) hXw (norm_nonneg _) (add_pos e.hε e.hδ).le
      linarith
    calc ‖vGenReg ℓ e.δ (Xm ω) ω.1 (g e n ω t) - vGen ℓ ω.1 (Xclm (Xm ω) (γ n ω t))‖ ^ 2
        ≤ ((A * s * Cstab + s * T) * (e.ε + e.δ) * ‖GGen ℓ r (Xm ω) ω.1 0‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (A * s * Cstab + s * T) ^ 2 * (e.ε + e.δ) ^ 2 * ‖GGen ℓ r (Xm ω) ω.1 0‖ ^ 2 := by ring
      _ ≤ (A * s * Cstab + s * T) ^ 2 * (e.ε + e.δ) ^ 2 * (Bg * M n) :=
          mul_le_mul_of_nonneg_left (hG0_le n ω hω) (by positivity)
      _ ≤ dv * (e.ε + e.δ) ^ 2 * N n := by
          rw [(D e₁).hNM n]
          have heq : (A * s * Cstab + s * T) ^ 2 * (e.ε + e.δ) ^ 2 * (Bg * M n) =
              ((A * s * Cstab + s * T) ^ 2 * (Bg / α)) * (e.ε + e.δ) ^ 2 * (α * M n) := by field_simp
          rw [heq]
          simp only [dv]
          have : 0 ≤ (A * s * Cstab + s * T) ^ 2 * (Bg / α) * (e.ε + e.δ) ^ 2 * (α * M n) := by positivity
          linarith
  -- Common ball bound `m₁`
  set m₁ := 2 * mm + 8 * DD + mξ
  have hmm1 : mm ≤ m₁ := by simp only [m₁]; linarith
  have hξm : ∀ n, ∀ ω ∈ G n, avg (fun i => ‖ω.1 i‖ ^ 2) ≤ m₁ := fun n ω hω => by
    refine (avg_le _ (B := mξ) ?_).trans (by simp only [m₁]; linarith)
    rw [Fintype.card_fin]
    simpa only [Real.norm_eq_abs, sq_abs] using hω.2.1
  have b0R : ∀ n, ∀ ω ∈ G n, avg (fun j => ‖trR hT (c0 n ω) j‖ ^ 2) ≤ m₁ := fun n ω hω => by
    have h1 := avg_sq_tri (trR hT (c0 n ω)) (trR hT (cg e₁ n ω))
    have h2 := bR e₁ n ω hω
    have h3 := dR e₁ n ω hω
    simp only [norm_sub_rev (trR hT (cg e₁ n ω) _)] at h3
    have e4 : (e₁.ε + e₁.δ) ^ 2 = 4 := by norm_num [e₁]
    rw [e4] at h3
    simp only [m₁]; linarith
  have b0L : ∀ n, ∀ ω ∈ G n, avg (fun i => ‖trL hT (c0v n ω) i‖ ^ 2) ≤ m₁ := fun n ω hω => by
    have h1 := avg_sq_tri (trL hT (c0v n ω)) (trL hT (cgv e₁ n ω))
    have h2 := bL e₁ n ω hω
    have h3 := dL e₁ n ω hω
    simp only [norm_sub_rev (trL hT (cgv e₁ n ω) _)] at h3
    have e4 : (e₁.ε + e₁.δ) ^ 2 = 4 := by norm_num [e₁]
    rw [e4] at h3
    simp only [m₁]; linarith
  have hbad : ∀ {S : ∀ n, Set (ΩcY (Fin (N n)) (Fin (M n)) Y)}, (∀ n, ∀ ω ∈ G n, ω ∉ S n) →
      Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real (S n)) atTop (𝓝 0) := fun {S} h =>
    squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => measureReal_mono (show S n ⊆ (G n)ᶜ from fun ω hω hω' => h n ω hω' hω)) hG
  -- `K → ∞` at fixed `(ε, δ)`
  have inner : ∀ e : Idx, ∃ Linf : 𝒜, Tendsto (Lim e) atTop (𝓝 Linf) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cgv e n ω)) (trR hT (cg e n ω))) Linf}) atTop (𝓝 0) := by
    intro e
    obtain ⟨c, hc, hrate⟩ := gfGen_rate4 Hl Hr hT e (D e) (g e) (hg0 e) (hgd e)
    refine mo_unif (fun n => Pc (Fin (N n)) (Fin (M n)) PL) atTop
      (fun K n ω => ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i)) fun j => rdRR hT ((D e).yR K n ω j))
      (fun n ω => ζ n ω.1 (trL hT (cgv e n ω)) (trR hT (cg e n ω))) (Lim e) (fun τ hτ => ?_) (hfix e)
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
    exact hu n ω.1 _ _ _ _ ((hξm n ω hω).trans (by linarith)) (by linarith) (by linarith) (by linarith)
      (by linarith) (r1.trans hK1) (r2.trans hK1)
  choose Le hLe hYe using inner
  -- `(ε, δ) → 0`
  obtain ⟨ℓ0, h1, h2⟩ := mo_unif (fun n => Pc (Fin (N n)) (Fin (M n)) PL) idxF
    (fun e n ω => ζ n ω.1 (trL hT (cgv e n ω)) (trR hT (cg e n ω)))
    (fun n ω => ζ n ω.1 (trL hT (c0v n ω)) (trR hT (c0 n ω))) Le (fun τ hτ => by
      obtain ⟨d, hd, hu⟩ := hζ m₁ τ hτ
      have hlim : Tendsto (fun e : Idx => DD * (e.ε + e.δ) ^ 2) idxF (𝓝 0) := by
        simpa using idxF_sum.const_mul DD
      filter_upwards [hlim.eventually (gt_mem_nhds hd)] with e he
      refine hbad fun n ω hω hn => hn ?_
      exact hu n ω.1 _ _ _ _ (hξm n ω hω) ((bL e n ω hω).trans hmm1) (b0L n ω hω)
        ((bR e n ω hω).trans hmm1) (b0R n ω hω) ((dL e n ω hω).trans he.le) ((dR e n ω hω).trans he.le)) hYe
  exact ⟨Le, ℓ0, hLe, h1, h2⟩

include Hr in
/-- **`thm:convex`, Class (a) for arbitrary smooth convex parametric losses `ℓ(y, z)`**:
for any `UCW2 Φ`, `Φ(μ̂^L, μ̂^R)` at the unregularised gradient flow converges in probability to
`lim_{ε,δ→0} lim_{K→∞} Φ(law^L_{ε,δ,K}, law^R_{ε,δ,K})`, and all limits exist. -/
theorem convexGen_a (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (hm4 : Integrable (fun ξ : Y => ‖ξ‖ ^ 4) PL)
    (hgp4 : Integrable (fun ξ : Y => (iteratedDeriv 1 (ℓ ξ) 0) ^ 4) PL)
    (D : CvxFamGen Hl r T α PL N M)
    {𝒜 : Type*} [MetricSpace 𝒜] [CompleteSpace 𝒜]
    {Φ : Measure (Y × Tr2 T) → Measure (Tr2 T) → 𝒜} (hΦ : UCW2 Φ)
    (γ : ∀ n, ΩcY (Fin (N n)) (Fin (M n)) Y → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGFGen ℓ r (Xm ω) ω.1 (γ n ω)) :
    ∃ (Le : Idx → 𝒜) (ℓ0 : 𝒜),
      (∀ e, Tendsto (fun K => Φ ((D e).lawL hT K) ((D e).lawR hT K)) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 ℓ0) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (Φ (empM fun i => (ω.1 i, trL hT (cont_vGen Hl (X := Xm ω) ω.1
            (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt)) i))
          (empM (trR hT (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt)))) ℓ0})
        atTop (𝓝 0) := by
  let e₁ : Idx := ⟨1, 1, one_pos, le_rfl, one_pos, le_rfl⟩
  exact convexGen_core Hl Hr hT hM hm4 hgp4 D (fun n => obsΦ Φ n)
    (hΦ.ucObs (D e₁).N_pos (D e₁).M_pos)
    (fun e K => Φ ((D e).lawL hT K) ((D e).lawR hT K))
    (fun e K τ hτ => (D e).fix hT hM hm4 hΦ K hτ) γ hγ

include Hr in
/-- **`thm:convex` correlation functions for arbitrary smooth convex parametric losses `ℓ(y, z)`**:
both `p⁻¹ w(t)·w(t')` and `n⁻¹ v(t)·v(t')` converge in `L²((0, T)²)` in probability to the iterated
`(ε, δ, K)` limits of `bilLim (tens (μT T)) (rdW hT) Q^R` and `bilLim (tens (μT T)) (rdV hT) Q^L`. -/
theorem convexGen_corr (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (hm4 : Integrable (fun ξ : Y => ‖ξ‖ ^ 4) PL)
    (hgp4 : Integrable (fun ξ : Y => (iteratedDeriv 1 (ℓ ξ) 0) ^ 4) PL)
    (D : CvxFamGen Hl r T α PL N M)
    (γ : ∀ n, ΩcY (Fin (N n)) (Fin (M n)) Y → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGFGen ℓ r (Xm ω) ω.1 (γ n ω)) :
    (∃ Le Cw, (∀ e, Tendsto (fun K => bilLim (tens (μT T)) (rdW hT) ((D e).S K).QR) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 Cw) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (avg fun j => tens (μT T)
          (trW hT (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt) j)
          (trW hT (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt) j)) Cw}) atTop (𝓝 0)) ∧
    (∃ Le Cv, (∀ e, Tendsto (fun K => bilLim (tens (μT T)) (rdV hT) ((D e).S K).QL) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 Cv) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (avg fun i => tens (μT T)
          (trW hT (cont_vGen Hl (X := Xm ω) ω.1
            (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt)) i)
          (trW hT (cont_vGen Hl (X := Xm ω) ω.1
            (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt)) i)) Cv}) atTop (𝓝 0)) := by
  let e₁ : Idx := ⟨1, 1, one_pos, le_rfl, one_pos, le_rfl⟩
  have hB := lip_bilin (tens (μT T))
  have hBc : Continuous fun f : L2T T => tens (μT T) f f := PLip.continuous hB
  constructor
  · have hΘ : PLip (fun x : Tr2 T => tens (μT T) x.1 x.1) ‖tens (μT T)‖ :=
      PLip.comp_le (norm_nonneg _) hB (π := Prod.fst) norm_fst_le fun x y => norm_fst_le (x - y)
    obtain ⟨Le, Cw, h1, h2, h3⟩ := convexGen_a Hl Hr hT hM hm4 hgp4 D (UCW2.intR (norm_nonneg _) hΘ) γ hγ
    refine ⟨Le, Cw, fun e => (h1 e).congr fun K => ?_, h2, fun τ hτ => (h3 τ hτ).congr fun n => ?_⟩
    · have hc : Continuous fun x : Tr2 T => tens (μT T) x.1 x.1 := hBc.comp continuous_fst
      rw [GalFamGen.lawR, integral_map (rdRR hT).continuous.measurable.aemeasurable hc.aestronglyMeasurable,
        ← (D e).momR K]
      exact integral_bilLim (tens (μT T)) (rdW hT) ((D e).int_νR K)
    · have : Nonempty (Fin (M n)) := ⟨⟨0, (D e₁).M_pos n⟩⟩
      congr 1; ext ω; simp only [Set.mem_setOf_eq]
      have hc : Continuous fun x : Tr2 T => tens (μT T) x.1 x.1 := hBc.comp continuous_fst
      rw [integral_empM_vec _ hc]; rfl
  · have hΘ : PLip (fun x : Y × Tr2 T => tens (μT T) x.2.2 x.2.2) ‖tens (μT T)‖ :=
      PLip.comp_le (norm_nonneg _) hB (π := fun x : Y × Tr2 T => x.2.2)
        (fun x => (norm_snd_le x.2).trans (norm_snd_le x))
        fun x y => (norm_snd_le (x.2 - y.2)).trans (norm_snd_le (x - y))
    obtain ⟨Le, Cv, h1, h2, h3⟩ := convexGen_a Hl Hr hT hM hm4 hgp4 D (UCW2.intL (norm_nonneg _) hΘ) γ hγ
    refine ⟨Le, Cv, fun e => (h1 e).congr fun K => ?_, h2, fun τ hτ => (h3 τ hτ).congr fun n => ?_⟩
    · have hc : Continuous fun x : Y × Tr2 T => tens (μT T) x.2.2 x.2.2 := hBc.comp continuous_snd.snd
      have hc2 : Continuous fun y : EKg K => tens (μT T) (rdV hT y) (rdV hT y) :=
        hBc.comp (rdV hT).continuous_of_finiteDimensional
      rw [GalFamGen.lawL, integral_map (mapL hT).continuous.measurable.aemeasurable hc.aestronglyMeasurable,
        ← (D e).momL K]
      have hν : Integrable (fun y => ‖y‖ ^ 2) ((D e).νL K) :=
        integrable_sq_of_one_add (integrable_sq_rowLaw _ _ _ ((D e).h4L K))
      rw [← integral_bilLim (tens (μT T)) (rdV hT) hν, GalFamGen.νL, ← jointLaw_snd,
        integral_map measurable_snd.aemeasurable hc2.aestronglyMeasurable]
      rfl
    · have : Nonempty (Fin (N n)) := ⟨⟨0, (D e₁).N_pos n⟩⟩
      congr 1; ext ω; simp only [Set.mem_setOf_eq]
      have hc : Continuous fun x : Y × Tr2 T => tens (μT T) x.2.2 x.2.2 := hBc.comp continuous_snd.snd
      rw [integral_empM_vec _ hc]; rfl

end MainGen

/-! ### Part 6: Concrete instance — GLM logistic loss `ℓ(y, z) = log(1 + e^z) − y z` -/

/-- **`thm:convex` Class (a) for the non-residual GLM logistic loss `ℓ(y, z) = log(1 + e^z) − y z`**
with arbitrary real labels `y ∈ ℝ` (`E y⁴ < ∞`) and any merely convex regulariser `r` (including `r ≡ 0`). -/
theorem convex_glmLogLoss_a {r : ℝ → ℝ} {L C₃ C₄ T α : ℝ} (Hr : LossHyp r L C₃ C₄)
    (hT : 0 < T) (hα : 0 < α) {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n)
    (hNM : ∀ n, (N n : ℝ) = α * M n) (hM : Tendsto M atTop atTop)
    {PL : Measure ℝ} [IsProbabilityMeasure PL] (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL)
    {𝒜 : Type*} [MetricSpace 𝒜] [CompleteSpace 𝒜]
    {Φ : Measure (ℝ × Tr2 T) → Measure (Tr2 T) → 𝒜} (hΦ : UCW2 Φ) :
    ∃ (D : CvxFamGen glmLogLoss_genLossHyp r T α PL N M)
      (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
      (hγ : ∀ n ω, IsGFGen glmLogLoss r (Xm ω) ω.1 (γ n ω))
      (Le : Idx → 𝒜) (ℓ0 : 𝒜),
      (∀ e, Tendsto (fun K => Φ ((D e).lawL hT K) ((D e).lawR hT K)) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 ℓ0) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (Φ (empM fun i => (ω.1 i, trL hT (cont_vGen glmLogLoss_genLossHyp (X := Xm ω) ω.1
            (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt)) i))
          (empM (trR hT (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt)))) ℓ0})
        atTop (𝓝 0) := by
  have hgp_eq : ∀ y : ℝ, iteratedDeriv 1 (glmLogLoss y) 0 = (1 : ℝ) / 2 - y := fun y => by
    have h1 : HasDerivAt (fun z : ℝ => Real.log (1 + Real.exp z)) (Real.exp 0 / (1 + Real.exp 0)) 0 := by
      have ha : HasDerivAt (fun z : ℝ => 1 + Real.exp z) (0 + Real.exp 0) 0 :=
        (hasDerivAt_const 0 (1 : ℝ)).add (Real.hasDerivAt_exp 0)
      simpa only [zero_add] using ha.log (by positivity : (1 : ℝ) + Real.exp 0 ≠ 0)
    have h2 : HasDerivAt (fun z : ℝ => Real.log (1 + Real.exp z) - y * z)
        (Real.exp 0 / (1 + Real.exp 0) - y * 1) 0 :=
      h1.sub ((hasDerivAt_id 0).const_mul y)
    have heq : glmLogLoss y = fun z : ℝ => Real.log (1 + Real.exp z) - y * z := by
      funext z; simp [glmLogLoss, logistic]
    rw [heq, iteratedDeriv_one, h2.deriv, Real.exp_zero]
    norm_num
  have hm2 : Integrable (fun y : ℝ => y ^ 2) PL := by
    refine (hm4.add (integrable_const (1 : ℝ))).mono' (continuous_id.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    show ‖y ^ 2‖ ≤ y ^ 4 + 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (y ^ 2 - 1)]
  have hgp2 : Integrable (fun y => (iteratedDeriv 1 (glmLogLoss y) 0) ^ 2) PL := by
    simp_rw [hgp_eq]
    refine ((hm2.const_mul 2).add (integrable_const (1 : ℝ))).mono'
      ((continuous_const.sub continuous_id).pow 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    show ‖((1 : ℝ) / 2 - y) ^ 2‖ ≤ 2 * y ^ 2 + 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (y + 1 / 2)]
  have hgp4 : Integrable (fun y => (iteratedDeriv 1 (glmLogLoss y) 0) ^ 4) PL := by
    simp_rw [hgp_eq]
    refine ((hm4.const_mul 8).add (integrable_const (1 : ℝ))).mono'
      ((continuous_const.sub continuous_id).pow 4).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    show ‖((1 : ℝ) / 2 - y) ^ 4‖ ≤ 8 * y ^ 4 + 1
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ((1 : ℝ) / 2 - y) ^ 2 ≤ 2 * y ^ 2 + 1 / 2 := by nlinarith [sq_nonneg (y + 1 / 2)]
    have h2 : ((1 : ℝ) / 2 - y) ^ 4 ≤ (2 * y ^ 2 + 1 / 2) ^ 2 := by
      have : ((1 : ℝ) / 2 - y) ^ 4 = (((1 : ℝ) / 2 - y) ^ 2) ^ 2 := by ring
      rw [this]; exact pow_le_pow_left₀ (sq_nonneg _) h1 2
    nlinarith [sq_nonneg (y ^ 2 - 1 / 4)]
  obtain ⟨D, -⟩ := convexGenFam_exists glmLogLoss_genLossHyp Hr hT hα hN hNM PL hgp2 hgp4
  have hγ_ex : ∀ n (ω : Ωc (Fin (N n)) (Fin (M n))), ∃ γ, IsGFGen glmLogLoss r (Xm ω) ω.1 γ := fun n ω => by
    obtain ⟨w0, -, h0, -, hd0, -⟩ := gfstab_genLoss_exists glmLogLoss_genLossHyp Hr (Xm ω) ω.1 (T := T)
      le_rfl le_rfl
    exact ⟨w0, h0, hd0⟩
  choose γ hγ using hγ_ex
  have hm4' : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL := by
    simpa only [Real.norm_eq_abs, pow_abs] using hm4.abs
  obtain ⟨Le, ℓ0, h1, h2, h3⟩ := convexGen_a glmLogLoss_genLossHyp Hr hT hM hm4' hgp4 D hΦ γ hγ
  exact ⟨D, γ, hγ, Le, ℓ0, h1, h2, h3⟩

end FrozenCGMT.BENRow
