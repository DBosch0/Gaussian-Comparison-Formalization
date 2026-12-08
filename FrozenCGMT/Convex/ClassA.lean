/-
**`thm:convex`, class (a)**: functionals of the empirical trajectory laws.

* `GalFam.w2L`, `GalFam.w2R`: at fixed `K`, the empirical laws of (label, `L`-row) and of the `R`-rows converge in `W₂`,
  in probability, on the common space.
* `UCW2 Φ`: `Φ(μ^L, μ^R)` is uniformly continuous for `W₂` on sets of bounded second moment. `Φ` may take values in any
  complete metric space.
* **`convex_a`**: let `μ̂^L = n⁻¹Σ_i δ_{(ξ_i, (v_i, v_i))}` and `μ̂^R = p⁻¹Σ_j δ_{(w_j, −w_j)}` be the empirical laws of the
  gradient flow of a merely convex problem. Then `Φ(μ̂^L, μ̂^R)` converges in probability to
  `lim_{ε,δ→0} lim_{K→∞} Φ(law^L_{ε,δ,K}, law^R_{ε,δ,K})`, and all limits exist. `lawL`, `lawR` are the laws of the
  trajectories of the decoupled problem.
* `UCW2.intL`, `UCW2.intR`: averages of pseudo-Lipschitz functions are in the class (with the labels on the `L`-side,
  and with values in a Banach space).
* **`convex_corr`**: the correlation functions `p⁻¹w(t)·w(t')` and `n⁻¹v(t)·v(t')` in `L²((0,T)²)`, with limits
  `lim_{ε,δ→0} lim_K Σ_ab Q_ab w_a(t)w_b(t')`.
-/
import FrozenCGMT.Convex.Core

open MeasureTheory RealInnerProductSpace Filter Topology Set FrozenCGMT.Bridge FrozenCGMT.BENP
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

noncomputable instance instMSL2T (T : ℝ) : MeasurableSpace (L2T T) := borel _
instance instBSL2T (T : ℝ) : BorelSpace (L2T T) := ⟨rfl⟩
instance instSCL2T (T : ℝ) : SecondCountableTopology (L2T T) := by
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

/-- The map (label, row) ↦ (label, trajectories). -/
noncomputable def mapL {Kg : ℕ} {T : ℝ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hT : 0 < T) :
    Y × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) →L[ℝ] Y × Tr2 T :=
  (ContinuousLinearMap.id ℝ Y).prodMap (rdLL hT)

/-! ### `W₂` convergence at fixed `K` -/

section Conv

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
  {τ : ℕ → Type*} [∀ n, Fintype (τ n)] [∀ n, Nonempty (τ n)]

/-- `RowConv` implies `W₂` convergence in probability. -/
theorem RowConv.w2 {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [ProperSpace E] {y : ∀ n, Ω n → τ n → E} {ν : Measure E} [IsProbabilityMeasure ν]
    (h : RowConv P y ν) (hν : Integrable (fun x => ‖x‖ ^ 2) ν) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (P n).real {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM (y n ω)) ν}) atTop (𝓝 0) := by
  have hq := W2.w2_of_convP (P := P) (ν := fun n ω => empM (y n ω)) (μ := ν) (fun n ω => empM_prob _)
    (fun n ω => integrable_empM _ _) hν (fun f hf hb t ht => by
      have h1 := h f 1 hf zero_le_one (fun x => by rw [one_mul]; exact hb x) t ht
      have h2 := (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top (P n) _) ENNReal.zero_ne_top).1
        (by rw [ENNReal.toReal_zero]; exact h1)
      refine h2.congr fun n => ?_
      simp only [integral_empM]
      rfl) ε hε
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hq
  rw [ENNReal.toReal_zero] at h3
  exact h3

end Conv

namespace GalFam

variable {ψ r' : ℝ → ℝ} {T α : ℝ} {PL : Measure ℝ} [IsProbabilityMeasure PL] {N M : ℕ → ℕ}
  (D : GalFam ψ r' T α PL N M)

instance νJ_prob (K : ℕ) : IsProbabilityMeasure (D.νJ K) := by unfold νJ; infer_instance
instance νL_prob (K : ℕ) : IsProbabilityMeasure (D.νL K) := by unfold νL; infer_instance
instance νR_prob (K : ℕ) : IsProbabilityMeasure (D.νR K) := by unfold νR; infer_instance

lemma int_νR (K : ℕ) : Integrable (fun y => ‖y‖ ^ 2) (D.νR K) :=
  integrable_sq_of_one_add (integrable_sq_rowLaw _ _ _ (D.h4R K))

lemma int_νJ (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL) (K : ℕ) : Integrable (fun q => ‖q‖ ^ 2) (D.νJ K) := by
  set FL := (D.FL K).withT (D.S K).tL
  have h1 : Integrable (fun q : ℝ × EKg K => ‖q.1‖ ^ 2) (D.νJ K) := by
    have := (memLp_normSq hm4).integrable one_le_two
    rw [← jointLaw_fst FL (D.S K).QR PL] at this
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_fst.aemeasurable).1 this
  have h2 : Integrable (fun q : ℝ × EKg K => ‖q.2‖ ^ 2) (D.νJ K) := by
    have := integrable_sq_of_one_add (integrable_sq_rowLaw FL (D.S K).QR PL (D.h4L K))
    rw [← jointLaw_snd FL (D.S K).QR PL] at this
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_snd.aemeasurable).1 this
  refine (h1.add h2).mono' (cont_nsq _).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact prod_sq_le q

/-- **The decoupled law of (label, `(v₁, v₂)`)** at Galerkin dimension `K + 1`. -/
noncomputable def lawL (hT : 0 < T) (K : ℕ) : Measure (ℝ × Tr2 T) := (D.νJ K).map (mapL hT)
/-- **The decoupled law of `(w, ρ)`** at Galerkin dimension `K + 1`. -/
noncomputable def lawR (hT : 0 < T) (K : ℕ) : Measure (Tr2 T) := (D.νR K).map (rdRR hT)

/-- **`thm:obs-w2`(i) on the common space**, for (label, `L`-row). -/
theorem w2L (hM : Tendsto M atTop atTop) (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL) (K : ℕ) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
      {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM fun i => (ω.1 i, D.yL K n ω i)) (D.νJ K)}) atTop (𝓝 0) := by
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  exact RowConv.w2 (fun n => Pc (Fin (N n)) (Fin (M n)) PL) (D.convLJ hM hm4 K) (D.int_νJ hm4 K) hε

/-- **`thm:obs-w2`(i) on the common space**, for the `R`-rows. -/
theorem w2R (hM : Tendsto M atTop atTop) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
      {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM (D.yR K n ω)) (D.νR K)}) atTop (𝓝 0) := by
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  exact RowConv.w2 (fun n => Pc (Fin (N n)) (Fin (M n)) PL) (D.convR hM K) (D.int_νR K) hε

end GalFam

/-! ### Functionals of the empirical laws -/

/-- **Uniform continuity for `W₂` on sets of bounded second moment.** -/
def UCW2 {𝒜 : Type*} [PseudoMetricSpace 𝒜] {T : ℝ} {Y : Type*} [NormedAddCommGroup Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] (Φ : Measure (Y × Tr2 T) → Measure (Tr2 T) → 𝒜) : Prop :=
  ∀ (m : ℝ≥0) (τ : ℝ), 0 < τ → ∃ d : ℝ, 0 < d ∧ ∀ (μ μ' : Measure (Y × Tr2 T)) (ν ν' : Measure (Tr2 T)),
    IsProbabilityMeasure μ → IsProbabilityMeasure μ' → IsProbabilityMeasure ν → IsProbabilityMeasure ν' →
    ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ ≤ m → ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ' ≤ m → ∫⁻ x, ‖x‖ₑ ^ 2 ∂ν ≤ m → ∫⁻ x, ‖x‖ₑ ^ 2 ∂ν' ≤ m →
    W2.W2sq μ μ' ≤ ENNReal.ofReal d → W2.W2sq ν ν' ≤ ENNReal.ofReal d → dist (Φ μ ν) (Φ μ' ν') ≤ τ

/-- The observable `Φ(μ̂^L, μ̂^R)`. -/
noncomputable def obsΦ {𝒜 : Type*} {T : ℝ} {Y : Type*} [MeasurableSpace Y]
    (Φ : Measure (Y × Tr2 T) → Measure (Tr2 T) → 𝒜) {N M : ℕ → ℕ} (n : ℕ)
    (ξ : Fin (N n) → Y) (x : Fin (N n) → Tr2 T) (y : Fin (M n) → Tr2 T) : 𝒜 :=
  Φ (empM fun i => (ξ i, x i)) (empM y)

/-- `W₂` between empirical laws is at most the normalised distance. -/
lemma W2_emp {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [StandardBorelSpace E] {τ : Type*} [Fintype τ] [Nonempty τ] (x y : τ → E) {d : ℝ}
    (h : avg (fun j => ‖x j - y j‖ ^ 2) ≤ d) : W2.W2sq (empM x) (empM y) ≤ ENNReal.ofReal d := by
  refine (W2.W2sq_emp_le x y).trans ?_
  rw [← ofReal_avg fun j => x j - y j]
  exact ENNReal.ofReal_le_ofReal h

/-- **Class (a) consists of uniformly continuous observables.** -/
theorem UCW2.ucObs {𝒜 : Type*} [PseudoMetricSpace 𝒜] {T : ℝ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {Φ : Measure (Y × Tr2 T) → Measure (Tr2 T) → 𝒜}
    (h : UCW2 Φ) {N M : ℕ → ℕ} (hN : ∀ n, 0 < N n) (hM : ∀ n, 0 < M n) :
    UCObs (N := N) (M := M) fun n => obsΦ Φ n := by
  intro m τ hτ
  obtain ⟨d, hd, hu⟩ := h (2 * m).toNNReal τ hτ
  refine ⟨d, hd, fun n ξ x x' y y' h0 h1 h1' h2 h2' d1 d2 => ?_⟩
  haveI : Nonempty (Fin (N n)) := ⟨⟨0, hN n⟩⟩
  haveI : Nonempty (Fin (M n)) := ⟨⟨0, hM n⟩⟩
  have hm : 0 ≤ m := (avg_nonneg fun j => sq_nonneg _).trans h0
  have hJ : ∀ z : Fin (N n) → Tr2 T, avg (fun i => ‖z i‖ ^ 2) ≤ m →
      ∫⁻ q, ‖q‖ₑ ^ 2 ∂(empM fun i => (ξ i, z i)) ≤ ((2 * m).toNNReal : ℝ≥0∞) := fun z hz => by
    rw [lint_empM]
    refine ENNReal.ofReal_le_ofReal ((avg_mono fun i => prod_sq_le (ξ i, z i)).trans ?_)
    rw [avg_add]; linarith
  have hY : ∀ z : Fin (M n) → Tr2 T, avg (fun i => ‖z i‖ ^ 2) ≤ m →
      ∫⁻ q, ‖q‖ₑ ^ 2 ∂(empM z) ≤ ((2 * m).toNNReal : ℝ≥0∞) := fun z hz => by
    rw [lint_empM]; exact ENNReal.ofReal_le_ofReal (by linarith)
  refine hu _ _ _ _ (empM_prob _) (empM_prob _) (empM_prob _) (empM_prob _) (hJ x h1) (hJ x' h1') (hY y h2)
    (hY y' h2') (W2_emp _ _ ?_) (W2_emp _ _ d2)
  refine le_trans (le_of_eq ?_) d1
  congr 1
  funext i
  simp [Prod.norm_def]

section Main

variable {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
  {T α : ℝ} {PL : Measure ℝ} [IsProbabilityMeasure PL] {N M : ℕ → ℕ}

/-- A finite second moment, in `[0, ∞]`. -/
lemma lint_lt_top {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E}
    (h : Integrable (fun x => ‖x‖ ^ 2) μ) : ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ < ⊤ := by
  have h1 := h.2
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)] at h1
  refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) h1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Second moments under a bounded linear map. -/
lemma lint_map_lt_top {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] (f : E →L[ℝ] F) {μ : Measure E}
    (h : ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ < ⊤) : ∫⁻ x, ‖x‖ₑ ^ 2 ∂(μ.map f) < ⊤ := by
  rw [lintegral_map (measurable_eNorm.pow_const 2) f.continuous.measurable]
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_)
    (show ∫⁻ x, ‖f‖ₑ ^ 2 * ‖x‖ₑ ^ 2 ∂μ < ⊤ from ?_)
  · rw [← mul_pow]; exact pow_le_pow_left' (f.le_opENorm x) 2
  · rw [lintegral_const_mul _ (measurable_eNorm.pow_const 2)]
    exact ENNReal.mul_lt_top (by simp) h

/-- **The limit at fixed `K`**, for functionals of class (a). -/
theorem GalFam.fix {ψ r' : ℝ → ℝ} (D : GalFam ψ r' T α PL N M) (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL) {𝒜 : Type*} [PseudoMetricSpace 𝒜]
    {Φ : Measure (ℝ × Tr2 T) → Measure (Tr2 T) → 𝒜} (hΦ : UCW2 Φ) (K : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
      {ω | τ < dist (obsΦ Φ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j))
        (Φ (D.lawL hT K) (D.lawR hT K))}) atTop (𝓝 0) := by
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  set f1 : ℝ × EKg K →L[ℝ] ℝ × Tr2 T := mapL hT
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

include Hr in
/-- **`thm:convex`, class (a).** -/
theorem convex_a (hT : 0 < T) (hM : Tendsto M atTop atTop) (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL)
    (D : CvxFam (r := r) Hl T α PL N M) {𝒜 : Type*} [MetricSpace 𝒜] [CompleteSpace 𝒜]
    (Φ : Measure (ℝ × Tr2 T) → Measure (Tr2 T) → 𝒜) (hΦ : UCW2 Φ)
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    ∃ (Le : Idx → 𝒜) (ℓ : 𝒜),
      (∀ e, Tendsto (fun K => Φ ((D e).lawL hT K) ((D e).lawR hT K)) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (Φ
          (empM fun i => (ω.1 i, trL hT (cont_dual (X := Xm ω) Hl.cd1 ω.1 (IsGF.cont ω.1 (hγ n ω))) i))
          (empM (trR hT (IsGF.cont ω.1 (hγ n ω))))) ℓ}) atTop (𝓝 0) := by
  let e₁ : Idx := ⟨1, 1, one_pos, le_rfl, one_pos, le_rfl⟩
  exact convex_core Hl Hr hT hM hm4 D (fun n => obsΦ Φ n) (hΦ.ucObs (D e₁).N_pos (D e₁).M_pos)
    (fun e K => Φ ((D e).lawL hT K) ((D e).lawR hT K))
    (fun e K τ hτ => (D e).fix hT hM (norm4 hm4) hΦ K hτ) γ hγ

end Main

/-! ### Examples -/

section Examples

variable {T : ℝ} {𝒜 : Type*} [NormedAddCommGroup 𝒜] [NormedSpace ℝ 𝒜] [CompleteSpace 𝒜]

/-- **`n⁻¹Σ_i Θ(ξ_i, (v₁, v₂)_i)` is in class (a)** for pseudo-Lipschitz `Θ`. -/
theorem UCW2.intL {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {Θ : Y × Tr2 T → 𝒜} {C : ℝ} (hC : 0 ≤ C) (hΘ : PLip Θ C) :
    UCW2 fun (μ : Measure (Y × Tr2 T)) (_ : Measure (Tr2 T)) => ∫ x, Θ x ∂μ := by
  intro m τ hτ
  obtain ⟨d, hd, hu⟩ := plip_W2 hC hΘ m hτ
  exact ⟨d, hd, fun μ μ' ν ν' p1 p2 _ _ m1 m2 _ _ w1 _ => hu μ μ' p1 p2 m1 m2 w1⟩

/-- **`p⁻¹Σ_j Θ((w, ρ)_j)` is in class (a)** for pseudo-Lipschitz `Θ`. -/
theorem UCW2.intR {Y : Type*} [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {Θ : Tr2 T → 𝒜} {C : ℝ} (hC : 0 ≤ C) (hΘ : PLip Θ C) :
    UCW2 fun (_ : Measure (Y × Tr2 T)) (ν : Measure (Tr2 T)) => ∫ x, Θ x ∂ν := by
  intro m τ hτ
  obtain ⟨d, hd, hu⟩ := plip_W2 hC hΘ m hτ
  exact ⟨d, hd, fun μ μ' ν ν' _ _ p1 p2 _ _ m1 m2 _ w1 => hu ν ν' p1 p2 m1 m2 w1⟩

/-- Pseudo-Lipschitz functions of a component. -/
lemma PLip.comp_le {V W A : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup A] {Θ : W → A}
    {C : ℝ} (hC : 0 ≤ C) (hΘ : PLip Θ C) {π : V → W} (h0 : ∀ x, ‖π x‖ ≤ ‖x‖) (h1 : ∀ x y, ‖π x - π y‖ ≤ ‖x - y‖) :
    PLip (fun x => Θ (π x)) C := fun x y =>
  (hΘ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [h0 x, h0 y]) hC) (h1 x y) (norm_nonneg _)
    (by positivity))

end Examples

/-- The integral of an empirical law, with values in a Banach space. -/
lemma integral_empM_vec {τ E A : Type*} [Fintype τ] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] (x : τ → E) {f : E → A}
    (hf : Continuous f) : ∫ y, f y ∂(empM x) = avg fun j => f (x j) := by
  rw [empM, integral_smul_measure, integral_finsetSum_measure fun i _ =>
    integrable_dirac' hf.stronglyMeasurable (by simp)]
  simp only [integral_dirac' _ _ hf.stronglyMeasurable, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rfl

/-- The law of a quadratic readout: `∫ B(Ry, Ry) dν = Σ_ab (∫ y_a y_b dν) B(Re_a, Re_b)`. -/
lemma integral_bilLim {K : ℕ} {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [CompleteSpace A] (B : V →L[ℝ] V →L[ℝ] A) (R : EKg K →ₗ[ℝ] V) {ν : Measure (EKg K)}
    (hν : Integrable (fun y => ‖y‖ ^ 2) ν) :
    ∫ y, B (R y) (R y) ∂ν = bilLim B R (Matrix.of fun a b => ∫ y, y a * y b ∂ν) := by
  have hi : ∀ a b : Fin (K + 1) ⊕ Fin (K + 1), Integrable (fun y : EKg K => y a * y b) ν := fun a b => by
    have hca : ∀ a : Fin (K + 1) ⊕ Fin (K + 1), Continuous fun y : EKg K => y a := fun a =>
      (EuclideanSpace.proj (𝕜 := ℝ) a).continuous
    refine hν.mono' ((hca a).mul (hca b)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have h1 : |y a| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y a
    have h2 : |y b| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y b
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg y)
  simp only [bilin_expand, bilLim, Matrix.of_apply]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hi a b).smul_const _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (hi a b).smul_const _]
  exact Finset.sum_congr rfl fun b _ => integral_smul_const _ _

section Corr

variable {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
  {T α : ℝ} {PL : Measure ℝ} [IsProbabilityMeasure PL] {N M : ℕ → ℕ}

include Hr in
/-- **`thm:convex`, the correlation functions** `p⁻¹w(t)·w(t')` and `n⁻¹v(t)·v(t')` in `L²((0,T)²)`. -/
theorem convex_corr (hT : 0 < T) (hM : Tendsto M atTop atTop) (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL)
    (D : CvxFam (r := r) Hl T α PL N M)
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    (∃ Le ℓ, (∀ e, Tendsto (fun K => bilLim (tens (μT T)) (rdW hT) ((D e).S K).QR) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 ℓ) ∧ ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (avg fun j => tens (μT T) (trW hT (IsGF.cont ω.1 (hγ n ω)) j)
          (trW hT (IsGF.cont ω.1 (hγ n ω)) j)) ℓ}) atTop (𝓝 0)) ∧
    (∃ Le ℓ, (∀ e, Tendsto (fun K => bilLim (tens (μT T)) (rdV hT) ((D e).S K).QL) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 ℓ) ∧ ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (avg fun i =>
          tens (μT T) (trW hT (cont_dual (X := Xm ω) Hl.cd1 ω.1 (IsGF.cont ω.1 (hγ n ω))) i)
            (trW hT (cont_dual (X := Xm ω) Hl.cd1 ω.1 (IsGF.cont ω.1 (hγ n ω))) i)) ℓ}) atTop (𝓝 0)) := by
  have hB := lip_bilin (tens (μT T))
  have hBc : Continuous fun f : L2T T => tens (μT T) f f := PLip.continuous hB
  constructor
  · have hΘ : PLip (fun x : Tr2 T => tens (μT T) x.1 x.1) ‖tens (μT T)‖ :=
      PLip.comp_le (norm_nonneg _) hB (π := Prod.fst) norm_fst_le fun x y => norm_fst_le (x - y)
    obtain ⟨Le, ℓ, h1, h2, h3⟩ := convex_a Hl Hr hT hM hm4 D _ (UCW2.intR (norm_nonneg _) hΘ) γ hγ
    refine ⟨Le, ℓ, fun e => (h1 e).congr fun K => ?_, h2, fun τ hτ => (h3 τ hτ).congr fun n => ?_⟩
    · have hc : Continuous fun x : Tr2 T => tens (μT T) x.1 x.1 := hBc.comp continuous_fst
      rw [GalFam.lawR, integral_map (rdRR hT).continuous.measurable.aemeasurable hc.aestronglyMeasurable,
        ← (D e).momR K]
      exact integral_bilLim (tens (μT T)) (rdW hT) ((D e).int_νR K)
    · congr 1
      ext ω
      simp only [Set.mem_setOf_eq]
      have hc : Continuous fun x : Tr2 T => tens (μT T) x.1 x.1 := hBc.comp continuous_fst
      rw [integral_empM_vec _ hc]
      rfl
  · have hΘ : PLip (fun x : ℝ × Tr2 T => tens (μT T) x.2.2 x.2.2) ‖tens (μT T)‖ :=
      PLip.comp_le (norm_nonneg _) hB (π := fun x : ℝ × Tr2 T => x.2.2)
        (fun x => (norm_snd_le x.2).trans (norm_snd_le x))
        fun x y => (norm_snd_le (x.2 - y.2)).trans (norm_snd_le (x - y))
    obtain ⟨Le, ℓ, h1, h2, h3⟩ := convex_a Hl Hr hT hM hm4 D _ (UCW2.intL (norm_nonneg _) hΘ) γ hγ
    refine ⟨Le, ℓ, fun e => (h1 e).congr fun K => ?_, h2, fun τ hτ => (h3 τ hτ).congr fun n => ?_⟩
    · have hc : Continuous fun x : ℝ × Tr2 T => tens (μT T) x.2.2 x.2.2 := hBc.comp continuous_snd.snd
      have hc2 : Continuous fun y : EKg K => tens (μT T) (rdV hT y) (rdV hT y) :=
        hBc.comp (rdV hT).continuous_of_finiteDimensional
      rw [GalFam.lawL, integral_map (mapL hT).continuous.measurable.aemeasurable hc.aestronglyMeasurable,
        ← (D e).momL K]
      have hν : Integrable (fun y => ‖y‖ ^ 2) ((D e).νL K) :=
        integrable_sq_of_one_add (integrable_sq_rowLaw _ _ _ ((D e).h4L K))
      rw [← integral_bilLim (tens (μT T)) (rdV hT) hν, GalFam.νL, ← jointLaw_snd,
        integral_map measurable_snd.aemeasurable hc2.aestronglyMeasurable]
      rfl
    · congr 1
      ext ω
      simp only [Set.mem_setOf_eq]
      have hc : Continuous fun x : ℝ × Tr2 T => tens (μT T) x.2.2 x.2.2 := hBc.comp continuous_snd.snd
      rw [integral_empM_vec _ hc]
      rfl

end Corr

end FrozenCGMT.BENRow
