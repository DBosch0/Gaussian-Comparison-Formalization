/-
**Continuous-time limit of non-convex gradient flow on path space** (`rem:gd-ct`).

`MSR/GradFlow` proves the limit at any fixed finite set of times `τ ∈ [0, 𝒯]^m`: a law `L_∞(τ)` with
`W₂(L_k(τ), L_∞(τ)) → 0` (`L_k` the DMFT law of gradient descent with step `𝒯/(k+1)`) to which the empirical law
of `(γ_j(τ_1), …, γ_j(τ_m))_j` converges. This file completes the continuous-time statement.

* **Uniqueness** (`IsLim.unique`): `L_∞(τ)` is determined by the discrete DMFT laws `L_k(τ)`, through bounded Lipschitz
  test functions (`ext_of_lip`: they determine a finite Borel measure). So the limit `Flow.lim τ` is canonical.
* **Consistency between time sets** (`lim_consistent`): for `σ : Fin m' → Fin m`, `L_∞(τ ∘ σ)` is the image of
  `L_∞(τ)` under `x ↦ (x_{σ i})_i`. This covers sub-families, permutations and repetitions of times.
* **Lipschitz dependence on the times** (`lim_lip`): `W₂(L_∞(τ), L_∞(τ')) ≤ √m K max_i|τ_i − τ'_i|` with
  `K = C_g e^{L𝒯}` (`Kc`), from `‖γ(t) − γ(s)‖ ≤ K|t − s|√p` on the event `‖X‖ ≤ √α + 2`, `‖∇Φ(w₀)‖ ≤ C_g√p`.
* **Uniformity in time** (`unif_time`): `sup_{τ ∈ [0,𝒯]^m} W₂(emp(τ), L_∞(τ)) → 0` in probability.
* **A law on path space** (`path_law`): by the Kolmogorov extension theorem (Mathlib's `projectiveLimit`) there is a
  probability measure `P` on `ℝ^{[0,𝒯]}` whose finite-dimensional marginals are the laws `L_∞(τ)`. Its increments are
  mean-square Lipschitz: `E(x_t − x_s)² ≤ K²|t − s|²` (`lim_incr`).

Not formalised: a continuous modification of the path process (Kolmogorov–Chentsov), and the identification of the limit
as the solution of continuous-time DMFT equations; the remark identifies it with the DMFT of the literature.
-/
import FrozenCGMT.MSR.GradFlow
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

open Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology
open FrozenCGMT.LongTime FrozenCGMT.Bridge
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

/-! ### Generic tools -/

/-- **Bounded Lipschitz functions determine a finite Borel measure.** -/
theorem ext_of_lip {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (g : E → ℝ) (K : ℝ≥0), K ≠ 0 → LipschitzWith K g → (∀ x, |g x| ≤ 1) →
      ∫ x, g x ∂μ = ∫ x, g x ∂ν) : μ = ν := by
  have key : ∀ F : Set E, IsClosed F → μ F = ν F := by
    intro F hF
    have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
    have h1 := tendsto_lintegral_thickenedIndicator_of_isClosed μ hF hpos tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := tendsto_lintegral_thickenedIndicator_of_isClosed ν hF hpos tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_nhds_unique (h1.congr fun n => ?_) h2
    have hl : LipschitzWith (1 / ((n : ℝ) + 1)).toNNReal⁻¹
        (fun x => ((thickenedIndicator (hpos n) F x : ℝ≥0) : ℝ)) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        have := (lipschitzWith_thickenedIndicator (hpos n) F).dist_le_mul x y
        simpa [NNReal.dist_eq, Real.dist_eq] using this
    have hK : (1 / ((n : ℝ) + 1)).toNNReal⁻¹ ≠ 0 :=
      inv_ne_zero (Real.toNNReal_pos.2 (hpos n)).ne'
    have hb : ∀ x, |((thickenedIndicator (hpos n) F x : ℝ≥0) : ℝ)| ≤ 1 := fun x => by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast thickenedIndicator_le_one (hpos n) F x
    rw [lintegral_coe_eq_integral _ (integrable_thickenedIndicator F (hpos n)),
      lintegral_coe_eq_integral _ (integrable_thickenedIndicator F (hpos n)), h _ _ hK hl hb]
  apply ext_of_generate_finite _ ?_ isPiSystem_isClosed
  · exact fun F hF => key F hF
  · exact key _ isClosed_univ
  · rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed]

/-- If the probabilities of `B l` tend to `0`, some `B l` misses a point. -/
lemma exists_not_mem {Ω : ℕ → Type*} [∀ l, MeasurableSpace (Ω l)] {P : ∀ l, Measure (Ω l)}
    [∀ l, IsProbabilityMeasure (P l)] {B : ∀ l, Set (Ω l)}
    (hB : Tendsto (fun l => (P l).real (B l)) atTop (𝓝 0)) : ∃ l, ∃ ω, ω ∉ B l := by
  obtain ⟨l, hl⟩ := (hB.eventually (gt_mem_nhds one_pos)).exists
  refine ⟨l, ?_⟩
  by_contra hc
  push Not at hc
  have : B l = Set.univ := Set.eq_univ_of_forall hc
  simp [this] at hl

/-- The coordinate map `x ↦ (x_{σ i})_i`. -/
noncomputable def projL {m m' : ℕ} (σ : Fin m' → Fin m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m') :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => x (σ i)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }

@[simp] lemma projL_apply {m m' : ℕ} (σ : Fin m' → Fin m) (x : EuclideanSpace ℝ (Fin m)) (i : Fin m') :
    projL σ x i = x (σ i) := rfl

/-- The diagonal coupling of two empirical laws. -/
lemma W2_emp_le {m p : ℕ} (hp : 0 < p) (a b : Fin m → EuclideanSpace ℝ (Fin p)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖a i - b i‖ ≤ c * √p) :
    W2.W2 (empM fun j : Fin p => (WithLp.toLp 2 fun i => a i j : EuclideanSpace ℝ (Fin m)))
      (empM fun j : Fin p => (WithLp.toLp 2 fun i => b i j : EuclideanSpace ℝ (Fin m))) ≤
      ENNReal.ofReal (√m * c) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h1 := W2.W2sq_emp_le
    (fun j : Fin p => (WithLp.toLp 2 fun i => a i j : EuclideanSpace ℝ (Fin m)))
    (fun j : Fin p => WithLp.toLp 2 fun i => b i j)
  have e : ∀ j : Fin p, ‖(WithLp.toLp 2 fun i => a i j : EuclideanSpace ℝ (Fin m)) -
      WithLp.toLp 2 fun i => b i j‖ₑ ^ 2 = ENNReal.ofReal (∑ i, (a i - b i) j ^ 2) := fun j => by
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [sq_abs]
  simp only [e] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _, Finset.sum_comm] at h1
  have e2 : ∀ i, ∑ j, (a i - b i) j ^ 2 = ‖a i - b i‖ ^ 2 := fun i => by
    rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
  have h2 : ∑ i, ∑ j, (a i - b i) j ^ 2 ≤ (√m * c) ^ 2 * p := by
    calc ∑ i, ∑ j, (a i - b i) j ^ 2 ≤ ∑ _i : Fin m, c ^ 2 * p := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [e2]
          have := pow_le_pow_left₀ (norm_nonneg _) (h i) 2
          rwa [mul_pow, Real.sq_sqrt hp'.le] at this
      _ = (√m * c) ^ 2 * p := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; simp; ring
  have h3 : W2.W2sq (empM fun j : Fin p => (WithLp.toLp 2 fun i => a i j : EuclideanSpace ℝ (Fin m)))
      (empM fun j : Fin p => (WithLp.toLp 2 fun i => b i j : EuclideanSpace ℝ (Fin m))) ≤
      ENNReal.ofReal (√m * c) ^ 2 := by
    refine h1.trans ?_
    rw [Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hp',
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_eq_div, div_le_iff₀ hp']
    exact h2
  have h4 := ENNReal.rpow_le_rpow h3 (by norm_num : (0:ℝ) ≤ 1 / 2)
  rwa [W2.sqrt_sq_enn] at h4

namespace GDPop

variable {D : GDPop} {q : ℕ → ℕ}

/-! ### The limit laws -/

section Lim

variable (𝒯 : ℝ) (h𝒯 : 0 < 𝒯) {m : ℕ}

variable (D) in
/-- `L` is the `k → ∞` limit in `W₂` of the discrete DMFT laws at the times `τ`. -/
def IsLim (τ : Fin m → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯) (L : Measure (EuclideanSpace ℝ (Fin m))) : Prop :=
  IsProbabilityMeasure L ∧ Tendsto (fun k => W2.W2 (D.lawη 𝒯 τ h𝒯 hτ k) L) atTop (𝓝 0)

variable {𝒯 h𝒯}

lemma IsLim.congr {τ τ' : Fin m → ℝ} (h : τ = τ') {hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯}
    {hτ' : ∀ i, τ' i ∈ Set.Icc 0 𝒯} {L : Measure (EuclideanSpace ℝ (Fin m))} (hL : D.IsLim 𝒯 h𝒯 τ hτ L) :
    D.IsLim 𝒯 h𝒯 τ' hτ' L := by
  subst h; exact hL

/-- Bounded Lipschitz test functions converge along `L_k → L`. -/
lemma IsLim.test {τ : Fin m → ℝ} {hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯} {L : Measure (EuclideanSpace ℝ (Fin m))}
    (hL : D.IsLim 𝒯 h𝒯 τ hτ L) {g : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ≥0} (hK : K ≠ 0)
    (hg : LipschitzWith K g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    Tendsto (fun k => ∫ x, g x ∂(D.lawη 𝒯 τ h𝒯 hτ k)) atTop (𝓝 (∫ x, g x ∂L)) := by
  have := hL.1
  have hb : ∀ k, ENNReal.ofReal |∫ x, g x ∂(D.lawη 𝒯 τ h𝒯 hτ k) - ∫ x, g x ∂L| ≤
      K * W2.W2 (D.lawη 𝒯 τ h𝒯 hτ k) L := fun k => W2.lip_W2 L _ hK hg hM
  have hKW : Tendsto (fun k => (K : ℝ≥0∞) * W2.W2 (D.lawη 𝒯 τ h𝒯 hτ k) L) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hL.2 (Or.inr ENNReal.coe_ne_top)
  have h1 : Tendsto (fun k => ENNReal.ofReal |∫ x, g x ∂(D.lawη 𝒯 τ h𝒯 hτ k) - ∫ x, g x ∂L|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hKW (fun _ => bot_le) hb
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] at h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using h2

/-- **Uniqueness of the limit law.** -/
theorem IsLim.unique {τ : Fin m → ℝ} {hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯} {A B : Measure (EuclideanSpace ℝ (Fin m))}
    (hA : D.IsLim 𝒯 h𝒯 τ hτ A) (hB : D.IsLim 𝒯 h𝒯 τ hτ B) : A = B := by
  have := hA.1; have := hB.1
  exact ext_of_lip fun g K hK hg hb => tendsto_nhds_unique (hA.test hK hg hb) (hB.test hK hg hb)

lemma sel_comp {m' : ℕ} (τ : Fin m → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯) (σ : Fin m' → Fin m) (k : ℕ)
    (y : EuclideanSpace ℝ (Fin (k + 1 + 1))) :
    sel 𝒯 (τ ∘ σ) h𝒯 (fun i => hτ (σ i)) k y = projL σ (sel 𝒯 τ h𝒯 hτ k y) := rfl

lemma lawη_comp {m' : ℕ} (τ : Fin m → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯) (σ : Fin m' → Fin m) (k : ℕ) :
    D.lawη 𝒯 (τ ∘ σ) h𝒯 (fun i => hτ (σ i)) k = (D.lawη 𝒯 τ h𝒯 hτ k).map (projL σ) := by
  unfold lawη
  rw [Measure.map_map (projL σ).continuous.measurable (continuous_sel 𝒯 τ h𝒯 hτ k).measurable]
  rfl

/-- **Consistency between time sets**: `L_∞(τ ∘ σ)` is the image of `L_∞(τ)` under `x ↦ (x_{σ i})_i`. -/
theorem lim_consistent {m' : ℕ} {τ : Fin m → ℝ} {hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯} (σ : Fin m' → Fin m)
    {hτσ : ∀ i, (τ ∘ σ) i ∈ Set.Icc 0 𝒯} {A : Measure (EuclideanSpace ℝ (Fin m))}
    {B : Measure (EuclideanSpace ℝ (Fin m'))} (hA : D.IsLim 𝒯 h𝒯 τ hτ A) (hB : D.IsLim 𝒯 h𝒯 (τ ∘ σ) hτσ B) :
    B = A.map (projL σ) := by
  have := hA.1; have := hB.1
  refine ext_of_lip fun g K hK hg hb => ?_
  have hl : LipschitzWith (K * (‖projL σ‖₊ + 1)) (g ∘ projL σ) :=
    hg.comp ((projL σ).lipschitz.weaken (le_add_of_nonneg_right zero_le_one))
  have hK' : K * (‖projL σ‖₊ + 1) ≠ 0 := mul_ne_zero hK (by positivity)
  have h1 := hA.test hK' hl (fun x => hb (projL σ x))
  have h2 := hB.test hK hg hb
  rw [integral_map (projL σ).continuous.measurable.aemeasurable hg.continuous.aestronglyMeasurable]
  refine tendsto_nhds_unique h2 (h1.congr fun k => ?_)
  rw [lawη_comp τ hτ σ k, integral_map (projL σ).continuous.measurable.aemeasurable
    hg.continuous.aestronglyMeasurable]
  rfl

/-- The limit law has a finite second moment. -/
lemma IsLim.moment {τ : Fin m → ℝ} {hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯} {L : Measure (EuclideanSpace ℝ (Fin m))}
    (hL : D.IsLim 𝒯 h𝒯 τ hτ L) : ∫⁻ x, ‖x‖ₑ ^ 2 ∂L ≠ ⊤ := by
  have := hL.1
  obtain ⟨k, hk⟩ := (hL.2.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))).exists
  have h1 := W2.W2_triangle L (D.lawη 𝒯 τ h𝒯 hτ k) (Measure.dirac 0)
  rw [W2.W2_comm L (D.lawη 𝒯 τ h𝒯 hτ k)] at h1
  have h2 : W2.W2 (D.lawη 𝒯 τ h𝒯 hτ k) (Measure.dirac 0) ≠ ⊤ := by
    rw [W2.W2, W2.W2sq_dirac]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (lint_of_int (integrable_sq_lawη 𝒯 τ h𝒯 hτ k))
  have h3 : W2.W2 L (Measure.dirac 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(hk.trans ENNReal.one_lt_top).ne, h2⟩) h1
  refine ne_top_of_le_ne_top ?_ (W2.moment_le_W2sq L)
  rw [W2.W2sq_eq_sq]
  exact ENNReal.pow_ne_top h3

lemma IsLim.integrable_incr {τ : Fin m → ℝ} {hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯}
    {L : Measure (EuclideanSpace ℝ (Fin m))} (hL : D.IsLim 𝒯 h𝒯 τ hτ L) (a b : Fin m) :
    Integrable (fun x => (x a - x b) ^ 2) L := by
  refine ((W2.integrable_sq L hL.moment).const_mul 4).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have ha : |x a| ≤ ‖x‖ := PiLp.norm_apply_le x a
  have hb : |x b| ≤ ‖x‖ := PiLp.norm_apply_le x b
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have : |x a - x b| ≤ 2 * ‖x‖ := (abs_sub _ _).trans (by linarith)
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) this 2]

end Lim

/-! ### The gradient flow and its good event -/

variable (D q) in
/-- The gradient flows from `w₀`, for each size (they exist: `flow_exists`). -/
structure Flow where
  Z : D.SizesP q
  γ : ∀ l, Ωg (Fin (D.Nn (q l))) (Fin (q l)) → ℝ → EuclideanSpace ℝ (Fin (q l))
  h0 : ∀ l ω, γ l ω 0 = D.wv ω 0
  hγ : ∀ l ω, IsFlow (fun w => -D.gΦ ω w) (γ l ω)

variable (D) in
/-- The speed constant `K = C_g e^{L𝒯}`. -/
noncomputable def Kc (𝒯 : ℝ) : ℝ := D.g0C * Real.exp (D.lipC * 𝒯)

lemma Kc_nonneg (𝒯 : ℝ) : 0 ≤ D.Kc 𝒯 := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

variable (D) in
/-- The good event `‖X‖ ≤ √α + 2`, `‖∇Φ(w₀)‖ ≤ C_g√p`. -/
def Good {l : ℕ} (ω : Ωg (Fin (D.Nn (q l))) (Fin (q l))) : Prop :=
  (∀ v ∈ Sph (q l), enrm (Gv (xg ω.2) v) ≤ (√D.α + 2) * √(q l)) ∧ ‖D.gΦ ω (D.wv ω 0)‖ ≤ D.g0C * √(q l)

lemma bad_tendsto (Z : D.SizesP q) :
    Tendsto (fun l => (D.Pq q l).real {ω | ¬ D.Good (q := q) (l := l) ω}) atTop (𝓝 0) := by
  have hs := (opnorm_event Z).add (grad0_bdd Z)
  rw [add_zero] at hs
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun l => ?_) hs
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_contra hn
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
  exact hω ⟨hn.1, hn.2⟩

/-- **Speed of the flow**: on the good event, `‖γ(t) − γ(s)‖ ≤ K|t − s|√p` on `[0, 𝒯]`. -/
lemma Flow.incr (F : Flow D q) {𝒯 : ℝ} {l : ℕ} {ω : Ωg (Fin (D.Nn (q l))) (Fin (q l))} (hω : D.Good ω)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 𝒯) (ht : t ∈ Set.Icc 0 𝒯) :
    ‖F.γ l ω t - F.γ l ω s‖ ≤ D.Kc 𝒯 * |t - s| * √(q l) := by
  have hL := D.lipC_pos
  have hv : ∀ x y, ‖-D.gΦ ω x - -D.gΦ ω y‖ ≤ D.lipC * ‖x - y‖ := fun x y => by
    rw [neg_sub_neg, norm_sub_rev]; exact D.gΦ_lip (F.Z.pos l) ω hω.1 x y
  have hv0 : ‖-D.gΦ ω (F.γ l ω 0)‖ ≤ D.g0C * √(q l) := by rw [norm_neg, F.h0]; exact hω.2
  have key : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 𝒯 → ‖F.γ l ω b - F.γ l ω a‖ ≤ D.Kc 𝒯 * (b - a) * √(q l) :=
    fun a b ha hab hb => by
      refine (flow_move hL hv (F.hγ l ω) ha hab hb).trans ?_
      have := mul_le_mul_of_nonneg_right hv0 (Real.exp_pos (D.lipC * 𝒯)).le
      calc _ ≤ D.g0C * √(q l) * Real.exp (D.lipC * 𝒯) * (b - a) :=
            mul_le_mul_of_nonneg_right this (by linarith)
        _ = _ := by unfold Kc; ring
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (by linarith)]; exact key s t hs.1 h ht.2
  · rw [norm_sub_rev, abs_of_nonpos (by linarith), neg_sub]; exact key t s ht.1 h hs.2

/-- The empirical laws at two sets of times are `W₂`-close on the good event. -/
lemma Flow.emp_lip (F : Flow D q) {𝒯 : ℝ} {m : ℕ} {l : ℕ} {ω : Ωg (Fin (D.Nn (q l))) (Fin (q l))}
    (hω : D.Good ω) {τ τ' : Fin m → ℝ} (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯) (hτ' : ∀ i, τ' i ∈ Set.Icc 0 𝒯)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ i, |τ i - τ' i| ≤ δ) :
    W2.W2 (empγ τ (F.γ l ω)) (empγ τ' (F.γ l ω)) ≤ ENNReal.ofReal (√m * (D.Kc 𝒯 * δ)) := by
  exact W2_emp_le (F.Z.pos l) _ _ (mul_nonneg (Kc_nonneg 𝒯) hδ0) fun i =>
    (F.incr hω (hτ' i) (hτ i)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hδ i) (Kc_nonneg 𝒯)) (Real.sqrt_nonneg _))


/-! ### The canonical limit laws -/

section Flowlim

variable {𝒯 : ℝ} (h𝒯 : 0 < 𝒯) {m : ℕ}

/-- The limit law at the times `τ` exists, and the empirical law of the flow converges to it in probability. -/
theorem Flow.exists_lim (F : Flow D q) (τ : Fin m → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯) :
    ∃ L : Measure (EuclideanSpace ℝ (Fin m)), D.IsLim 𝒯 h𝒯 τ hτ L ∧
      (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun l => (D.Pq q l).real {ω | ε < W2.W2 (empγ τ (F.γ l ω)) L})
        atTop (𝓝 0)) ∧
      ∀ (ζ : EuclideanSpace ℝ (Fin m) → ℝ), Continuous ζ → ∀ C : ℝ, 0 ≤ C → (∀ x, |ζ x| ≤ C * (1 + ‖x‖ ^ 2)) →
        W2.ConvP (D.Pq q) (fun l ω => empγ τ (F.γ l ω)) L ζ := by
  obtain ⟨Linf, hb, hW, hζ⟩ := gradflow_limit 𝒯 τ h𝒯 hτ F.Z F.γ F.h0 F.hγ
  refine ⟨Linf, ⟨inferInstance, ?_⟩, hW, fun ζ hc C hC hb' => (hζ ζ hc C hC hb').1⟩
  have hc : Tendsto (fun k : ℕ => ENNReal.ofReal (√m * (D.eulC 𝒯 / (k + 1)))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (((tendsto_const_div_atTop_nhds_zero_nat (D.eulC 𝒯)).comp
      (tendsto_add_atTop_nat 1)).const_mul √m)
    rw [mul_zero, ENNReal.ofReal_zero] at h
    refine h.congr fun k => ?_
    simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) hb

/-- **The limit law `L_∞(τ)`** (unique: `IsLim.unique`). -/
noncomputable def Flow.lim (F : Flow D q) (τ : Fin m → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  Classical.choose (F.exists_lim h𝒯 τ hτ)

variable (F : Flow D q)

lemma Flow.lim_isLim (τ : Fin m → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯) : D.IsLim 𝒯 h𝒯 τ hτ (F.lim h𝒯 τ hτ) :=
  (Classical.choose_spec (F.exists_lim h𝒯 τ hτ)).1

instance Flow.lim_prob (τ : Fin m → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯) :
    IsProbabilityMeasure (F.lim h𝒯 τ hτ) := (F.lim_isLim h𝒯 τ hτ).1

lemma Flow.lim_W2 (τ : Fin m → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯) (ε : ℝ≥0∞) (hε : 0 < ε) :
    Tendsto (fun l => (D.Pq q l).real {ω | ε < W2.W2 (empγ τ (F.γ l ω)) (F.lim h𝒯 τ hτ)}) atTop (𝓝 0) :=
  (Classical.choose_spec (F.exists_lim h𝒯 τ hτ)).2.1 ε hε

lemma Flow.lim_conv (τ : Fin m → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯) (ζ : EuclideanSpace ℝ (Fin m) → ℝ)
    (hζ : Continuous ζ) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, |ζ x| ≤ C * (1 + ‖x‖ ^ 2)) :
    W2.ConvP (D.Pq q) (fun l ω => empγ τ (F.γ l ω)) (F.lim h𝒯 τ hτ) ζ :=
  (Classical.choose_spec (F.exists_lim h𝒯 τ hτ)).2.2 ζ hζ C hC hb

/-- **Lipschitz dependence on the times**: `W₂(L_∞(τ), L_∞(τ')) ≤ √m K max_i|τ_i − τ'_i|`. -/
theorem Flow.lim_lip {τ τ' : Fin m → ℝ} (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯) (hτ' : ∀ i, τ' i ∈ Set.Icc 0 𝒯)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ i, |τ i - τ' i| ≤ δ) :
    W2.W2 (F.lim h𝒯 τ hτ) (F.lim h𝒯 τ' hτ') ≤ ENNReal.ofReal (√m * (D.Kc 𝒯 * δ)) := by
  have := F.Z.neκ
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set e : ℝ≥0∞ := (ε : ℝ≥0∞) / 2
  have he : 0 < e := ENNReal.half_pos (by exact_mod_cast hε.ne')
  set A := F.lim h𝒯 τ hτ
  set B := F.lim h𝒯 τ' hτ'
  have hsum := ((bad_tendsto F.Z).add (F.lim_W2 h𝒯 τ hτ e he)).add (F.lim_W2 h𝒯 τ' hτ' e he)
  rw [add_zero, add_zero] at hsum
  obtain ⟨l, ω, hω⟩ := exists_not_mem (P := D.Pq q)
    (B := fun l => {ω | ¬ D.Good ω} ∪ {ω | e < W2.W2 (empγ τ (F.γ l ω)) A} ∪
      {ω | e < W2.W2 (empγ τ' (F.γ l ω)) B})
    (squeeze_zero (fun _ => measureReal_nonneg) (fun l => (measureReal_union_le _ _).trans
      (add_le_add_left (measureReal_union_le _ _) _)) hsum)
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt, not_not] at hω
  obtain ⟨⟨hg, ha⟩, hb⟩ := hω
  have : IsProbabilityMeasure (empγ τ (F.γ l ω)) := empM_prob _
  have : IsProbabilityMeasure (empγ τ' (F.γ l ω)) := empM_prob _
  calc W2.W2 A B ≤ W2.W2 A (empγ τ (F.γ l ω)) + W2.W2 (empγ τ (F.γ l ω)) B := W2.W2_triangle _ _ _
    _ ≤ W2.W2 A (empγ τ (F.γ l ω)) + (W2.W2 (empγ τ (F.γ l ω)) (empγ τ' (F.γ l ω)) +
          W2.W2 (empγ τ' (F.γ l ω)) B) := add_le_add le_rfl (W2.W2_triangle _ _ _)
    _ ≤ e + (ENNReal.ofReal (√m * (D.Kc 𝒯 * δ)) + e) := by
        rw [W2.W2_comm A]
        exact add_le_add ha (add_le_add (F.emp_lip hg hτ hτ' hδ0 hδ) hb)
    _ = _ := by rw [add_left_comm, ENNReal.add_halves]

/-- **Mean-square Lipschitz increments**: `∫(x_a − x_b)² dL_∞(τ) ≤ K²|τ_a − τ_b|²`. -/
theorem Flow.lim_incr (τ : Fin m → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯) (a b : Fin m) :
    Integrable (fun x => (x a - x b) ^ 2) (F.lim h𝒯 τ hτ) ∧
      ∫ x, (x a - x b) ^ 2 ∂(F.lim h𝒯 τ hτ) ≤ (D.Kc 𝒯 * |τ a - τ b|) ^ 2 := by
  refine ⟨(F.lim_isLim h𝒯 τ hτ).integrable_incr a b, ?_⟩
  have := F.Z.neκ
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set ζ : EuclideanSpace ℝ (Fin m) → ℝ := fun x => (x a - x b) ^ 2
  have hb : ∀ x, |ζ x| ≤ 4 * (1 + ‖x‖ ^ 2) := fun x => by
    have ha : |x a| ≤ ‖x‖ := PiLp.norm_apply_le x a
    have hb : |x b| ≤ ‖x‖ := PiLp.norm_apply_le x b
    have : |x a - x b| ≤ 2 * ‖x‖ := (abs_sub _ _).trans (by linarith)
    simp only [ζ]
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) this 2]
  have hconv := F.lim_conv h𝒯 τ hτ ζ (by fun_prop) 4 (by norm_num) hb ε hε
  have hconv' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
  rw [ENNReal.toReal_zero] at hconv'
  have hsum := (bad_tendsto F.Z).add hconv'
  rw [add_zero] at hsum
  obtain ⟨l, ω, hω⟩ := exists_not_mem (P := D.Pq q)
    (B := fun l => {ω | ¬ D.Good ω} ∪
      {ω | ε ≤ |∫ x, ζ x ∂(empγ τ (F.γ l ω)) - ∫ x, ζ x ∂(F.lim h𝒯 τ hτ)|})
    (squeeze_zero (fun _ => measureReal_nonneg) (fun l => measureReal_union_le _ _) hsum)
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le, not_not] at hω
  obtain ⟨hg, hc⟩ := hω
  have hp : (0:ℝ) < q l := by exact_mod_cast F.Z.pos l
  have e : ∫ x, ζ x ∂(empγ τ (F.γ l ω)) = (q l : ℝ)⁻¹ * ‖F.γ l ω (τ a) - F.γ l ω (τ b)‖ ^ 2 := by
    rw [empγ, integral_empM, Fintype.card_fin, EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ζ, Real.norm_eq_abs, sq_abs]
  have h1 := F.incr hg (hτ b) (hτ a)
  have h2 : (q l : ℝ)⁻¹ * ‖F.γ l ω (τ a) - F.γ l ω (τ b)‖ ^ 2 ≤ (D.Kc 𝒯 * |τ a - τ b|) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, Real.sq_sqrt hp.le] at this
    rw [inv_mul_le_iff₀ hp]; linarith
  rw [e] at hc
  have := (abs_lt.1 hc).1
  linarith

/-- **Uniformity in time**: `sup_{τ ∈ [0,𝒯]^m} W₂(emp(τ), L_∞(τ)) → 0` in probability. -/
theorem Flow.unif_time (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun l => (D.Pq q l).real {ω | ∃ τ : Fin m → ℝ, ∃ hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯,
      ENNReal.ofReal ε < W2.W2 (empγ τ (F.γ l ω)) (F.lim h𝒯 τ hτ)}) atTop (𝓝 0) := by
  have := F.Z.neκ
  set K := D.Kc 𝒯
  have hK := Kc_nonneg (D := D) 𝒯
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * √m * K * 𝒯 / ε)
  have hN1 : (0:ℝ) < N + 1 := by positivity
  set δ : ℝ := 𝒯 / (N + 1)
  have hδ0 : 0 ≤ δ := by positivity
  have hδε : 2 * (√m * (K * δ)) ≤ ε / 2 := by
    have h1 : 4 * (√m * K * 𝒯) ≤ ε * (N + 1) := by
      have := (div_lt_iff₀ hε).1 hN; nlinarith
    have h2 : √m * K * 𝒯 / (N + 1) ≤ ε / 4 := by rw [div_le_iff₀ hN1]; nlinarith
    have e : √m * (K * δ) = √m * K * 𝒯 / (N + 1) := by simp only [δ]; ring
    rw [e]; linarith
  set gt : (Fin m → Fin (N + 2)) → Fin m → ℝ := fun g i => 𝒯 * ((g i : ℕ) : ℝ) / (N + 1)
  have hgt : ∀ g i, gt g i ∈ Set.Icc 0 𝒯 := fun g i => by
    refine ⟨by positivity, ?_⟩
    have : ((g i : ℕ) : ℝ) ≤ N + 1 := by
      have := (g i).2; exact_mod_cast Nat.lt_succ_iff.1 this
    rw [div_le_iff₀ hN1]; nlinarith
  have hround : ∀ τ : Fin m → ℝ, (∀ i, τ i ∈ Set.Icc 0 𝒯) → ∃ g, ∀ i, |τ i - gt g i| ≤ δ := by
    intro τ hτ
    have hfl : ∀ i, ⌊τ i * (N + 1) / 𝒯⌋₊ < N + 2 := fun i => by
      have : τ i * (N + 1) / 𝒯 ≤ ((N + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ h𝒯]; push_cast; nlinarith [(hτ i).2]
      exact Nat.lt_succ_of_le (Nat.floor_le_of_le this)
    refine ⟨fun i => ⟨_, hfl i⟩, fun i => ?_⟩
    show |τ i - 𝒯 * ((⌊τ i * (N + 1) / 𝒯⌋₊ : ℕ) : ℝ) / (N + 1)| ≤ δ
    set x := τ i * (N + 1) / 𝒯 with hx
    have hx0 : 0 ≤ x := by have := (hτ i).1; positivity
    have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one x
    have key : τ i - 𝒯 * ((⌊x⌋₊ : ℕ) : ℝ) / (N + 1) = 𝒯 * (x - ⌊x⌋₊) / (N + 1) := by
      rw [hx]; field_simp
    rw [key, abs_of_nonneg (div_nonneg (mul_nonneg h𝒯.le (by linarith)) hN1.le)]
    simp only [δ]
    rw [div_le_div_iff_of_pos_right hN1]
    have := mul_le_mul_of_nonneg_left (by linarith : x - (⌊x⌋₊ : ℝ) ≤ 1) h𝒯.le
    linarith
  have hsum := (bad_tendsto F.Z).add (tendsto_finsetSum (Finset.univ : Finset (Fin m → Fin (N + 2)))
    fun g _ => F.lim_W2 h𝒯 (gt g) (hgt g) (ENNReal.ofReal (ε / 2)) (by simp; linarith))
  simp only [Finset.sum_const_zero, add_zero] at hsum
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun l => ?_) hsum
  refine (measureReal_mono (s₂ := {ω | ¬ D.Good ω} ∪ ⋃ g, {ω | ENNReal.ofReal (ε / 2) <
    W2.W2 (empγ (gt g) (F.γ l ω)) (F.lim h𝒯 (gt g) (hgt g))}) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_iUnion_fintype_le _)))
  rintro ω ⟨τ, hτ, hbad⟩
  by_contra hc
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_iUnion, not_or, not_exists, not_lt, not_not] at hc
  obtain ⟨hg, hall⟩ := hc
  obtain ⟨g, hgδ⟩ := hround τ hτ
  have : IsProbabilityMeasure (empγ τ (F.γ l ω)) := empM_prob _
  have : IsProbabilityMeasure (empγ (gt g) (F.γ l ω)) := empM_prob _
  have h1 := F.emp_lip hg hτ (hgt g) hδ0 hgδ
  have h2 := F.lim_lip h𝒯 (hgt g) hτ hδ0 fun i => by rw [abs_sub_comm]; exact hgδ i
  have h3 : W2.W2 (empγ τ (F.γ l ω)) (F.lim h𝒯 τ hτ) ≤ ENNReal.ofReal ε := by
    calc _ ≤ W2.W2 (empγ τ (F.γ l ω)) (empγ (gt g) (F.γ l ω)) +
          W2.W2 (empγ (gt g) (F.γ l ω)) (F.lim h𝒯 τ hτ) := W2.W2_triangle _ _ _
      _ ≤ W2.W2 (empγ τ (F.γ l ω)) (empγ (gt g) (F.γ l ω)) +
          (W2.W2 (empγ (gt g) (F.γ l ω)) (F.lim h𝒯 (gt g) (hgt g)) +
            W2.W2 (F.lim h𝒯 (gt g) (hgt g)) (F.lim h𝒯 τ hτ)) := add_le_add le_rfl (W2.W2_triangle _ _ _)
      _ ≤ ENNReal.ofReal (√m * (K * δ)) + (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (√m * (K * δ))) :=
          add_le_add h1 (add_le_add (hall g) h2)
      _ = ENNReal.ofReal (2 * (√m * (K * δ)) + ε / 2) := by
          have h0 : 0 ≤ √m * (K * δ) := by positivity
          rw [← ENNReal.ofReal_add (by linarith) h0, ← ENNReal.ofReal_add h0 (by linarith)]
          ring_nf
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
  exact absurd hbad (not_lt.2 h3)

end Flowlim

/-! ### The law on path space (Kolmogorov extension) -/

section Path

variable {𝒯 : ℝ} (h𝒯 : 0 < 𝒯)

/-- The times of a finite set `J ⊆ [0, 𝒯]`, enumerated. -/
noncomputable def τJ (J : Finset (Set.Icc (0:ℝ) 𝒯)) : Fin J.card → ℝ :=
  fun i => ((J.equivFin.symm i : Set.Icc (0:ℝ) 𝒯) : ℝ)

lemma hτJ (J : Finset (Set.Icc (0:ℝ) 𝒯)) : ∀ i, τJ J i ∈ Set.Icc 0 𝒯 :=
  fun i => (J.equivFin.symm i : Set.Icc (0:ℝ) 𝒯).2

/-- Relabel `ℝ^{Fin |J|}` as `ℝ^J`. -/
noncomputable def eJ (J : Finset (Set.Icc (0:ℝ) 𝒯)) (x : EuclideanSpace ℝ (Fin J.card)) : J → ℝ :=
  fun j => x (J.equivFin j)

lemma continuous_eJ (J : Finset (Set.Icc (0:ℝ) 𝒯)) : Continuous (eJ J) :=
  continuous_pi fun j => (EuclideanSpace.proj (𝕜 := ℝ) (J.equivFin j)).continuous

variable (F : Flow D q)

/-- The finite-dimensional laws `L_∞(J)` on `ℝ^J`. -/
noncomputable def PJ (J : Finset (Set.Icc (0:ℝ) 𝒯)) : Measure (J → ℝ) :=
  (F.lim h𝒯 (τJ J) (hτJ J)).map (eJ J)

instance PJ_prob (J : Finset (Set.Icc (0:ℝ) 𝒯)) : IsProbabilityMeasure (PJ h𝒯 F J) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_eJ J).measurable.aemeasurable).2 inferInstance

/-- **The laws `L_∞(J)` form a projective family.** -/
theorem PJ_projective :
    IsProjectiveMeasureFamily (α := fun _ : Set.Icc (0:ℝ) 𝒯 => ℝ) (fun J => PJ h𝒯 F J) := by
  intro I J hJI
  set σ : Fin J.card → Fin I.card :=
    fun i => I.equivFin ⟨(J.equivFin.symm i : Set.Icc (0:ℝ) 𝒯), hJI (J.equivFin.symm i).2⟩
  have hτ : τJ J = τJ I ∘ σ := by funext i; simp [τJ, σ]
  have hc := lim_consistent σ (F.lim_isLim h𝒯 (τJ I) (hτJ I))
    ((F.lim_isLim h𝒯 (τJ J) (hτJ J)).congr hτ (hτ' := fun i => hτJ I (σ i)))
  show (F.lim h𝒯 (τJ J) (hτJ J)).map (eJ J) = ((F.lim h𝒯 (τJ I) (hτJ I)).map (eJ I)).map (Finset.restrict₂ (π := fun _ : Set.Icc (0:ℝ) 𝒯 => ℝ) hJI)
  rw [hc, Measure.map_map (continuous_eJ J).measurable (projL σ).continuous.measurable,
    Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : Set.Icc (0:ℝ) 𝒯 => ℝ) hJI)
      (continuous_eJ I).measurable]
  congr 1
  funext x j
  simp [eJ, σ, Finset.restrict₂]

/-- **`rem:gd-ct` on path space.** There is a probability measure `P` on `ℝ^{[0,𝒯]}` whose finite-dimensional
marginals are the limit laws `L_∞(J)`, and whose increments are mean-square Lipschitz:
`E(x_t − x_s)² ≤ K²|t − s|²`. -/
theorem path_law : ∃ P : Measure (Set.Icc (0:ℝ) 𝒯 → ℝ), IsProbabilityMeasure P ∧
    (∀ J : Finset (Set.Icc (0:ℝ) 𝒯), P.map (Finset.restrict J) = (F.lim h𝒯 (τJ J) (hτJ J)).map (eJ J)) ∧
    ∀ s t : Set.Icc (0:ℝ) 𝒯, Integrable (fun x => (x t - x s) ^ 2) P ∧
      ∫ x, (x t - x s) ^ 2 ∂P ≤ (D.Kc 𝒯 * |(t : ℝ) - s|) ^ 2 := by
  have hP := PJ_projective h𝒯 F
  refine ⟨projectiveLimit (α := fun _ : Set.Icc (0:ℝ) 𝒯 => ℝ) (fun J => PJ h𝒯 F J) hP, inferInstance,
    fun J => isProjectiveLimit_projectiveLimit hP J, fun s t => ?_⟩
  set P := projectiveLimit (α := fun _ : Set.Icc (0:ℝ) 𝒯 => ℝ) (fun J => PJ h𝒯 F J) hP
  set J : Finset (Set.Icc (0:ℝ) 𝒯) := {s, t}
  have hs : s ∈ J := by simp [J]
  have ht : t ∈ J := by simp [J]
  set f : (J → ℝ) → ℝ := fun y => (y ⟨t, ht⟩ - y ⟨s, hs⟩) ^ 2
  have hf : Continuous f := by fun_prop
  have hm : P.map (Finset.restrict J) = PJ h𝒯 F J := isProjectiveLimit_projectiveLimit hP J
  have e1 : (fun x : Set.Icc (0:ℝ) 𝒯 → ℝ => (x t - x s) ^ 2) = f ∘ Finset.restrict J := rfl
  set a := J.equivFin ⟨t, ht⟩
  set b := J.equivFin ⟨s, hs⟩
  have e2 : f ∘ eJ J = fun x => (x a - x b) ^ 2 := rfl
  have hτab : τJ J a - τJ J b = (t : ℝ) - s := by simp [τJ, a, b]
  obtain ⟨hI, hB⟩ := F.lim_incr h𝒯 (τJ J) (hτJ J) a b
  rw [hτab] at hB
  have hfi : Integrable f (PJ h𝒯 F J) := by
    rw [PJ, integrable_map_measure hf.aestronglyMeasurable (continuous_eJ J).measurable.aemeasurable, e2]
    exact hI
  refine ⟨?_, ?_⟩
  · rw [e1, ← integrable_map_measure hf.aestronglyMeasurable (Finset.measurable_restrict J).aemeasurable, hm]
    exact hfi
  · show ∫ x, f (Finset.restrict J x) ∂P ≤ _
    rw [← integral_map (Finset.measurable_restrict J).aemeasurable (hf.aestronglyMeasurable), hm, PJ,
      integral_map (continuous_eJ J).measurable.aemeasurable hf.aestronglyMeasurable]
    exact hB

end Path

end GDPop

end FrozenCGMT.MSR
