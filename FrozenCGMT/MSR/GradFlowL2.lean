/-
**`rem:gd-ct`: convergence of the empirical law of whole paths in `L²(0, 𝒯)`.**

The continuous-time statements of `thm:ben-ct` are about functionals of whole trajectories in `L²(0, T)`. This file
gives the same statement for non-convex gradient flow: for every bounded Lipschitz functional `Ψ` on `L²(0, 𝒯)`,
`p⁻¹ Σ_j Ψ(γ_j)` converges in probability to a deterministic limit `c(Ψ)` (`Flow.paths_conv`), where `γ_j` is the
trajectory `t ↦ γ_j(t)` of coordinate `j`. So the empirical law of the paths converges weakly in probability, in the
bounded-Lipschitz sense on `L²(0, 𝒯)`.

The proof compares each path with its step interpolation on the grid `t_k = k𝒯/(N+1)` (`stepF`, `Estep`). The
vector speed bound `‖γ(t) − γ(s)‖ ≤ K|t − s|√p` of `Flow.incr` gives
`Σ_j ‖γ_j − step_N γ_j‖²_{L²} ≤ 𝒯K²δ²p` (`sum_dist_sq`), so the averaged error is `≤ L√𝒯Kδ` uniformly in `p` on the
good event. The step interpolations are functions of the values at the grid times, whose empirical laws converge
(`Flow.lim_conv`). The limits `c_N` are Cauchy, and `c(Ψ) = lim_N ∫ Ψ ∘ Estep_N dL_∞(t_0, …, t_N)`.
-/
import FrozenCGMT.MSR.GradFlowPath
import Mathlib.Probability.Process.Kolmogorov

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

/-! ### `L²(0, 𝒯)` and step functions -/

/-- Lebesgue measure on `[0, 𝒯)`. -/
noncomputable abbrev μT (𝒯 : ℝ) : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico 0 𝒯)

noncomputable instance (𝒯 : ℝ) : IsFiniteMeasure (μT 𝒯) := isFiniteMeasure_restrict.2 (by simp)

/-- `L²(0, 𝒯)`. -/
noncomputable abbrev L2T (𝒯 : ℝ) := Lp ℝ 2 (μT 𝒯)

lemma normSq_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ a, f a ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ((hf.coeFn_toLp).mono fun a ha => ?_)
  simp only
  rw [real_inner_self_eq_norm_sq, ha, Real.norm_eq_abs, sq_abs]

variable {𝒯 : ℝ}

/-- The grid times `t_k = k𝒯/(N+1)`, `k = 0, …, N`. -/
noncomputable def tgrid (𝒯 : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ := 𝒯 * k / (N + 1)

lemma tgrid_mem (h𝒯 : 0 < 𝒯) (N : ℕ) (k : Fin (N + 1)) : tgrid 𝒯 N k ∈ Set.Icc 0 𝒯 := by
  have hN : (0:ℝ) < N + 1 := by positivity
  refine ⟨by unfold tgrid; positivity, ?_⟩
  have : (k : ℝ) ≤ N + 1 := by have := k.2; exact_mod_cast this.le
  unfold tgrid; rw [div_le_iff₀ hN]; nlinarith

/-- The cell `[t_k, t_k + δ)`. -/
noncomputable def cell (𝒯 : ℝ) (N : ℕ) (k : Fin (N + 1)) : Set ℝ := Set.Ico (tgrid 𝒯 N k) (tgrid 𝒯 N k + 𝒯 / (N + 1))

/-- The step function with value `x_k` on the cell `k`. -/
noncomputable def stepF (𝒯 : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin (N + 1))) (t : ℝ) : ℝ :=
  ∑ k, (cell 𝒯 N k).indicator (fun _ => x k) t

/-- The cell of a time `t ∈ [0, 𝒯)`. -/
noncomputable def kOf (h𝒯 : 0 < 𝒯) (N : ℕ) {t : ℝ} (ht : t ∈ Set.Ico 0 𝒯) : Fin (N + 1) :=
  ⟨⌊t / (𝒯 / (N + 1))⌋₊, by
    have hN : (0:ℝ) < N + 1 := by positivity
    have h : t / (𝒯 / (N + 1)) < ((N + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]; push_cast
      have := ht.2; field_simp; nlinarith
    exact (Nat.floor_lt (by have := ht.1; positivity)).2 h⟩

lemma mem_cell_iff (h𝒯 : 0 < 𝒯) (N : ℕ) {t : ℝ} (ht : t ∈ Set.Ico 0 𝒯) (k : Fin (N + 1)) :
    t ∈ cell 𝒯 N k ↔ k = kOf h𝒯 N ht := by
  have hN : (0:ℝ) < N + 1 := by positivity
  have hδ : 0 < 𝒯 / (N + 1) := by positivity
  have hx : 0 ≤ t / (𝒯 / (N + 1)) := by have := ht.1; positivity
  rw [Fin.ext_iff, kOf, eq_comm (a := (k : ℕ)), Nat.floor_eq_iff hx, cell, Set.mem_Ico, tgrid,
    le_div_iff₀ hδ, div_lt_iff₀ hδ]
  have e : 𝒯 * (k : ℝ) / (N + 1) = k * (𝒯 / (N + 1)) := by ring
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

lemma stepF_apply (h𝒯 : 0 < 𝒯) (N : ℕ) (x : EuclideanSpace ℝ (Fin (N + 1))) {t : ℝ} (ht : t ∈ Set.Ico 0 𝒯) :
    stepF 𝒯 N x t = x (kOf h𝒯 N ht) := by
  unfold stepF
  rw [Finset.sum_eq_single (kOf h𝒯 N ht)]
  · exact Set.indicator_of_mem ((mem_cell_iff h𝒯 N ht _).2 rfl) _
  · intro k _ hk
    exact Set.indicator_of_notMem (fun h => hk ((mem_cell_iff h𝒯 N ht k).1 h)) _
  · simp



lemma abs_stepF_le (N : ℕ) (x : EuclideanSpace ℝ (Fin (N + 1))) (t : ℝ) : |stepF 𝒯 N x t| ≤ ∑ k, |x k| := by
  unfold stepF
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  by_cases h : t ∈ cell 𝒯 N k
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

lemma measurable_stepF (N : ℕ) (x : EuclideanSpace ℝ (Fin (N + 1))) : Measurable (stepF 𝒯 N x) :=
  Finset.measurable_sum _ fun k _ => measurable_const.indicator measurableSet_Ico

lemma memLp_stepF (N : ℕ) (x : EuclideanSpace ℝ (Fin (N + 1))) : MemLp (stepF 𝒯 N x) 2 (μT 𝒯) :=
  MemLp.of_bound (measurable_stepF N x).aestronglyMeasurable _ (ae_of_all _ fun t => by
    rw [Real.norm_eq_abs]; exact abs_stepF_le N x t)

lemma stepF_add (N : ℕ) (x y : EuclideanSpace ℝ (Fin (N + 1))) :
    stepF 𝒯 N (x + y) = stepF 𝒯 N x + stepF 𝒯 N y := by
  funext t
  simp only [stepF, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : t ∈ cell 𝒯 N k <;> simp [h]

lemma stepF_smul (N : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    stepF 𝒯 N (c • x) = c • stepF 𝒯 N x := by
  funext t
  simp only [stepF, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : t ∈ cell 𝒯 N k <;> simp [h]

variable (𝒯) in
/-- **The step interpolation** `x ↦ Σ_k x_k 1_{[t_k, t_{k+1})}` as a linear map into `L²(0, 𝒯)`. -/
noncomputable def EstepL (N : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) →ₗ[ℝ] L2T 𝒯 where
  toFun x := (memLp_stepF N x).toLp _
  map_add' x y := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (stepF_add N x y))
  map_smul' c x := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (stepF_smul N c x))

lemma continuous_EstepL (N : ℕ) : Continuous (EstepL 𝒯 N) := LinearMap.continuous_of_finiteDimensional _

/-- The coordinates of a path continuous on `[0, 𝒯]` are in `L²(0, 𝒯)`. -/
lemma memLp_coord {p : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin p)) (hγ : ContinuousOn γ (Set.Icc 0 𝒯)) (j : Fin p) :
    MemLp (fun t => γ t j) 2 (μT 𝒯) := by
  have hc : ContinuousOn (fun t => γ t j) (Set.Icc 0 𝒯) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hγ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact MemLp.of_bound ((hc.mono Set.Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico) C
    ((ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ fun t ht => hC t (Set.Ico_subset_Icc_self ht)))

/-- The path of coordinate `j`, as an element of `L²(0, 𝒯)`. -/
noncomputable def pathL2 {p : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin p)) (hγ : ContinuousOn γ (Set.Icc 0 𝒯))
    (j : Fin p) : L2T 𝒯 :=
  (memLp_coord γ hγ j).toLp _

/-- The values of coordinate `j` at the grid times. -/
noncomputable def gv (𝒯 : ℝ) (N : ℕ) {p : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun k => γ (tgrid 𝒯 N k) j

/-- **Step approximation of the paths**: `Σ_j ‖γ_j − step_N γ_j‖²_{L²} ≤ 𝒯B²` if `‖γ(t) − γ(t_{k(t)})‖ ≤ B`. -/
lemma sum_dist_sq (h𝒯 : 0 < 𝒯) (N : ℕ) {p : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin p))
    (hγ : ContinuousOn γ (Set.Icc 0 𝒯)) {B : ℝ}
    (hB : ∀ t (ht : t ∈ Set.Ico 0 𝒯), ‖γ t - γ (tgrid 𝒯 N (kOf h𝒯 N ht))‖ ≤ B) :
    ∑ j, ‖pathL2 γ hγ j - EstepL 𝒯 N (gv 𝒯 N γ j)‖ ^ 2 ≤ 𝒯 * B ^ 2 := by
  have hm : ∀ j, MemLp ((fun t => γ t j) - stepF 𝒯 N (gv 𝒯 N γ j)) 2 (μT 𝒯) := fun j =>
    (memLp_coord γ hγ j).sub (memLp_stepF N (gv 𝒯 N γ j))
  have e : ∀ j, pathL2 γ hγ j - EstepL 𝒯 N (gv 𝒯 N γ j) = (hm j).toLp _ := fun j =>
    (MemLp.toLp_sub (memLp_coord γ hγ j) (memLp_stepF N (gv 𝒯 N γ j))).symm
  simp_rw [e, normSq_toLp]
  rw [← integral_finsetSum _ fun j _ => (hm j).integrable_sq]
  calc ∫ t, ∑ j, ((fun t => γ t j) - stepF 𝒯 N (gv 𝒯 N γ j)) t ^ 2 ∂(μT 𝒯) ≤ ∫ _t, B ^ 2 ∂(μT 𝒯) := by
        refine integral_mono_ae (integrable_finsetSum _ fun j _ => (hm j).integrable_sq) (integrable_const _)
          ((ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ fun t ht => ?_))
        have e2 : ∑ j, ((fun t => γ t j) - stepF 𝒯 N (gv 𝒯 N γ j)) t ^ 2 =
            ‖γ t - γ (tgrid 𝒯 N (kOf h𝒯 N ht))‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Pi.sub_apply, stepF_apply h𝒯 N _ ht]
          simp [gv, Real.norm_eq_abs, sq_abs]
        show ∑ j, ((fun t => γ t j) - stepF 𝒯 N (gv 𝒯 N γ j)) t ^ 2 ≤ B ^ 2
        rw [e2]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB t ht) 2
    _ = 𝒯 * B ^ 2 := by
        rw [integral_const, smul_eq_mul]
        simp [Measure.real, h𝒯.le]

lemma avg_le_sqrt {p : ℕ} (hp : 0 < p) (a : Fin p → ℝ) :
    (p : ℝ)⁻¹ * ∑ j, a j ≤ √((p : ℝ)⁻¹ * ∑ j, a j ^ 2) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [mul_pow, inv_pow]
  calc ((p : ℝ) ^ 2)⁻¹ * (∑ j, a j) ^ 2 ≤ ((p : ℝ) ^ 2)⁻¹ * (p * ∑ j, a j ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

/-! ### Convergence of the empirical law of the paths -/

namespace GDPop

variable {D : GDPop} {q : ℕ → ℕ}

lemma Flow.cont (F : Flow D q) (l : ℕ) (ω : Ωg (Fin (D.Nn (q l))) (Fin (q l))) :
    ContinuousOn (F.γ l ω) (Set.Icc 0 𝒯) := (F.hγ l ω).cont.mono Set.Icc_subset_Ici_self

/-- On the good event, the paths are within `L√𝒯Kδ` of their step interpolations, on average. -/
lemma Flow.step_close (F : Flow D q) (h𝒯 : 0 < 𝒯) (N : ℕ) {Ψ : L2T 𝒯 → ℝ} {L : ℝ≥0}
    (hΨ : LipschitzWith L Ψ) {l : ℕ} {ω : Ωg (Fin (D.Nn (q l))) (Fin (q l))} (hω : D.Good ω) :
    |(q l : ℝ)⁻¹ * ∑ j, Ψ (pathL2 (F.γ l ω) (F.cont l ω) j) -
      (q l : ℝ)⁻¹ * ∑ j, Ψ (EstepL 𝒯 N (gv 𝒯 N (F.γ l ω) j))| ≤
      L * (√𝒯 * (D.Kc 𝒯 * (𝒯 / (N + 1)))) := by
  have hp : 0 < q l := F.Z.pos l
  have hp' : (0:ℝ) < q l := by exact_mod_cast hp
  have hN : (0:ℝ) < N + 1 := by positivity
  set δ := 𝒯 / (N + 1)
  set K := D.Kc 𝒯
  have hK := Kc_nonneg (D := D) 𝒯
  set d : Fin (q l) → ℝ := fun j => ‖pathL2 (F.γ l ω) (F.cont l ω) j - EstepL 𝒯 N (gv 𝒯 N (F.γ l ω) j)‖
  have hB : ∀ t (ht : t ∈ Set.Ico 0 𝒯),
      ‖F.γ l ω t - F.γ l ω (tgrid 𝒯 N (kOf h𝒯 N ht))‖ ≤ K * δ * √(q l) := fun t ht => by
    have hc := (mem_cell_iff h𝒯 N ht (kOf h𝒯 N ht)).2 rfl
    refine (F.incr hω (tgrid_mem h𝒯 N _) (Set.Ico_subset_Icc_self ht)).trans ?_
    have : |t - tgrid 𝒯 N (kOf h𝒯 N ht)| ≤ δ := by
      rw [abs_of_nonneg (by linarith [hc.1])]; linarith [hc.2]
    gcongr
  have hS := sum_dist_sq h𝒯 N (F.γ l ω) (F.cont l ω) hB
  have h1 : |(q l : ℝ)⁻¹ * ∑ j, Ψ (pathL2 (F.γ l ω) (F.cont l ω) j) -
      (q l : ℝ)⁻¹ * ∑ j, Ψ (EstepL 𝒯 N (gv 𝒯 N (F.γ l ω) j))| ≤ (q l : ℝ)⁻¹ * ∑ j, L * d j := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hp')]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)) (inv_nonneg.2 hp'.le)
    have := hΨ.dist_le_mul (pathL2 (F.γ l ω) (F.cont l ω) j) (EstepL 𝒯 N (gv 𝒯 N (F.γ l ω) j))
    rwa [Real.dist_eq, dist_eq_norm] at this
  refine h1.trans ?_
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((avg_le_sqrt hp d).trans ?_) L.2
  have h2 : (q l : ℝ)⁻¹ * ∑ j, d j ^ 2 ≤ (√𝒯 * (K * δ)) ^ 2 := by
    rw [inv_mul_le_iff₀ hp']
    calc ∑ j, d j ^ 2 ≤ 𝒯 * (K * δ * √(q l)) ^ 2 := hS
      _ = (q l : ℝ) * (√𝒯 * (K * δ)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp'.le, Real.sq_sqrt h𝒯.le]; ring
  calc √((q l : ℝ)⁻¹ * ∑ j, d j ^ 2) ≤ √((√𝒯 * (K * δ)) ^ 2) := Real.sqrt_le_sqrt h2
    _ = √𝒯 * (K * δ) := Real.sqrt_sq (by positivity)

/-- **`rem:gd-ct`, whole paths**: for every bounded Lipschitz functional `Ψ` on `L²(0, 𝒯)`, the empirical average
`p⁻¹ Σ_j Ψ(γ_j)` over the coordinate paths converges in probability to a deterministic limit `c`, which is the
limit of `∫ Ψ ∘ Estep_N dL_∞(t_0, …, t_N)` as `N → ∞`. -/
theorem Flow.paths_conv (F : Flow D q) (h𝒯 : 0 < 𝒯) (Ψ : L2T 𝒯 → ℝ) {L : ℝ≥0} (hΨ : LipschitzWith L Ψ)
    {M : ℝ} (hM : ∀ f, |Ψ f| ≤ M) :
    ∃ c : ℝ, Tendsto (fun N : ℕ => ∫ x, Ψ (EstepL 𝒯 N x) ∂(F.lim h𝒯 (tgrid 𝒯 N) (tgrid_mem h𝒯 N))) atTop (𝓝 c) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun l => (D.Pq q l).real
        {ω | ε ≤ |(q l : ℝ)⁻¹ * ∑ j, Ψ (pathL2 (F.γ l ω) (F.cont l ω) j) - c|}) atTop (𝓝 0) := by
  have := F.Z.neκ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set r : ℕ → ℝ := fun N => L * (√𝒯 * (D.Kc 𝒯 * (𝒯 / (N + 1))))
  have hK := Kc_nonneg (D := D) 𝒯
  have hr0 : ∀ N, 0 ≤ r N := fun N => by positivity
  have hrA : ∀ N N', N ≤ N' → r N' ≤ r N := fun N N' h => by
    have : (N : ℝ) ≤ N' := by exact_mod_cast h
    simp only [r]; gcongr
  have hr : Tendsto r atTop (𝓝 0) := by
    have h := ((tendsto_const_div_atTop_nhds_zero_nat 𝒯).comp (tendsto_add_atTop_nat 1)).const_mul
      (L * (√𝒯 * D.Kc 𝒯))
    rw [mul_zero] at h
    refine h.congr fun N => ?_
    simp [r]; ring
  set cN : ℕ → ℝ := fun N => ∫ x, Ψ (EstepL 𝒯 N x) ∂(F.lim h𝒯 (tgrid 𝒯 N) (tgrid_mem h𝒯 N))
  set A : ∀ l, Ωg (Fin (D.Nn (q l))) (Fin (q l)) → ℝ :=
    fun l ω => (q l : ℝ)⁻¹ * ∑ j, Ψ (pathL2 (F.γ l ω) (F.cont l ω) j)
  set aN : ℕ → ∀ l, Ωg (Fin (D.Nn (q l))) (Fin (q l)) → ℝ :=
    fun N l ω => (q l : ℝ)⁻¹ * ∑ j, Ψ (EstepL 𝒯 N (gv 𝒯 N (F.γ l ω) j))
  -- the grid averages converge
  have hconv : ∀ N (ε : ℝ), 0 < ε →
      Tendsto (fun l => (D.Pq q l).real {ω | ε ≤ |aN N l ω - cN N|}) atTop (𝓝 0) := by
    intro N ε hε
    have h := F.lim_conv h𝒯 (tgrid 𝒯 N) (tgrid_mem h𝒯 N) (fun x => Ψ (EstepL 𝒯 N x))
      (hΨ.continuous.comp (continuous_EstepL N)) M hM0
      (fun x => (hM _).trans (le_mul_of_one_le_right hM0 (by nlinarith [sq_nonneg ‖x‖]))) ε hε
    have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at h'
    refine h'.congr fun l => ?_
    simp only [Function.comp_apply, Measure.real]
    congr 2
    ext ω
    simp only [Set.mem_setOf_eq, aN, cN, empγ, integral_empM, Fintype.card_fin]
    rfl
  -- the limits are Cauchy
  have hcl : ∀ N N', |cN N - cN N'| ≤ r N + r N' := by
    intro N N'
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hsum := ((bad_tendsto F.Z).add (hconv N (ε / 2) (by positivity))).add (hconv N' (ε / 2) (by positivity))
    rw [add_zero, add_zero] at hsum
    obtain ⟨l, ω, hω⟩ := exists_not_mem (P := D.Pq q)
      (B := fun l => {ω | ¬ D.Good ω} ∪ {ω | ε / 2 ≤ |aN N l ω - cN N|} ∪ {ω | ε / 2 ≤ |aN N' l ω - cN N'|})
      (squeeze_zero (fun _ => measureReal_nonneg) (fun l => (measureReal_union_le _ _).trans
        (add_le_add_left (measureReal_union_le _ _) _)) hsum)
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le, not_not] at hω
    obtain ⟨⟨hg, h1⟩, h2⟩ := hω
    have h3 : |A l ω - aN N l ω| ≤ r N := F.step_close h𝒯 N hΨ hg
    have h4 : |A l ω - aN N' l ω| ≤ r N' := F.step_close h𝒯 N' hΨ hg
    have e1 := abs_sub_lt_iff.1 h1
    have e2 := abs_sub_lt_iff.1 h2
    have e3 := abs_le.1 h3
    have e4 := abs_le.1 h4
    rw [abs_lt]
    constructor <;> linarith
  have hcs : CauchySeq cN := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * r N) (fun n m N hn hm => ?_) (by simpa using hr.const_mul 2)
    rw [Real.dist_eq]
    have := hcl n m
    linarith [hrA N n hn, hrA N m hm]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcs
  have hcN : ∀ N, |cN N - c| ≤ 2 * r N := fun N => by
    refine le_of_tendsto (tendsto_const_nhds.sub hc).abs ?_
    filter_upwards [eventually_ge_atTop N] with N' hN'
    linarith [hcl N N', hrA N N' hN']
  refine ⟨c, hc, fun ε hε => ?_⟩
  -- choose `N` with `3 r_N < ε/2`
  obtain ⟨N, hN⟩ := (hr.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε / 6))).exists
  have hsum := (bad_tendsto F.Z).add (hconv N (ε / 2) (by positivity))
  rw [add_zero] at hsum
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun l => ?_) hsum
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hn
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le, not_not] at hn hω
  obtain ⟨hg, h1⟩ := hn
  have h3 : |A l ω - aN N l ω| ≤ r N := F.step_close h𝒯 N hΨ hg
  have h5 := hcN N
  have : |A l ω - c| < ε := by
    calc |A l ω - c| ≤ |A l ω - aN N l ω| + |aN N l ω - cN N| + |cN N - c| :=
          (abs_sub_le _ (cN N) _).trans (add_le_add_left (abs_sub_le _ _ _) _)
      _ < r N + ε / 2 + 2 * r N := by linarith
      _ < ε := by linarith
  exact absurd hω (not_le.2 this)


/-! ### The Kolmogorov condition for the path law -/

/-- **The limit law satisfies the Kolmogorov condition** `E|x_t − x_s|² ≤ K²|t − s|²` (exponents `2, 2`). This is
the hypothesis of the Kolmogorov–Chentsov theorem, which gives a modification with `β`-Hölder paths for `β < 1/2`;
that theorem is not in Mathlib, so the continuous modification itself is not formalised. -/
theorem path_law_kolmogorov (F : Flow D q) (h𝒯 : 0 < 𝒯) :
    ∃ P : Measure (Set.Icc (0:ℝ) 𝒯 → ℝ), IsProbabilityMeasure P ∧
      (∀ J : Finset (Set.Icc (0:ℝ) 𝒯), P.map (Finset.restrict J) = (F.lim h𝒯 (τJ J) (hτJ J)).map (eJ J)) ∧
      IsKolmogorovProcess (fun t (x : Set.Icc (0:ℝ) 𝒯 → ℝ) => x t) P 2 2 ((D.Kc 𝒯).toNNReal ^ 2) := by
  obtain ⟨P, hP, hJ, hI⟩ := path_law h𝒯 F
  refine ⟨P, hP, hJ, IsKolmogorovProcess.mk_of_secondCountableTopology (fun s => measurable_pi_apply s)
    (fun s t => ?_) (by norm_num) (by norm_num)⟩
  obtain ⟨hi, hle⟩ := hI s t
  have e1 : ∀ x : Set.Icc (0:ℝ) 𝒯 → ℝ, edist (x s) (x t) ^ (2:ℝ) = ENNReal.ofReal ((x t - x s) ^ 2) := by
    intro x
    rw [edist_dist, Real.dist_eq, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← neg_sub,
      neg_sq]
  simp_rw [e1]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg _)]
  have e2 : edist s t ^ (2:ℝ) = ENNReal.ofReal (|(t : ℝ) - s| ^ 2) := by
    rw [Subtype.edist_eq, edist_dist, Real.dist_eq, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
      abs_sub_comm]
  have e3 : (((D.Kc 𝒯).toNNReal ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (D.Kc 𝒯 ^ 2) := by
    rw [ENNReal.ofReal_pow (Kc_nonneg 𝒯), ENNReal.coe_pow]; rfl
  rw [e2, e3, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hle.trans (le_of_eq (by ring)))

end GDPop

end FrozenCGMT.MSR
