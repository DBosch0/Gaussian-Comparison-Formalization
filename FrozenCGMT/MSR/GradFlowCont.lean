/-
**`rem:gd-ct`: the limit as a law on continuous paths, and the whole-path limit as an integral.**

The path-space law of `MSR/GradFlowPath` satisfies `E(x_s − x_t)² ≤ K²|s − t|²`, so by the Kolmogorov–Chentsov
theorem of `MSR/KolmogorovChentsov` it has a continuous modification. Its law `μ` on `C([0, 𝒯], ℝ)` has the
finite-dimensional marginals `L_∞(τ)` (`Flow.cont_law`).

The whole-path limit of `MSR/GradFlowL2` is then an integral against `μ`: for bounded Lipschitz `Ψ` on `L²(0, 𝒯)`,
`p⁻¹ Σ_j Ψ(γ_j) → ∫ Ψ(ι f) dμ(f)` in probability, where `ι : C([0, 𝒯]) → L²(0, 𝒯)` is the inclusion. The proof
writes `c_N = ∫ Ψ(step_N f) dμ(f)`. It then uses dominated convergence and the convergence `step_N f → ι f` in `L²`,
which holds for every continuous `f` by uniform continuity. So the empirical law of the paths converges weakly in
probability, in the bounded-Lipschitz sense, to the image of `μ` in `L²(0, 𝒯)`.
-/
import FrozenCGMT.MSR.GradFlowL2
import FrozenCGMT.MSR.KolmogorovChentsov

open Finset MeasureTheory WithLp ProbabilityTheory Filter Topology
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

variable {𝒯 : ℝ}

/-! ### The inclusion `C([0, 𝒯]) → L²(0, 𝒯)` -/

/-- A continuous function on `[0, 𝒯]`, extended to `ℝ` by constants. -/
noncomputable def extC (h𝒯 : 0 < 𝒯) (f : C(Set.Icc (0:ℝ) 𝒯, ℝ)) : ℝ → ℝ := Set.IccExtend h𝒯.le f

lemma continuous_extC (h𝒯 : 0 < 𝒯) (f : C(Set.Icc (0:ℝ) 𝒯, ℝ)) : Continuous (extC h𝒯 f) :=
  f.continuous.Icc_extend'

lemma memLp_extC (h𝒯 : 0 < 𝒯) (f : C(Set.Icc (0:ℝ) 𝒯, ℝ)) : MemLp (extC h𝒯 f) 2 (μT 𝒯) :=
  MemLp.of_bound (continuous_extC h𝒯 f).aestronglyMeasurable ‖f‖ (ae_of_all _ fun t =>
    ContinuousMap.norm_coe_le_norm f _)

/-- The inclusion `ι : C([0, 𝒯]) → L²(0, 𝒯)`. -/
noncomputable def ιC (h𝒯 : 0 < 𝒯) (f : C(Set.Icc (0:ℝ) 𝒯, ℝ)) : L2T 𝒯 := (memLp_extC h𝒯 f).toLp _

/-- An `L²(0, 𝒯)` norm bound from a pointwise bound on `[0, 𝒯)`. -/
lemma norm_toLp_le (h𝒯 : 0 < 𝒯) {u : ℝ → ℝ} (hu : MemLp u 2 (μT 𝒯)) {B : ℝ} (hB0 : 0 ≤ B)
    (h : ∀ t ∈ Set.Ico 0 𝒯, |u t| ≤ B) : ‖hu.toLp u‖ ≤ √𝒯 * B := by
  rw [← Real.sqrt_sq (norm_nonneg _), normSq_toLp]
  calc √(∫ t, u t ^ 2 ∂(μT 𝒯)) ≤ √(∫ _t, B ^ 2 ∂(μT 𝒯)) := by
        refine Real.sqrt_le_sqrt (integral_mono_ae hu.integrable_sq (integrable_const _)
          ((ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ fun t ht => ?_)))
        show u t ^ 2 ≤ B ^ 2
        rw [← sq_abs (u t)]; exact pow_le_pow_left₀ (abs_nonneg _) (h t ht) 2
    _ = √𝒯 * B := by
        rw [integral_const, smul_eq_mul]
        simp only [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal h𝒯.le]
        rw [Real.sqrt_mul h𝒯.le, Real.sqrt_sq hB0]

lemma lipschitz_ιC (h𝒯 : 0 < 𝒯) : LipschitzWith ⟨√𝒯, Real.sqrt_nonneg _⟩ (ιC h𝒯) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_eq_norm, dist_eq_norm, ιC, ιC, ← MemLp.toLp_sub]
  refine norm_toLp_le h𝒯 _ (norm_nonneg _) fun t ht => ?_
  rw [Pi.sub_apply, extC, extC, Set.IccExtend_of_mem _ _ (Set.Ico_subset_Icc_self ht),
    Set.IccExtend_of_mem _ _ (Set.Ico_subset_Icc_self ht), ← ContinuousMap.sub_apply, ← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm _ _

/-- The values of a continuous function at the grid times. -/
noncomputable def gridC (h𝒯 : 0 < 𝒯) (N : ℕ) (f : C(Set.Icc (0:ℝ) 𝒯, ℝ)) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun k => f ⟨tgrid 𝒯 N k, tgrid_mem h𝒯 N k⟩

/-- **Step interpolations of a continuous function converge to it in `L²(0, 𝒯)`.** -/
lemma step_tendsto (h𝒯 : 0 < 𝒯) (f : C(Set.Icc (0:ℝ) 𝒯, ℝ)) :
    Tendsto (fun N => EstepL 𝒯 N (gridC h𝒯 N f)) atTop (𝓝 (ιC h𝒯 f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous f.continuous)
  set η := ε / (2 * (√𝒯 + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hf⟩ := huc η hη
  obtain ⟨N0, hN0⟩ := exists_nat_gt (𝒯 / δ)
  refine ⟨N0, fun N hN => ?_⟩
  have hN1 : (0:ℝ) < N + 1 := by positivity
  have hmesh : 𝒯 / (N + 1) < δ := by
    rw [div_lt_iff₀ hN1]
    rw [div_lt_iff₀ hδ] at hN0
    have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  rw [dist_comm, dist_eq_norm, ιC]
  have e : (memLp_extC h𝒯 f).toLp _ - EstepL 𝒯 N (gridC h𝒯 N f) =
      ((memLp_extC h𝒯 f).sub (memLp_stepF N (gridC h𝒯 N f))).toLp _ :=
    (MemLp.toLp_sub (memLp_extC h𝒯 f) (memLp_stepF N (gridC h𝒯 N f))).symm
  rw [e]
  refine lt_of_le_of_lt (norm_toLp_le h𝒯 _ hη.le fun t ht => ?_) ?_
  · rw [Pi.sub_apply, stepF_apply h𝒯 N _ ht, extC, Set.IccExtend_of_mem _ _ (Set.Ico_subset_Icc_self ht)]
    have hc := (mem_cell_iff h𝒯 N ht (kOf h𝒯 N ht)).2 rfl
    refine (hf ?_).le
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by simp only; linarith [hc.1])]
    simp only
    have := hc.2
    linarith
  · have h1 : √𝒯 * η ≤ ε / 2 := by
      simp only [η]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.sqrt_nonneg 𝒯]
    linarith

namespace GDPop

variable {D : GDPop} {q : ℕ → ℕ}

/-- **The path-space law has the marginals `L_∞(τ)`** at any finite family of times. -/
lemma path_law_marg (F : Flow D q) (h𝒯 : 0 < 𝒯) {P : Measure (Set.Icc (0:ℝ) 𝒯 → ℝ)}
    (hJ : ∀ J : Finset (Set.Icc (0:ℝ) 𝒯), P.map (Finset.restrict J) = (F.lim h𝒯 (τJ J) (hτJ J)).map (eJ J))
    {m : ℕ} (τ : Fin m → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯) :
    P.map (fun x => WithLp.toLp 2 fun i => x ⟨τ i, hτ i⟩) = F.lim h𝒯 τ hτ := by
  classical
  set J : Finset (Set.Icc (0:ℝ) 𝒯) := Finset.univ.image fun i => (⟨τ i, hτ i⟩ : Set.Icc (0:ℝ) 𝒯)
  have hmem : ∀ i, (⟨τ i, hτ i⟩ : Set.Icc (0:ℝ) 𝒯) ∈ J := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  set σ : Fin m → Fin J.card := fun i => J.equivFin ⟨_, hmem i⟩
  have hτσ : τJ J ∘ σ = τ := by funext i; simp [τJ, σ]
  have hB : D.IsLim 𝒯 h𝒯 (τJ J ∘ σ) (fun i => hτJ J (σ i)) (F.lim h𝒯 τ hτ) :=
    (F.lim_isLim h𝒯 τ hτ).congr hτσ.symm
  have hc := lim_consistent σ (F.lim_isLim h𝒯 (τJ J) (hτJ J)) hB
  set g : (J → ℝ) → EuclideanSpace ℝ (Fin m) := fun y => WithLp.toLp 2 fun i => y ⟨⟨τ i, hτ i⟩, hmem i⟩
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply _)
  have hge : g ∘ eJ J = projL σ := by
    funext x; ext i; simp [g, eJ, projL, σ]
  have hfun : (fun x : Set.Icc (0:ℝ) 𝒯 → ℝ => WithLp.toLp 2 fun i => x ⟨τ i, hτ i⟩) = g ∘ Finset.restrict J := rfl
  rw [hfun, ← Measure.map_map hg.measurable (measurable_pi_iff.2 fun j => measurable_pi_apply _), hJ J,
    Measure.map_map hg.measurable (continuous_eJ J).measurable, hge, hc]

/-- **`rem:gd-ct`, continuous paths and whole paths.** There is a probability law `μ` on `C([0, 𝒯], ℝ)` whose
finite-dimensional marginals are the limits `L_∞(τ)`. For every bounded Lipschitz `Ψ` on `L²(0, 𝒯)`, the empirical
average `p⁻¹ Σ_j Ψ(γ_j)` over the coordinate paths converges in probability to `∫ Ψ(ι f) dμ(f)`. -/
theorem Flow.cont_law (F : Flow D q) (h𝒯 : 0 < 𝒯) :
    ∃ μ : Measure C(Set.Icc (0:ℝ) 𝒯, ℝ), IsProbabilityMeasure μ ∧
      (∀ {m : ℕ} (τ : Fin m → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯),
        μ.map (fun f => WithLp.toLp 2 fun i => f ⟨τ i, hτ i⟩) = F.lim h𝒯 τ hτ) ∧
      ∀ (Ψ : L2T 𝒯 → ℝ) {L : ℝ≥0}, LipschitzWith L Ψ → ∀ {M : ℝ}, (∀ g, |Ψ g| ≤ M) →
        ∀ ε : ℝ, 0 < ε → Tendsto (fun l => (D.Pq q l).real
          {ω | ε ≤ |(q l : ℝ)⁻¹ * ∑ j, Ψ (pathL2 (F.γ l ω) (F.cont l ω) j) - ∫ f, Ψ (ιC h𝒯 f) ∂μ|})
          atTop (𝓝 0) := by
  obtain ⟨P, hP, hJ, hI⟩ := path_law h𝒯 F
  obtain ⟨Z, hZm, hZ⟩ := KC.exists_continuous_modification (P := P) h𝒯 (fun t x => x t)
    (fun t => measurable_pi_apply t) (Kc_nonneg 𝒯) (fun s t => hI t s)
  have hZa : AEMeasurable Z P := hZm.aemeasurable
  have hev : ∀ {m : ℕ} (τ : Fin m → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯),
      Continuous (fun f : C(Set.Icc (0:ℝ) 𝒯, ℝ) => WithLp.toLp 2 fun i => f ⟨τ i, hτ i⟩) :=
    fun τ hτ => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_eval_const _)
  have hmarg : ∀ {m : ℕ} (τ : Fin m → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯),
      (P.map Z).map (fun f => WithLp.toLp 2 fun i => f ⟨τ i, hτ i⟩) = F.lim h𝒯 τ hτ := by
    intro m τ hτ
    rw [AEMeasurable.map_map_of_aemeasurable (hev τ hτ).measurable.aemeasurable hZa,
      ← path_law_marg F h𝒯 hJ τ hτ]
    refine Measure.map_congr ?_
    filter_upwards [ae_all_iff.2 fun i => hZ ⟨τ i, hτ i⟩] with x hx
    simp only [Function.comp_apply]
    exact congrArg (WithLp.toLp 2) (funext fun i => hx i)
  refine ⟨P.map Z, (Measure.isProbabilityMeasure_map_iff hZa).2 hP, hmarg, fun Ψ L hΨ M hM ε hε => ?_⟩
  obtain ⟨c, hc, hconv⟩ := F.paths_conv h𝒯 Ψ hΨ hM
  have hlim : Tendsto (fun N : ℕ => ∫ x, Ψ (EstepL 𝒯 N x) ∂(F.lim h𝒯 (tgrid 𝒯 N) (tgrid_mem h𝒯 N))) atTop
      (𝓝 (∫ f, Ψ (ιC h𝒯 f) ∂(P.map Z))) := by
    have e : ∀ N : ℕ, ∫ x, Ψ (EstepL 𝒯 N x) ∂(F.lim h𝒯 (tgrid 𝒯 N) (tgrid_mem h𝒯 N)) =
        ∫ f, Ψ (EstepL 𝒯 N (gridC h𝒯 N f)) ∂(P.map Z) := fun N => by
      rw [← hmarg (tgrid 𝒯 N) (tgrid_mem h𝒯 N)]
      exact integral_map (f := fun x => Ψ (EstepL 𝒯 N x)) (hev _ _).measurable.aemeasurable
        (hΨ.continuous.comp (continuous_EstepL N)).aestronglyMeasurable
    simp_rw [e]
    refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun N => ?_) (integrable_const M)
      (fun N => ae_of_all _ fun f => by rw [Real.norm_eq_abs]; exact hM _)
      (ae_of_all _ fun f => (hΨ.continuous.tendsto _).comp (step_tendsto h𝒯 f))
    exact (hΨ.continuous.comp ((continuous_EstepL N).comp (hev _ _))).aestronglyMeasurable
  rw [← tendsto_nhds_unique hc hlim]
  exact hconv ε hε

end GDPop

end FrozenCGMT.MSR
