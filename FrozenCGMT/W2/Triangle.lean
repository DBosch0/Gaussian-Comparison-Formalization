/-
**The triangle inequality for `W₂` (gluing lemma).**

* `glue`: for couplings `π₁` of `(μ, ν)` and `π₂` of `(ν, λ)` on a standard Borel normed space, disintegrating both
  with respect to `ν` and taking the conditionally independent product gives a measure `γ` on `E × (E × E)` with
  `(y, x)`-marginal `π₁.swap` and `(y, z)`-marginal `π₂`; its `(x, z)`-marginal couples `μ` and `λ`.
* `W2_triangle`: `W₂(μ, λ) ≤ W₂(μ, ν) + W₂(ν, λ)` with `W₂ = (W2sq)^{1/2}` (Minkowski in `L²(γ)`).
-/
import FrozenCGMT.W2.Wasserstein
import FrozenCGMT.LongTime.Limit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.W2

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [StandardBorelSpace E]

/-- `W₂ = (W2sq)^{1/2}`. -/
noncomputable def W2 (μ ν : Measure E) : ℝ≥0∞ := W2sq μ ν ^ (1 / 2 : ℝ)

/-- The transport cost of a measure on `E × E`. -/
noncomputable def cost (π : Measure (E × E)) : ℝ≥0∞ := ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π

lemma measurable_costFn : Measurable fun p : E × E => ‖p.1 - p.2‖ₑ ^ 2 :=
  ((measurable_fst.sub measurable_snd).enorm).pow_const 2

lemma isProb_of_coupling {π : Measure (E × E)} {μ ν : Measure E} [IsProbabilityMeasure μ]
    (h : IsCoupling π μ ν) : IsProbabilityMeasure π := by
  constructor
  have := congrArg (fun m : Measure E => m Set.univ) h.fst
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at this
  rw [this, measure_univ]

/-- **Gluing lemma.** -/
theorem glue {μ ν la : Measure E} [IsProbabilityMeasure ν] {π1 π2 : Measure (E × E)}
    (h1 : IsCoupling π1 μ ν) (h2 : IsCoupling π2 ν la) :
    ∃ σ : Measure (E × E), IsCoupling σ μ la ∧
      cost σ ^ (1 / 2 : ℝ) ≤ cost π1 ^ (1 / 2 : ℝ) + cost π2 ^ (1 / 2 : ℝ) := by
  have : IsProbabilityMeasure π2 := isProb_of_coupling h2
  set ρ1 := π1.map Prod.swap
  have hρ1 : IsCoupling ρ1 ν μ := ⟨by rw [Measure.map_map measurable_fst measurable_swap]; exact h1.snd,
    by rw [Measure.map_map measurable_snd measurable_swap]; exact h1.fst⟩
  have : IsProbabilityMeasure ρ1 := isProb_of_coupling hρ1
  set κ1 := ρ1.condKernel
  set κ2 := π2.condKernel
  have hd1 : ν ⊗ₘ κ1 = ρ1 := by
    have := ρ1.disintegrate ρ1.condKernel
    rwa [Measure.fst, hρ1.fst] at this
  have hd2 : ν ⊗ₘ κ2 = π2 := by
    have := π2.disintegrate π2.condKernel
    rwa [Measure.fst, h2.fst] at this
  set γ : Measure (E × (E × E)) := ν ⊗ₘ (κ1 ×ₖ κ2)
  have hg1 : γ.map (Prod.map id Prod.fst) = ρ1 := by
    rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod, hd1]
  have hg2 : γ.map (Prod.map id Prod.snd) = π2 := by
    rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod, hd2]
  set σ := γ.map Prod.snd
  have hm1 : Measurable (Prod.map id Prod.fst : E × (E × E) → E × E) := measurable_id.prodMap measurable_fst
  have hm2 : Measurable (Prod.map id Prod.snd : E × (E × E) → E × E) := measurable_id.prodMap measurable_snd
  have hσ : IsCoupling σ μ la := by
    constructor
    · rw [Measure.map_map measurable_fst measurable_snd]
      have : (Prod.fst ∘ Prod.snd : E × (E × E) → E) = Prod.snd ∘ Prod.map id Prod.fst := rfl
      rw [this, ← Measure.map_map measurable_snd hm1, hg1, hρ1.snd]
    · rw [Measure.map_map measurable_snd measurable_snd]
      have : (Prod.snd ∘ Prod.snd : E × (E × E) → E) = Prod.snd ∘ Prod.map id Prod.snd := rfl
      rw [this, ← Measure.map_map measurable_snd hm2, hg2, h2.snd]
  refine ⟨σ, hσ, ?_⟩
  set f : E × (E × E) → ℝ≥0∞ := fun q => ‖q.2.1 - q.1‖ₑ
  set g : E × (E × E) → ℝ≥0∞ := fun q => ‖q.1 - q.2.2‖ₑ
  have hf : Measurable f := (measurable_snd.fst.sub measurable_fst).enorm
  have hg : Measurable g := (measurable_fst.sub measurable_snd.snd).enorm
  have c1 : ∫⁻ q, f q ^ (2:ℝ) ∂γ = cost π1 := by
    simp_rw [ENNReal.rpow_two]
    have e : (fun q => f q ^ 2) = (fun p : E × E => ‖p.2 - p.1‖ₑ ^ 2) ∘ Prod.map id Prod.fst := rfl
    have mc : Measurable fun p : E × E => ‖p.2 - p.1‖ₑ ^ 2 :=
      ((measurable_snd.sub measurable_fst).enorm).pow_const 2
    rw [e, show lintegral γ ((fun p : E × E => ‖p.2 - p.1‖ₑ ^ 2) ∘ Prod.map id Prod.fst) =
      ∫⁻ p, ‖p.2 - p.1‖ₑ ^ 2 ∂(γ.map (Prod.map id Prod.fst)) from (lintegral_map mc hm1).symm, hg1,
      lintegral_map mc measurable_swap]
    rfl
  have c2 : ∫⁻ q, g q ^ (2:ℝ) ∂γ = cost π2 := by
    simp_rw [ENNReal.rpow_two]
    have e : (fun q => g q ^ 2) = (fun p : E × E => ‖p.1 - p.2‖ₑ ^ 2) ∘ Prod.map id Prod.snd := rfl
    rw [e, show lintegral γ ((fun p : E × E => ‖p.1 - p.2‖ₑ ^ 2) ∘ Prod.map id Prod.snd) =
      ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂(γ.map (Prod.map id Prod.snd)) from (lintegral_map measurable_costFn hm2).symm, hg2]
    rfl
  have cσ : cost σ ≤ ∫⁻ q, (f + g) q ^ (2:ℝ) ∂γ := by
    rw [cost, lintegral_map measurable_costFn measurable_snd]
    refine lintegral_mono fun q => ?_
    rw [ENNReal.rpow_two]
    gcongr
    calc ‖q.2.1 - q.2.2‖ₑ = ‖(q.2.1 - q.1) + (q.1 - q.2.2)‖ₑ := by rw [sub_add_sub_cancel]
      _ ≤ _ := eNorm_add_le _ _
  have hmk := ENNReal.lintegral_Lp_add_le (hf.aemeasurable (μ := γ)) (hg.aemeasurable (μ := γ)) (p := 2) one_le_two
  rw [c1, c2] at hmk
  exact (ENNReal.rpow_le_rpow cσ (by norm_num)).trans hmk

/-- **Triangle inequality for `W₂`.** -/
theorem W2_triangle (μ ν la : Measure E) [IsProbabilityMeasure ν] : W2 μ la ≤ W2 μ ν + W2 ν la := by
  unfold W2 W2sq
  have hr : (0:ℝ) < 1 / 2 := by norm_num
  simp_rw [ENNReal.iInf_rpow_of_pos hr]
  refine ENNReal.le_iInf_add_iInf fun π1 π2 => ENNReal.le_iInf_add_iInf fun h1 h2 => ?_
  obtain ⟨σ, hσ, hc⟩ := glue h1 h2
  refine le_trans ?_ hc
  exact iInf₂_le σ hσ

lemma W2sq_comm_le (μ ν : Measure E) : W2sq ν μ ≤ W2sq μ ν := by
  refine le_iInf₂ fun π h => ?_
  have hc : IsCoupling (π.map Prod.swap) ν μ :=
    ⟨by rw [Measure.map_map measurable_fst measurable_swap]; exact h.snd,
     by rw [Measure.map_map measurable_snd measurable_swap]; exact h.fst⟩
  refine (W2sq_le hc).trans (le_of_eq ?_)
  rw [lintegral_map measurable_costFn measurable_swap]
  refine lintegral_congr fun q => ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← enorm_neg, neg_sub]

lemma W2_comm (μ ν : Measure E) : W2 μ ν = W2 ν μ := by
  unfold W2; rw [le_antisymm (W2sq_comm_le ν μ) (W2sq_comm_le μ ν)]

/-- **Diagonal coupling**: `W₂²(n⁻¹Σ δ_{a_j}, n⁻¹Σ δ_{b_j}) ≤ n⁻¹ Σ_j ‖a_j − b_j‖²`. In `thm:longtime` this gives
`W₂(L̂_T, L̂_∞) ≤ p^{-1/2}‖w_T − w_∞‖` for the pairs `(w_{0,j}, w_{T,j})`. -/
lemma W2sq_emp_le {α : Type*} [Fintype α] (a b : α → E) :
    W2sq (FrozenCGMT.Bridge.empM a) (FrozenCGMT.Bridge.empM b) ≤ (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ j, ‖a j - b j‖ₑ ^ 2 := by
  have hc : IsCoupling (FrozenCGMT.Bridge.empM fun j => (a j, b j)) (FrozenCGMT.Bridge.empM a) (FrozenCGMT.Bridge.empM b) := by
    constructor
    · rw [FrozenCGMT.Bridge.empM, FrozenCGMT.Bridge.empM, Measure.map_smul,
        Measure.map_finset_sum measurable_fst.aemeasurable]
      · simp only [Measure.map_dirac' measurable_fst]
      · exact measurable_fst.aemeasurable
    · rw [FrozenCGMT.Bridge.empM, FrozenCGMT.Bridge.empM, Measure.map_smul,
        Measure.map_finset_sum measurable_snd.aemeasurable]
      · simp only [Measure.map_dirac' measurable_snd]
      · exact measurable_snd.aemeasurable
  refine (W2sq_le hc).trans (le_of_eq ?_)
  simp only [FrozenCGMT.Bridge.empM, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_dirac' _ measurable_costFn]

/-- **`thm:longtime`(ii)–(iii) for `W₂`, the limit argument.** Random empirical laws `L̂_T`, `L̂_∞` (probability
measures for every `ω`), deterministic DMFT laws `L_T`, with
* `W₂(L̂_T, L̂_∞) ≤ c_T` with probability → 1 for each `T` (from (i) and `W2sq_emp_le`),
* `W₂(L̂_T, L_T) → 0` in probability for each `T` (`thm:obs-w2` in the setting of `thm:nonconvex`).
Then (a) `W₂(L_T, L_{T'}) ≤ c_T + c_{T'}`, so `(L_T)` is `W₂`-Cauchy when `c_T → 0`; and (b) for any law `L_∞`
with `W₂(L_T, L_∞) → 0` (the limit, which exists by completeness of `(P₂, W₂)`), `W₂(L_T, L_∞) ≤ c_T` and
`W₂(L̂_∞, L_∞) → 0` in probability. -/
theorem longtime_W2 {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] (P : ∀ p, Measure (Ω p))
    [∀ p, IsProbabilityMeasure (P p)] (Lh : ℕ → ∀ p, Ω p → Measure E) (Lhi : ∀ p, Ω p → Measure E)
    (hLh : ∀ T p ω, IsProbabilityMeasure (Lh T p ω)) (hLhi : ∀ p ω, IsProbabilityMeasure (Lhi p ω))
    (L : ℕ → Measure E) [∀ T, IsProbabilityMeasure (L T)] (c : ℕ → ℝ≥0∞)
    (h1 : ∀ T, Tendsto (fun p => (P p).real {ω | ¬ W2 (Lh T p ω) (Lhi p ω) ≤ c T}) atTop (𝓝 0))
    (h2 : ∀ T, ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun p => (P p).real {ω | ε < W2 (Lh T p ω) (L T)}) atTop (𝓝 0)) :
    (∀ T T', W2 (L T) (L T') ≤ c T + c T') ∧
    (∀ Linf : Measure E, Tendsto (fun T => W2 (L T) Linf) atTop (𝓝 0) →
      Tendsto c atTop (𝓝 0) →
      (∀ T, W2 (L T) Linf ≤ c T) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun p => (P p).real {ω | ε < W2 (Lhi p ω) Linf}) atTop (𝓝 0)) := by
  -- (a)
  have partA : ∀ T T', W2 (L T) (L T') ≤ c T + c T' := by
    intro T T'
    refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
    set ε : ℝ≥0∞ := (e : ℝ≥0∞) / 2
    have hε : 0 < ε := ENNReal.div_pos (by exact_mod_cast he.ne') (by norm_num)
    obtain ⟨p, ω, hω⟩ := FrozenCGMT.LongTime.exists_good P (s := ![
      fun p => {ω | ¬ W2 (Lh T p ω) (Lhi p ω) ≤ c T},
      fun p => {ω | ¬ W2 (Lh T' p ω) (Lhi p ω) ≤ c T'},
      fun p => {ω | ε < W2 (Lh T p ω) (L T)},
      fun p => {ω | ε < W2 (Lh T' p ω) (L T')}])
      (fun i => by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> first | exact h1 _ | exact h2 _ _ hε)
    have a0 := hω 0; have a1 := hω 1; have a2 := hω 2; have a3 := hω 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Set.mem_ofPred_eq, not_not,
      not_lt] at a0 a1 a2 a3
    have := hLh T p ω; have := hLh T' p ω; have := hLhi p ω
    calc W2 (L T) (L T') ≤ W2 (L T) (Lh T p ω) + W2 (Lh T p ω) (L T') := W2_triangle _ _ _
      _ ≤ W2 (L T) (Lh T p ω) + (W2 (Lh T p ω) (Lhi p ω) + W2 (Lhi p ω) (L T')) := by
          gcongr; exact W2_triangle _ _ _
      _ ≤ W2 (L T) (Lh T p ω) + (W2 (Lh T p ω) (Lhi p ω) + (W2 (Lhi p ω) (Lh T' p ω) +
            W2 (Lh T' p ω) (L T'))) := by gcongr; exact W2_triangle _ _ _
      _ ≤ ε + (c T + (c T' + ε)) := by
          rw [W2_comm (L T), W2_comm (Lhi p ω)]
          gcongr
      _ = c T + c T' + (ε + ε) := by ring
      _ = c T + c T' + e := by rw [ENNReal.add_halves]
  refine ⟨partA, fun Linf hL hc => ?_⟩
  -- (b), the bound `W₂(L_T, L_∞) ≤ c_T`
  have partB : ∀ T, W2 (L T) Linf ≤ c T := by
    intro T
    have hlim : Tendsto (fun T' => c T + c T' + W2 (L T') Linf) atTop (𝓝 (c T + 0 + 0)) :=
      (tendsto_const_nhds.add hc).add hL
    rw [add_zero, add_zero] at hlim
    refine ge_of_tendsto hlim (Eventually.of_forall fun T' => ?_)
    exact (W2_triangle _ (L T') _).trans (by gcongr; exact partA T T')
  refine ⟨partB, fun ε0 hε0 => ?_⟩
  -- reduce to a finite `ε`
  set ε := min ε0 1
  have hε : 0 < ε := lt_min hε0 one_pos
  have hεt : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hsub0 : ∀ p, {ω | ε0 < W2 (Lhi p ω) Linf} ⊆ {ω | ε < W2 (Lhi p ω) Linf} := fun p ω hω =>
    show ε < _ from lt_of_le_of_lt (min_le_left _ _) hω
  refine squeeze_zero (fun p => measureReal_nonneg) (fun p => measureReal_mono (hsub0 p)) ?_
  -- (b), convergence in probability of `W₂(L̂_∞, L_∞)`
  rw [Metric.tendsto_atTop]
  intro r hr
  -- choose `T` with `2 c_T < ε`
  have hc2 : Tendsto (fun T => c T + c T) atTop (𝓝 0) := by simpa using hc.add hc
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨T, hT⟩ := (hc2.eventually (gt_mem_nhds hε2)).exists
  have hsum : Tendsto (fun p => (P p).real {ω | ¬ W2 (Lh T p ω) (Lhi p ω) ≤ c T} +
      (P p).real {ω | ε / 2 < W2 (Lh T p ω) (L T)}) atTop (𝓝 0) := by
    simpa using (h1 T).add (h2 T _ hε2)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hsum r hr
  refine ⟨N, fun p hp => ?_⟩
  have hN' := hN p hp
  rw [Real.dist_eq, sub_zero] at hN' ⊢
  have hsub : {ω | ε < W2 (Lhi p ω) Linf} ⊆ {ω | ¬ W2 (Lh T p ω) (Lhi p ω) ≤ c T} ∪
      {ω | ε / 2 < W2 (Lh T p ω) (L T)} := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hn hω
    have := hLh T p ω; have := hLhi p ω
    have : W2 (Lhi p ω) Linf ≤ c T + ε / 2 + c T := by
      calc W2 (Lhi p ω) Linf ≤ W2 (Lhi p ω) (Lh T p ω) + W2 (Lh T p ω) Linf := W2_triangle _ _ _
        _ ≤ W2 (Lhi p ω) (Lh T p ω) + (W2 (Lh T p ω) (L T) + W2 (L T) Linf) := by
            gcongr; exact W2_triangle _ _ _
        _ ≤ c T + (ε / 2 + c T) := by
            rw [W2_comm (Lhi p ω)]; gcongr
            · exact hn.1
            · exact hn.2
            · exact partB T
        _ = c T + ε / 2 + c T := by ring
    have h3 : c T + ε / 2 + c T < ε := by
      calc c T + ε / 2 + c T = (c T + c T) + ε / 2 := by ring
        _ < ε / 2 + ε / 2 := by gcongr; exact ENNReal.div_ne_top hεt (by norm_num)
        _ = ε := ENNReal.add_halves ε
    exact absurd (this.trans_lt h3) (not_lt.2 hω.le)
  have hmono := (measureReal_mono hsub).trans (measureReal_union_le (μ := P p) _ _)
  rw [abs_of_nonneg measureReal_nonneg]
  rw [abs_of_nonneg (by positivity)] at hN'
  linarith

end FrozenCGMT.W2
