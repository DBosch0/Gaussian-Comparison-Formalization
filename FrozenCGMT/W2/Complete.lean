/-
**Existence of the `W₂` limit of a `W₂`-Cauchy sequence** (what `thm:longtime`(ii) uses from completeness of
`(P₂, W₂)`), on a proper normed space.

* `cost_le_of_tendsto`: the transport cost `∫‖x − y‖²` is lower semicontinuous under weak convergence
  (truncation by bounded continuous functions, monotone convergence).
* `W2sq_le_of_tendsto`: if `μ_k → μ`, `ν_k → ν` weakly and `W₂²(μ_k, ν_k) < b` for all `k`, then `W₂²(μ, ν) ≤ b`
  (near-optimal couplings are tight, Prokhorov, marginals pass to the limit).
* `tight_of_W2`: a family of laws at `W₂`-distance `≤ B < ∞` from `δ₀` is tight (Markov).
* `exists_W2_limit`: if `W₂(L_n, L_m) ≤ c_n + c_m`, `c` antitone with `c_0 < ∞` and `c_n → 0`, and `L_0` has a
  finite second moment, then there is a probability law `L_∞` with `W₂(L_n, L_∞) ≤ c_n` for all `n`.
* `longtime_W2_full`: `thm:longtime`(ii)–(iii) for `W₂` without assuming the limit exists.
-/
import FrozenCGMT.W2.Triangle

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.W2

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [StandardBorelSpace E]

/-- The truncated cost `min(‖x − y‖², M)` as a bounded continuous function. -/
noncomputable def truncCost (M : ℝ≥0) : E × E →ᵇ ℝ≥0 :=
  mkOfBound ⟨fun p => min (‖p.1 - p.2‖₊ ^ 2) M, by fun_prop⟩ M (fun x y => by
    simp only [ContinuousMap.coe_mk, NNReal.dist_eq]
    have h1 : ((min (‖x.1 - x.2‖₊ ^ 2) M : ℝ≥0) : ℝ) ≤ M := by exact_mod_cast min_le_right _ _
    have h2 : ((min (‖y.1 - y.2‖₊ ^ 2) M : ℝ≥0) : ℝ) ≤ M := by exact_mod_cast min_le_right _ _
    rw [abs_le]; constructor <;> linarith [NNReal.coe_nonneg (min (‖x.1 - x.2‖₊ ^ 2) M),
      NNReal.coe_nonneg (min (‖y.1 - y.2‖₊ ^ 2) M)])

lemma truncCost_le (M : ℝ≥0) (p : E × E) : ((truncCost M p : ℝ≥0) : ℝ≥0∞) ≤ ‖p.1 - p.2‖ₑ ^ 2 := by
  simp only [truncCost, mkOfBound_coe, ContinuousMap.coe_mk]
  rw [eNorm_eq_nnNorm, ← ENNReal.coe_pow]
  exact_mod_cast min_le_left _ _

lemma iSup_truncCost (p : E × E) : (⨆ M : ℕ, ((truncCost (M : ℝ≥0) p : ℝ≥0) : ℝ≥0∞)) = ‖p.1 - p.2‖ₑ ^ 2 := by
  refine le_antisymm (iSup_le fun M => truncCost_le _ p) ?_
  refine le_iSup_of_le ⌈(‖p.1 - p.2‖₊ ^ 2 : ℝ≥0)⌉₊ ?_
  simp only [truncCost, mkOfBound_coe, ContinuousMap.coe_mk]
  rw [min_eq_left (Nat.le_ceil _), eNorm_eq_nnNorm, ENNReal.coe_pow]

lemma cost_eq_iSup (π : Measure (E × E)) :
    cost π = ⨆ M : ℕ, ∫⁻ p, ((truncCost (M : ℝ≥0) p : ℝ≥0) : ℝ≥0∞) ∂π := by
  rw [cost, ← lintegral_iSup]
  · simp_rw [iSup_truncCost]
  · intro M; exact (ENNReal.continuous_coe.comp (truncCost (M : ℝ≥0)).continuous).measurable
  · intro M N hMN p
    simp only [truncCost, mkOfBound_coe, ContinuousMap.coe_mk]
    exact_mod_cast min_le_min_left _ (by exact_mod_cast hMN)

/-- **Lower semicontinuity of the transport cost.** -/
theorem cost_le_of_tendsto {π : ℕ → ProbabilityMeasure (E × E)} {π0 : ProbabilityMeasure (E × E)}
    (hπ : Tendsto π atTop (𝓝 π0)) {b : ℝ≥0∞} (hb : ∀ k, cost (π k : Measure (E × E)) ≤ b) :
    cost (π0 : Measure (E × E)) ≤ b := by
  rw [cost_eq_iSup]
  refine iSup_le fun M => ?_
  have ht := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hπ (truncCost (M : ℝ≥0))
  refine le_of_tendsto' ht fun k => ?_
  exact (lintegral_mono fun p => truncCost_le _ p).trans (hb k)

/-- The range of a convergent sequence of probability measures is tight. -/
lemma tight_of_tendsto {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (h : Tendsto μs atTop (𝓝 μ)) :
    IsTightMeasureSet {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ Set.range μs} := by
  apply isTightMeasureSet_of_isCompact_closure
  exact h.isCompact_insert_range.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.subset_insert _ _) h.isCompact_insert_range.isClosed)

/-- **Weak limits do not increase `W₂²`.** -/
theorem W2sq_le_of_tendsto {μs νs : ℕ → ProbabilityMeasure E} {μ ν : ProbabilityMeasure E}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν)) {b : ℝ≥0∞}
    (hb : ∀ k, W2sq (μs k : Measure E) (νs k) < b) : W2sq (μ : Measure E) ν ≤ b := by
  -- near-optimal couplings
  have hex : ∀ k, ∃ π : Measure (E × E), IsCoupling π (μs k) (νs k) ∧ cost π < b := fun k => by
    have := hb k
    unfold W2sq at this
    obtain ⟨π, hπ⟩ := iInf_lt_iff.1 this
    obtain ⟨h, hπ'⟩ := iInf_lt_iff.1 hπ
    exact ⟨π, h, hπ'⟩
  choose π hπc hπb using hex
  have hπp : ∀ k, IsProbabilityMeasure (π k) := fun k => isProb_of_coupling (hπc k)
  set π' : ℕ → ProbabilityMeasure (E × E) := fun k => ⟨π k, hπp k⟩
  -- tightness of the couplings
  have hT : IsTightMeasureSet {((ρ : ProbabilityMeasure (E × E)) : Measure (E × E)) | ρ ∈ Set.range π'} := by
    apply IsTightMeasureSet.prodMk
    · refine (tight_of_tendsto hμ).subset ?_
      rintro _ ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
      exact ⟨μs k, ⟨k, rfl⟩, ((hπc k).fst).symm⟩
    · refine (tight_of_tendsto hν).subset ?_
      rintro _ ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
      exact ⟨νs k, ⟨k, rfl⟩, ((hπc k).snd).symm⟩
  obtain ⟨π0, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet hT).tendsto_subseq
    (x := π') fun k => subset_closure ⟨k, rfl⟩
  -- marginals pass to the limit
  have hfst : (π0 : Measure (E × E)).map Prod.fst = μ := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_fst
    have e : (fun k => (π' (φ k)).map Prod.fst) = μs ∘ φ := by
      funext k; apply Subtype.ext
      simp only [ProbabilityMeasure.toMeasure_map, Function.comp_apply]
      exact (hπc (φ k)).fst
    rw [Function.comp_def] at h1
    rw [e] at h1
    have := tendsto_nhds_unique h1 (hμ.comp hφ.tendsto_atTop)
    rw [← this]; rfl
  have hsnd : (π0 : Measure (E × E)).map Prod.snd = ν := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_snd
    have e : (fun k => (π' (φ k)).map Prod.snd) = νs ∘ φ := by
      funext k; apply Subtype.ext
      simp only [ProbabilityMeasure.toMeasure_map, Function.comp_apply]
      exact (hπc (φ k)).snd
    rw [Function.comp_def] at h1
    rw [e] at h1
    have := tendsto_nhds_unique h1 (hν.comp hφ.tendsto_atTop)
    rw [← this]; rfl
  refine (W2sq_le ⟨hfst, hsnd⟩).trans ?_
  exact cost_le_of_tendsto hlim fun k => (hπb (φ k)).le

lemma W2sq_eq_sq (μ ν : Measure E) : W2sq μ ν = W2 μ ν ^ 2 := by
  rw [W2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

lemma sqrt_sq_enn (b : ℝ≥0∞) : (b ^ 2) ^ (1 / 2 : ℝ) = b := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- The second moment is `W₂²(μ, δ₀)` (lower bound). -/
lemma moment_le_W2sq (μ : Measure E) : ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ ≤ W2sq μ (Measure.dirac 0) := by
  refine le_iInf₂ fun π h => ?_
  have hae : ∀ᵐ p ∂π, p.2 = 0 := by
    have h0 : ∀ᵐ x ∂(π.map Prod.snd), x = 0 := by rw [h.snd, ae_dirac_eq]; exact Filter.eventually_pure.2 rfl
    exact ae_of_ae_map measurable_snd.aemeasurable h0
  have e : ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π = ∫⁻ p, ‖p.1‖ₑ ^ 2 ∂π :=
    lintegral_congr_ae (hae.mono fun p hp => by simp only [hp, sub_zero])
  rw [e, ← h.fst, lintegral_map (measurable_eNorm.pow_const 2) measurable_fst]

/-- **Tightness from a `W₂` bound.** -/
lemma tight_of_W2 (L : ℕ → ProbabilityMeasure E) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h : ∀ n, W2 (L n : Measure E) (Measure.dirac 0) ≤ B) :
    IsTightMeasureSet {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ Set.range L} := by
  apply isTightMeasureSet_of_tendsto_measure_norm_gt
  set b := B.toReal
  have hmom : ∀ n, ∫⁻ x, ‖x‖ₑ ^ 2 ∂(L n : Measure E) ≤ ENNReal.ofReal (b ^ 2) := fun n => by
    refine (moment_le_W2sq _).trans ?_
    rw [W2sq_eq_sq, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB]
    exact pow_le_pow_left₀ (by positivity) (h n) 2
  have hup : ∀ r : ℝ, 0 < r → (⨆ μ ∈ {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ Set.range L},
      μ {x | r < ‖x‖}) ≤ ENNReal.ofReal (b ^ 2 / r ^ 2) := by
    intro r hr
    refine iSup₂_le ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have hr2 : ENNReal.ofReal (r ^ 2) ≠ 0 := by simp [hr.ne']
    calc (L n : Measure E) {x | r < ‖x‖} ≤ (L n : Measure E) {x | ENNReal.ofReal (r ^ 2) ≤ ‖x‖ₑ ^ 2} := by
          refine measure_mono fun x hx => ?_
          simp only [Set.mem_ofPred_eq] at hx ⊢
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le hx.le 2)
      _ ≤ (∫⁻ x, ‖x‖ₑ ^ 2 ∂(L n : Measure E)) / ENNReal.ofReal (r ^ 2) :=
          meas_ge_le_lintegral_div (measurable_eNorm.pow_const 2).aemeasurable hr2 ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (b ^ 2) / ENNReal.ofReal (r ^ 2) := by gcongr; exact hmom n
      _ = ENNReal.ofReal (b ^ 2 / r ^ 2) := (ENNReal.ofReal_div_of_pos (by positivity)).symm
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (b ^ 2 / r ^ 2)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun r => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with r hr using hup r hr

/-- **Existence of the `W₂` limit.** -/
theorem exists_W2_limit (L : ℕ → ProbabilityMeasure E) (c : ℕ → ℝ≥0∞) (hcA : Antitone c) (hc0 : c 0 ≠ ⊤)
    (hc : Tendsto c atTop (𝓝 0)) (hm : ∫⁻ x, ‖x‖ₑ ^ 2 ∂(L 0 : Measure E) ≠ ⊤)
    (hW : ∀ n m, W2 (L n : Measure E) (L m) ≤ c n + c m) :
    ∃ Linf : ProbabilityMeasure E, ∀ n, W2 (L n : Measure E) Linf ≤ c n := by
  -- tightness
  set B := c 0 + c 0 + W2 (L 0 : Measure E) (Measure.dirac 0)
  have hW0 : W2 (L 0 : Measure E) (Measure.dirac 0) ≠ ⊤ := by
    have : W2 (L 0 : Measure E) (Measure.dirac 0) ≤ (∫⁻ x, ‖x‖ₑ ^ 2 ∂(L 0 : Measure E)) ^ (1 / 2 : ℝ) := by
      refine ENNReal.rpow_le_rpow (le_of_eq ?_) (by norm_num)
      refine le_antisymm ?_ (moment_le_W2sq _)
      refine (W2sq_le (π := (L 0 : Measure E).prod (Measure.dirac 0)) ⟨by simp, by simp⟩).trans (le_of_eq ?_)
      rw [lintegral_prod _ measurable_costFn.aemeasurable]
      refine lintegral_congr fun x => ?_
      rw [lintegral_dirac' _ (by fun_prop), sub_zero]
    exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hm) this
  have hB : B ≠ ⊤ := by simp [B, hc0, hW0]
  have hT := tight_of_W2 L hB fun n => (W2_triangle _ (L 0 : Measure E) _).trans (by
    simp only [B]
    gcongr
    rw [W2_comm]; exact (hW 0 n).trans (by gcongr; exact hcA (Nat.zero_le n)))
  obtain ⟨Linf, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet hT).tendsto_subseq
    (x := L) fun k => subset_closure ⟨k, rfl⟩
  refine ⟨Linf, fun n => ?_⟩
  have hcn : c n ≠ ⊤ := ne_top_of_le_ne_top hc0 (hcA (Nat.zero_le n))
  refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
  set ε : ℝ≥0∞ := (e : ℝ≥0∞) / 2
  have hε : 0 < ε := ENNReal.div_pos (by exact_mod_cast he.ne') (by norm_num)
  have hεt : ε ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top (by norm_num)
  obtain ⟨k0, hk0⟩ := ((hc.comp hφ.tendsto_atTop).eventually (Iic_mem_nhds hε)).exists_forall_of_atTop
  have hsh : Tendsto (fun k => L (φ (k + k0))) atTop (𝓝 Linf) :=
    hlim.comp (tendsto_add_atTop_nat k0)
  have hbd : ∀ k, W2sq (L n : Measure E) (L (φ (k + k0))) < (c n + ε + ε) ^ 2 := fun k => by
    rw [W2sq_eq_sq]
    have h1 : W2 (L n : Measure E) (L (φ (k + k0))) ≤ c n + ε :=
      (hW _ _).trans (by gcongr; exact hk0 _ (Nat.le_add_left _ _))
    have h2 : c n + ε < c n + ε + ε := ENNReal.lt_add_right (by simp [hcn, hεt]) hε.ne'
    have h4 := ENNReal.rpow_lt_rpow (h1.trans_lt h2) (by norm_num : (0:ℝ) < 2)
    rwa [ENNReal.rpow_two, ENNReal.rpow_two] at h4
  have := W2sq_le_of_tendsto (tendsto_const_nhds (x := L n)) hsh hbd
  rw [W2sq_eq_sq] at this
  have h3 := ENNReal.rpow_le_rpow this (by norm_num : (0:ℝ) ≤ 1 / 2)
  rw [sqrt_sq_enn, sqrt_sq_enn] at h3
  calc W2 (L n : Measure E) Linf ≤ c n + ε + ε := h3
    _ = c n + e := by rw [add_assoc, ENNReal.add_halves]

/-- **`thm:longtime`(ii)–(iii) for `W₂`**, with the limit law constructed: under the hypotheses of `longtime_W2`, with
`c` antitone, `c_0 < ∞`, `c_T → 0` and `L_0` of finite second moment, there is a probability law `L_∞` with
`W₂(L_T, L_∞) ≤ c_T` for all `T` and `W₂(L̂_∞, L_∞) → 0` in probability. -/
theorem longtime_W2_full {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] (P : ∀ p, Measure (Ω p))
    [∀ p, IsProbabilityMeasure (P p)] (Lh : ℕ → ∀ p, Ω p → Measure E) (Lhi : ∀ p, Ω p → Measure E)
    (hLh : ∀ T p ω, IsProbabilityMeasure (Lh T p ω)) (hLhi : ∀ p ω, IsProbabilityMeasure (Lhi p ω))
    (L : ℕ → Measure E) [hL : ∀ T, IsProbabilityMeasure (L T)] (c : ℕ → ℝ≥0∞)
    (hcA : Antitone c) (hc0 : c 0 ≠ ⊤) (hc : Tendsto c atTop (𝓝 0))
    (hm : ∫⁻ x, ‖x‖ₑ ^ 2 ∂(L 0) ≠ ⊤)
    (h1 : ∀ T, Tendsto (fun p => (P p).real {ω | ¬ W2 (Lh T p ω) (Lhi p ω) ≤ c T}) atTop (𝓝 0))
    (h2 : ∀ T, ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun p => (P p).real {ω | ε < W2 (Lh T p ω) (L T)}) atTop (𝓝 0)) :
    ∃ Linf : ProbabilityMeasure E, (∀ T, W2 (L T) Linf ≤ c T) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun p => (P p).real {ω | ε < W2 (Lhi p ω) Linf}) atTop (𝓝 0) := by
  obtain ⟨hA, hB⟩ := longtime_W2 P Lh Lhi hLh hLhi L c h1 h2
  obtain ⟨Linf, hLinf⟩ := exists_W2_limit (fun T => ⟨L T, hL T⟩) c hcA hc0 hc hm hA
  have hconv : Tendsto (fun T => W2 (L T) Linf) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) hLinf
  exact ⟨Linf, hLinf, ((hB Linf hconv hc).2)⟩

end FrozenCGMT.W2
