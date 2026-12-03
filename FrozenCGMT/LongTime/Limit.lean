/-
**`thm:longtime`(ii)–(iii), the limit argument, in an abstract complete metric space.** Random points `Ŷ_T`, `Ŷ_∞`
(the empirical laws `L̂_T`, `L̂_∞`) and deterministic `L_T` (the DMFT laws) with

* `dist(Ŷ_T, Ŷ_∞) ≤ c_T` with probability → 1 (in the paper: `W₂(L̂_T, L̂_∞) ≤ ϱ(1−ημ)^{T−T₀}`, from (i)),
* `dist(Ŷ_T, L_T) → 0` in probability for each fixed `T` (in the paper: `thm:obs-w2` in the setting of
  `thm:nonconvex`, not formalised),
* `c` antitone with `c_T → 0`.

Then `(L_T)` converges to some `L_∞` with `dist(L_T, L_∞) ≤ c_T` (part (ii)) and `dist(Ŷ_∞, L_∞) → 0` in probability
(part (iii)) (`longtime_limit`). The instance with `W₂` on probability measures is not formalised (Mathlib has no
Wasserstein space), nor is the bound `W₂(L̂_T, L̂_∞) ≤ p^{-1/2}‖w_T − w_∞‖` (diagonal coupling).
-/
import Mathlib

open MeasureTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.LongTime

variable {A : Type*} [MetricSpace A] [CompleteSpace A]
  {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] (P : ∀ p, Measure (Ω p)) [∀ p, IsProbabilityMeasure (P p)]

/-- If finitely many sets have probabilities tending to zero, their complement is eventually nonempty. -/
lemma exists_good {s : Fin 4 → ∀ p, Set (Ω p)} (hs : ∀ i, Tendsto (fun p => (P p).real (s i p)) atTop (𝓝 0)) :
    ∃ p, ∃ ω : Ω p, ∀ i, ω ∉ s i p := by
  have hsum : Tendsto (fun p => ∑ i, (P p).real (s i p)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => hs i
  obtain ⟨p, hp⟩ := (hsum.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists
  by_contra h
  push_neg at h
  have hcov : (Set.univ : Set (Ω p)) ⊆ ⋃ i, s i p := fun ω _ => by
    obtain ⟨i, hi⟩ := h p ω; exact Set.mem_iUnion.2 ⟨i, hi⟩
  have := (measureReal_mono hcov).trans (measureReal_iUnion_fintype_le (μ := P p) (fun i => s i p))
  have h1 : (P p).real Set.univ = 1 := by simp
  linarith

theorem longtime_limit (Y : ℕ → ∀ p, Ω p → A) (Yinf : ∀ p, Ω p → A) (L : ℕ → A) (c : ℕ → ℝ)
    (hc : Antitone c) (hc0 : Tendsto c atTop (𝓝 0))
    (hE : ∀ T, Tendsto (fun p => (P p).real {ω | ¬ dist (Y T p ω) (Yinf p ω) ≤ c T}) atTop (𝓝 0))
    (hY : ∀ T, ∀ ε > 0, Tendsto (fun p => (P p).real {ω | ε < dist (Y T p ω) (L T)}) atTop (𝓝 0)) :
    ∃ Linf : A, Tendsto L atTop (𝓝 Linf) ∧ (∀ T, dist (L T) Linf ≤ c T) ∧
      ∀ ε > 0, Tendsto (fun p => (P p).real {ω | ε < dist (Yinf p ω) Linf}) atTop (𝓝 0) := by
  -- Step 1: `dist(L_T, L_T') ≤ c_T + c_T'`.
  have hLL : ∀ T T', dist (L T) (L T') ≤ c T + c T' := by
    intro T T'
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨p, ω, hω⟩ := exists_good P (s := ![
      fun p => {ω | ¬ dist (Y T p ω) (Yinf p ω) ≤ c T},
      fun p => {ω | ¬ dist (Y T' p ω) (Yinf p ω) ≤ c T'},
      fun p => {ω | ε / 2 < dist (Y T p ω) (L T)},
      fun p => {ω | ε / 2 < dist (Y T' p ω) (L T')}])
      (fun i => by fin_cases i; exacts [hE T, hE T', hY T _ (half_pos hε), hY T' _ (half_pos hε)])
    have h0 : dist (Y T p ω) (Yinf p ω) ≤ c T := not_not.1 (hω 0)
    have h1 : dist (Y T' p ω) (Yinf p ω) ≤ c T' := not_not.1 (hω 1)
    have h2 : dist (Y T p ω) (L T) ≤ ε / 2 := not_lt.1 (hω 2)
    have h3 : dist (Y T' p ω) (L T') ≤ ε / 2 := not_lt.1 (hω 3)
    have t1 := dist_triangle4 (L T) (Y T p ω) (Yinf p ω) (L T')
    have t2 := dist_triangle (Yinf p ω) (Y T' p ω) (L T')
    rw [dist_comm (L T) (Y T p ω)] at t1
    rw [dist_comm (Yinf p ω) (Y T' p ω)] at t2
    linarith
  -- Step 2: Cauchy, limit.
  have hcs : CauchySeq L := cauchySeq_of_le_tendsto_0 (fun N => 2 * c N)
    (fun n m N hn hm => (hLL n m).trans (by linarith [hc hn, hc hm]))
    (by simpa using hc0.const_mul 2)
  obtain ⟨Linf, hLim⟩ := cauchySeq_tendsto_of_complete hcs
  have hdist : ∀ T, dist (L T) Linf ≤ c T := fun T => by
    have h1 : Tendsto (fun T' => dist (L T) (L T')) atTop (𝓝 (dist (L T) Linf)) :=
      tendsto_const_nhds.dist hLim
    have h2 : Tendsto (fun T' => c T + c T') atTop (𝓝 (c T + 0)) := tendsto_const_nhds.add hc0
    simpa using le_of_tendsto_of_tendsto' h1 h2 (fun T' => hLL T T')
  refine ⟨Linf, hLim, hdist, fun ε hε => ?_⟩
  -- Step 3: pick `T` with `2 c_T < ε/2`.
  obtain ⟨T, hT⟩ := (hc0.eventually (gt_mem_nhds (show (0:ℝ) < ε / 4 by positivity))).exists
  have hsum := (hE T).add (hY T (ε / 2) (half_pos hε))
  rw [add_zero] at hsum
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun p => ?_) hsum
  refine (measureReal_mono (show {ω | ε < dist (Yinf p ω) Linf} ⊆
      {ω | ¬ dist (Y T p ω) (Yinf p ω) ≤ c T} ∪ {ω | ε / 2 < dist (Y T p ω) (L T)} from fun ω hω => ?_)).trans
    (measureReal_union_le _ _)
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hn hω
  have := dist_triangle4 (Yinf p ω) (Y T p ω) (L T) Linf
  rw [dist_comm (Yinf p ω) (Y T p ω)] at this
  linarith [hdist T]

/-- **`thm:ben-ct`, the Moore–Osgood step**: with `Ŷ_K = C_{n,K}` (Galerkin correlations), `Ŷ_∞ = C_{n,∞}`,
`L_K = Q_K` (the Galerkin fixed points), if `dist(C_{n,K}, C_{n,∞}) ≤ C/(K+1)` with probability → 1 (`lem:galerkin`)
and `C_{n,K} → Q_K` in probability for each `K` (`thm:ben-K`), then `Q_K → Q_∞` with `dist(Q_K, Q_∞) ≤ C/(K+1)` and
`C_{n,∞} → Q_∞` in probability. (`A` is e.g. `L²((0,T)²)`; the two inputs are not formalised.) -/
theorem moore_osgood (Y : ℕ → ∀ p, Ω p → A) (Yinf : ∀ p, Ω p → A) (L : ℕ → A) {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ K, Tendsto (fun p => (P p).real {ω | ¬ dist (Y K p ω) (Yinf p ω) ≤ C / (K + 1)}) atTop (𝓝 0))
    (hY : ∀ K, ∀ ε > 0, Tendsto (fun p => (P p).real {ω | ε < dist (Y K p ω) (L K)}) atTop (𝓝 0)) :
    ∃ Linf : A, Tendsto L atTop (𝓝 Linf) ∧ (∀ K, dist (L K) Linf ≤ C / (K + 1)) ∧
      ∀ ε > 0, Tendsto (fun p => (P p).real {ω | ε < dist (Yinf p ω) Linf}) atTop (𝓝 0) :=
  longtime_limit P Y Yinf L (fun K => C / ((K : ℝ) + 1))
    (fun a b hab => by
      have : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
      exact div_le_div_of_nonneg_left hC (by positivity) this)
    (by
      have h := (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun K => ?_
      simp [Function.comp])
    hE hY

/-- **Moore–Osgood along any filter** (the "three-index" argument of `thm:convex`, with `I = (ε, δ, K)` and the filter
`(ε, δ) → 0`, `K → ∞`; `thm:ben-ct` and `thm:longtime`(ii)–(iii) are the case `I = ℕ`): if
`dist(Ŷ_i, Ŷ_∞) ≤ c_i` w.p. → 1 for each `i`, `dist(Ŷ_i, L_i) → 0` in probability for each `i`, and `c_i → 0` along the
filter, then `L_i → L_∞` along the filter, `dist(L_i, L_∞) ≤ c_i`, and `dist(Ŷ_∞, L_∞) → 0` in probability. -/
theorem moore_osgood_filter {I : Type*} (Fi : Filter I) [Fi.NeBot] (Y : I → ∀ p, Ω p → A) (Yinf : ∀ p, Ω p → A)
    (L : I → A) (c : I → ℝ) (hc0 : Tendsto c Fi (𝓝 0))
    (hE : ∀ i, Tendsto (fun p => (P p).real {ω | ¬ dist (Y i p ω) (Yinf p ω) ≤ c i}) atTop (𝓝 0))
    (hY : ∀ i, ∀ ε > 0, Tendsto (fun p => (P p).real {ω | ε < dist (Y i p ω) (L i)}) atTop (𝓝 0)) :
    ∃ Linf : A, Tendsto L Fi (𝓝 Linf) ∧ (∀ i, dist (L i) Linf ≤ c i) ∧
      ∀ ε > 0, Tendsto (fun p => (P p).real {ω | ε < dist (Yinf p ω) Linf}) atTop (𝓝 0) := by
  have hLL : ∀ i j, dist (L i) (L j) ≤ c i + c j := by
    intro i j
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨p, ω, hω⟩ := exists_good P (s := ![
      fun p => {ω | ¬ dist (Y i p ω) (Yinf p ω) ≤ c i},
      fun p => {ω | ¬ dist (Y j p ω) (Yinf p ω) ≤ c j},
      fun p => {ω | ε / 2 < dist (Y i p ω) (L i)},
      fun p => {ω | ε / 2 < dist (Y j p ω) (L j)}])
      (fun k => by fin_cases k; exacts [hE i, hE j, hY i _ (half_pos hε), hY j _ (half_pos hε)])
    have h0 : dist (Y i p ω) (Yinf p ω) ≤ c i := not_not.1 (hω 0)
    have h1 : dist (Y j p ω) (Yinf p ω) ≤ c j := not_not.1 (hω 1)
    have h2 : dist (Y i p ω) (L i) ≤ ε / 2 := not_lt.1 (hω 2)
    have h3 : dist (Y j p ω) (L j) ≤ ε / 2 := not_lt.1 (hω 3)
    have t1 := dist_triangle4 (L i) (Y i p ω) (Yinf p ω) (L j)
    have t2 := dist_triangle (Yinf p ω) (Y j p ω) (L j)
    rw [dist_comm (L i) (Y i p ω)] at t1
    rw [dist_comm (Yinf p ω) (Y j p ω)] at t2
    linarith
  have hcau : Cauchy (Fi.map L) := by
    refine Metric.cauchy_iff.2 ⟨Filter.map_neBot, fun ε hε => ?_⟩
    refine ⟨L '' {i | c i < ε / 2}, Filter.image_mem_map (hc0.eventually (gt_mem_nhds (half_pos hε))), ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    have := hLL i j
    simp only [Set.mem_ofPred_eq] at hi hj
    linarith
  obtain ⟨Linf, hLim⟩ := CompleteSpace.complete hcau
  have hLim' : Tendsto L Fi (𝓝 Linf) := hLim
  have hdist : ∀ i, dist (L i) Linf ≤ c i := fun i => by
    have h1 : Tendsto (fun j => dist (L i) (L j)) Fi (𝓝 (dist (L i) Linf)) := tendsto_const_nhds.dist hLim'
    have h2 : Tendsto (fun j => c i + c j) Fi (𝓝 (c i + 0)) := tendsto_const_nhds.add hc0
    simpa using le_of_tendsto_of_tendsto' h1 h2 (fun j => hLL i j)
  refine ⟨Linf, hLim', hdist, fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := (hc0.eventually (gt_mem_nhds (show (0:ℝ) < ε / 4 by positivity))).exists
  have hsum := (hE i).add (hY i (ε / 2) (half_pos hε))
  rw [add_zero] at hsum
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun p => ?_) hsum
  refine (measureReal_mono (show {ω | ε < dist (Yinf p ω) Linf} ⊆
      {ω | ¬ dist (Y i p ω) (Yinf p ω) ≤ c i} ∪ {ω | ε / 2 < dist (Y i p ω) (L i)} from fun ω hω => ?_)).trans
    (measureReal_union_le _ _)
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hn hω
  have := dist_triangle4 (Yinf p ω) (Y i p ω) (L i) Linf
  rw [dist_comm (Yinf p ω) (Y i p ω)] at this
  linarith [hdist i]

end FrozenCGMT.LongTime
