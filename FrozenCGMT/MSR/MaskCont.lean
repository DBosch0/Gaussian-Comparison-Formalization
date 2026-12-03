/-
**The DMFT law depends continuously on the patterns, and arbitrary masks** (`thm:sgd`(ii)–(iii)).

* **`MaskPop.dmft_cont`**: if `πL_k → πL` and `πR_k → πR`, then `W₂(dmft(πL_k, πR_k), dmft(πL, πR)) → 0`. This follows from
  `masks_w2` by a diagonal argument: for i.i.d. patterns from `π_k` and a size `n_k` that is large enough, the empirical law
  of the SGD trajectories is close to both DMFT laws.
* **`MaskPop.any_masks_w2`**: for **any** deterministic masks, whose empirical laws need not converge, the `W₂` distance
  between the empirical law of `(c_j, w_{0,j}, …, w_{M,j})` and the DMFT law with the empirical patterns converges to `0` in
  probability. The sequence of masks is arbitrary, so this is uniform in the masks.
-/
import FrozenCGMT.MSR.Masks
import FrozenCGMT.W2.Triangle

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge

variable {M : ℕ}

/-! ### Laws on the patterns -/

/-- `Σ_q |π(q) - π'(q)|`. -/
noncomputable def l1 (π π' : Measure (Pat M)) : ℝ := ∑ q, |π.real {q} - π'.real {q}|

lemma tvd_le {σ : Type*} [Fintype σ] (s : σ → Pat M) (π π' : Measure (Pat M)) : tvd s π' ≤ tvd s π + l1 π π' := by
  unfold tvd l1
  rw [← sum_add_distrib]
  exact sum_le_sum fun q _ => abs_sub_le _ _ _

/-- The law with given weights. -/
noncomputable def mkπ (v : Pat M → ℝ) : Measure (Pat M) := ∑ q, ENNReal.ofReal (v q) • Measure.dirac q

lemma mkπ_apply (v : Pat M → ℝ) (q : Pat M) : mkπ v {q} = ENNReal.ofReal (v q) := by
  unfold mkπ
  rw [Measure.finsetSum_apply]
  rw [sum_eq_single q (fun q' _ hne => by simp [hne]) (by simp)]
  simp

lemma mkπ_prob {v : Pat M → ℝ} (hv : v ∈ stdSimplex ℝ (Pat M)) : IsProbabilityMeasure (mkπ v) := ⟨by
  unfold mkπ
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => hv.1 q, hv.2, ENNReal.ofReal_one]⟩

lemma mkπ_real {v : Pat M → ℝ} (hv : v ∈ stdSimplex ℝ (Pat M)) (q : Pat M) : (mkπ v).real {q} = v q := by
  rw [measureReal_def, mkπ_apply, ENNReal.toReal_ofReal (hv.1 q)]

lemma freq_mem {σ : Type*} [Fintype σ] [Nonempty σ] (s : σ → Pat M) : freq s ∈ stdSimplex ℝ (Pat M) := by
  refine ⟨fun q => ?_, ?_⟩
  · unfold freq
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => by split_ifs <;> norm_num)
  · have h := avg_freq s fun _ => (1:ℝ)
    simp only [mul_one] at h
    rw [← h]
    have : (0:ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
    simp

/-- **The empirical law of the patterns.** -/
noncomputable def emp {σ : Type*} [Fintype σ] (s : σ → Pat M) : Measure (Pat M) := mkπ (freq s)

instance emp_prob {σ : Type*} [Fintype σ] [Nonempty σ] (s : σ → Pat M) : IsProbabilityMeasure (emp s) :=
  mkπ_prob (freq_mem s)

lemma tvd_emp {σ : Type*} [Fintype σ] [Nonempty σ] (s : σ → Pat M) : tvd s (emp s) = 0 := by
  unfold tvd emp
  exact sum_eq_zero fun q _ => by rw [mkπ_real (freq_mem s), sub_self, abs_zero]

/-- I.i.d. patterns whose law changes with the size. -/
theorem tvd_iid_seq {π : Measure (Pat M)} {π' : ℕ → Measure (Pat M)} [∀ n, IsProbabilityMeasure (π' n)]
    (hπ : Tendsto (fun n => l1 (π' n) π) atTop (𝓝 0))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {R : ∀ n, Measure (Ω n)}
    {σ : ℕ → Type*} [∀ n, Fintype (σ n)] [∀ n, Nonempty (σ n)]
    (hn : Tendsto (fun n => (Fintype.card (σ n) : ℝ)) atTop atTop) {s : ∀ n, Ω n → σ n → Pat M}
    (hs : ∀ n, MeasurePreserving (s n) (R n) (Measure.pi fun _ : σ n => π' n)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => R n {w | t ≤ tvd (s n w) π}) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => ENNReal.ofReal (Real.sqrt (2 ^ M / Fintype.card (σ n)) / (t / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.sqrt (2 ^ M / Fintype.card (σ n)) / (t / 2)) atTop (𝓝 (Real.sqrt 0 / (t / 2))) :=
      ((Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop hn)).div_const _
    rw [Real.sqrt_zero, zero_div] at h1
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hπ.eventually (gt_mem_nhds (half_pos ht))] with n hl
  have h1 := Measure.le_map_apply (μ := R n) (hs n).measurable.aemeasurable
    {s' : σ n → Pat M | t / 2 ≤ tvd s' (π' n)}
  rw [(hs n).map_eq] at h1
  have hsub : {w | t ≤ tvd (s n w) π} ⊆ s n ⁻¹' {s' : σ n → Pat M | t / 2 ≤ tvd s' (π' n)} := fun w hw => by
    have hw' : t ≤ tvd (s n w) π := hw
    have := tvd_le (s n w) (π' n) π
    show t / 2 ≤ tvd (s n w) (π' n)
    linarith
  refine (measure_mono hsub).trans (h1.trans ?_)
  have h2 := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi fun _ : σ n => π' n)
    (f := fun s' : σ n → Pat M => tvd s' (π' n)) (ae_of_all _ fun s' => tvd_nonneg s' (π' n)) Integrable.of_finite (t / 2)
  have h3 := h2.trans (tvd_iid (π' n) (σ := σ n))
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (half_pos ht), mul_comm]
  exact h3

namespace MaskPop

variable (D : MaskPop)

lemma trv_congr' {D D' : SGDPop M} (hG : D.G = D'.G) (hb : D.b = D'.b) {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (ω : SGDPop.Ωs ι κ M) (j : κ) : D.trv ω j = D'.trv ω j := by
  have hs : ∀ (y : ι → ℝ) (B X : ι → κ → ℝ) (w : κ → ℝ), D.sgdStep y B X w = D'.sgdStep y B X w :=
    fun y B X w => funext fun j => by unfold SGDPop.sgdStep; rw [hG, hb]
  have h : ∀ t : ℕ, D.traj ω.1.1 ω.1.2 (SGDPop.Xs ω) t = D'.traj ω.1.1 ω.1.2 (SGDPop.Xs ω) t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [SGDPop.traj, SGDPop.traj, ih]
      simp only [hs]
  unfold SGDPop.trv SGDPop.wt
  simp_rw [h]

/-- The trajectory does not depend on the laws of the patterns. -/
lemma trv_congr {πL πR πL' πR' : Measure (Pat M)} [IsProbabilityMeasure πL] [IsProbabilityMeasure πR]
    [IsProbabilityMeasure πL'] [IsProbabilityMeasure πR'] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (ω : SGDPop.Ωs ι κ M) (j : κ) :
    (D.sgd πL πR).trv ω j = (D.sgd πL' πR').trv ω j := by
  exact trv_congr' (D := D.sgd πL πR) (D' := D.sgd πL' πR') rfl rfl ω j

variable {D}

section Seq

variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

lemma grow_p (Z : SGDPop.Grow D.α ι κ) : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) atTop atTop := by
  refine (Z.hn.const_mul_atTop (inv_pos.2 Z.hα)).congr fun n => ?_
  rw [Z.hnp n]
  have := Z.hα
  field_simp

lemma grow_sub (Z : SGDPop.Grow D.α ι κ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    SGDPop.Grow D.α (fun k => ι (m k)) (fun k => κ (m k)) :=
  ⟨Z.hα, fun n => Z.hnp _, Z.hn.comp hm⟩

/-- I.i.d. masks whose laws converge. -/
lemma freqs_iid (hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop)
    (hp : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) atTop atTop) {πL πR : Measure (Pat M)}
    {πL' πR' : ℕ → Measure (Pat M)} [∀ k, IsProbabilityMeasure (πL' k)] [∀ k, IsProbabilityMeasure (πR' k)]
    (hL : Tendsto (fun k => l1 (πL' k) πL) atTop (𝓝 0)) (hR : Tendsto (fun k => l1 (πR' k) πR) atTop (𝓝 0)) :
    Freqs (ι := ι) (κ := κ) πL πR fun n =>
      (Measure.pi fun _ : ι n => πL' n).prod (Measure.pi fun _ : κ n => πR' n) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have hs : ∀ n, MeasurePreserving (fun m : (ι n → Pat M) × (κ n → Pat M) => m.1)
        ((Measure.pi fun _ : ι n => πL' n).prod (Measure.pi fun _ : κ n => πR' n))
        (Measure.pi fun _ : ι n => πL' n) := fun n => measurePreserving_fst
    exact tvd_iid_seq hL hn hs ht
  · have hs : ∀ n, MeasurePreserving (fun m : (ι n → Pat M) × (κ n → Pat M) => m.2)
        ((Measure.pi fun _ : ι n => πL' n).prod (Measure.pi fun _ : κ n => πR' n))
        (Measure.pi fun _ : κ n => πR' n) := fun n => measurePreserving_snd
    exact tvd_iid_seq hR hp hs ht

/-- Deterministic masks whose empirical laws converge. -/
lemma freqs_det {πL πR : Measure (Pat M)} (s : ∀ n, ι n → Pat M) (c : ∀ n, κ n → Pat M)
    (hL : Tendsto (fun k => l1 (emp (s k)) πL) atTop (𝓝 0)) (hR : Tendsto (fun k => l1 (emp (c k)) πR) atTop (𝓝 0)) :
    Freqs (ι := ι) (κ := κ) πL πR fun n => Measure.dirac (s n, c n) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hL.eventually (gt_mem_nhds ht)] with k hk
    have h1 := tvd_le (s k) (emp (s k)) πL
    rw [tvd_emp, zero_add] at h1
    rw [Measure.dirac_apply, Set.indicator_of_notMem]
    exact not_le.2 (h1.trans_lt hk)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hR.eventually (gt_mem_nhds ht)] with k hk
    have h1 := tvd_le (c k) (emp (c k)) πR
    rw [tvd_emp, zero_add] at h1
    rw [Measure.dirac_apply, Set.indicator_of_notMem]
    exact not_le.2 (h1.trans_lt hk)

lemma l1_self (π : Measure (Pat M)) : l1 π π = 0 := by simp [l1]

/-- Two small events do not cover the space. -/
lemma exists_not_not {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω}
    (hA : P A ≤ 1 / 4) (hB : P B ≤ 1 / 4) : ∃ ω, ω ∉ A ∧ ω ∉ B := by
  by_contra hno
  have hU : A ∪ B = Set.univ := Set.eq_univ_of_forall fun ω => by
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hno ⟨ω, h⟩
  have h1 : (1 : ENNReal) ≤ 1 / 4 + 1 / 4 := by
    calc (1 : ENNReal) = P (A ∪ B) := by rw [hU, measure_univ]
      _ ≤ P A + P B := measure_union_le _ _
      _ ≤ _ := add_le_add hA hB
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h2
  norm_num at h2

lemma w2_lt {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {μ ν : Measure E} {ε : ℝ} (hε : 0 < ε)
    (h : ¬ ENNReal.ofReal (ε ^ 2) ≤ W2.W2sq μ ν) : W2.W2 μ ν ≤ ENNReal.ofReal ε := by
  rw [not_le] at h
  unfold W2.W2
  calc W2.W2sq μ ν ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (ε ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h.le (by norm_num)
    _ = ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hε.le]

/-- **The DMFT law is continuous in the laws of the patterns, in `W₂`.** -/
theorem dmft_cont (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) {πL πR : Measure (Pat M)} [IsProbabilityMeasure πL]
    [IsProbabilityMeasure πR] {πL' πR' : ℕ → Measure (Pat M)} [∀ k, IsProbabilityMeasure (πL' k)]
    [∀ k, IsProbabilityMeasure (πR' k)] (hL : Tendsto (fun k => l1 (πL' k) πL) atTop (𝓝 0))
    (hR : Tendsto (fun k => l1 (πR' k) πR) atTop (𝓝 0)) :
    Tendsto (fun k => W2.W2 (D.sgd (πL' k) (πR' k)).dmft (D.sgd πL πR).dmft) atTop (𝓝 0) := by
  -- i.i.d. patterns from the `k`-th law, at size `n`
  set N : ∀ k n, Measure ((ι n → Pat M) × (κ n → Pat M)) := fun k n =>
    (Measure.pi fun _ : ι n => πL' k).prod (Measure.pi fun _ : κ n => πR' k) with hNdef
  have hq : (0 : ENNReal) < 1 / 4 := by simp
  have hε : ∀ k : ℕ, (0:ℝ) < 1 / ((k:ℝ) + 1) := fun k => by positivity
  -- a size at which the empirical law is close to the `k`-th DMFT law
  have hex : ∀ k : ℕ, ∃ n, k ≤ n ∧ SGDPop.Ps (ι n) (κ n) (D.law (N k n))
      {ω | ENNReal.ofReal ((1 / ((k:ℝ) + 1)) ^ 2) ≤ W2.W2sq
        (empM fun j : κ n => (D.sgd (πL' k) (πR' k)).trv ω j) (D.sgd (πL' k) (πR' k)).dmft} ≤ 1 / 4 := fun k => by
    have hl : ∀ π : Measure (Pat M), Tendsto (fun _ : ℕ => l1 π π) atTop (𝓝 0) := fun π => by
      simp_rw [l1_self]; exact tendsto_const_nhds
    have hF : Freqs (ι := ι) (κ := κ) (πL' k) (πR' k) (N k) :=
      freqs_iid Z.hn (grow_p Z) (πL' := fun _ => πL' k) (πR' := fun _ => πR' k) (hl _) (hl _)
    have h := masks_w2 Z hM hF _ (pow_pos (hε k) 2)
    obtain ⟨n, h1, h2⟩ := ((h.eventually (ge_mem_nhds hq)).and (eventually_ge_atTop k)).exists
    exact ⟨n, h2, h1⟩
  choose m hmk hm using hex
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono hmk tendsto_id
  have Z' := grow_sub Z hmt
  have hF' : Freqs (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) πL πR fun k => N k (m k) :=
    freqs_iid (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) Z'.hn (grow_p Z') hL hR
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε0
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal (e + e) ≤ ε := by
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε0
    refine ⟨r / 2, by have : (0:ℝ) < r := by exact_mod_cast hr0
                      positivity, ?_⟩
    rw [add_halves, ENNReal.ofReal_coe_nnreal]
    exact hr.le
  have h2 := masks_w2 (N := fun k => N k (m k)) Z' hM hF' (e ^ 2) (pow_pos he0 2)
  have h3 : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [h2.eventually (ge_mem_nhds hq), h3.eventually (gt_mem_nhds he0)] with k hk1 hk2
  obtain ⟨ω, hA, hB⟩ := exists_not_not (hm k) hk1
  have hA' := w2_lt (hε k) hA
  have hB' := w2_lt he0 hB
  have ht : (fun j : κ (m k) => (D.sgd (πL' k) (πR' k)).trv ω j) = fun j => (D.sgd πL πR).trv ω j :=
    funext fun j => D.trv_congr ω j
  rw [ht, W2.W2_comm] at hA'
  have hp := empM_prob (α := κ (m k)) fun j => (D.sgd πL πR).trv ω j
  refine (W2.W2_triangle _ (empM fun j : κ (m k) => (D.sgd πL πR).trv ω j) _).trans
    ((add_le_add hA' hB').trans ?_)
  rw [← ENNReal.ofReal_add (hε k).le he0.le]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans he

/-- A subsequence along which the empirical laws converge. -/
lemma exists_subseq {σ : ℕ → Type*} [∀ n, Fintype (σ n)] [∀ n, Nonempty (σ n)] (s : ∀ n, σ n → Pat M) :
    ∃ (v : Pat M → ℝ) (φ : ℕ → ℕ), v ∈ stdSimplex ℝ (Pat M) ∧ StrictMono φ ∧
      Tendsto (fun k => l1 (emp (s (φ k))) (mkπ v)) atTop (𝓝 0) := by
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_stdSimplex ℝ (Pat M)).tendsto_subseq fun n => freq_mem (s n)
  refine ⟨v, φ, hv, hφ, ?_⟩
  have h : Tendsto (fun k => ∑ q, |freq (s (φ k)) q - v q|) atTop (𝓝 (∑ q : Pat M, |v q - v q|)) :=
    tendsto_finsetSum _ fun q _ => (((tendsto_pi_nhds.1 hlim q)).sub_const (v q)).abs
  simp only [sub_self, abs_zero, sum_const_zero] at h
  refine h.congr fun k => ?_
  unfold l1 emp
  exact sum_congr rfl fun q _ => by rw [mkπ_real (freq_mem _), mkπ_real hv]

/-- **`thm:sgd`(ii): for any masks, the empirical law of `(c_j, w_{0,j}, …, w_{M,j})` is `W₂`-close to the DMFT law with
the empirical patterns.** The masks `s n`, `c n` are arbitrary, and their empirical laws need not converge. -/
theorem any_masks_w2 (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) (s : ∀ n, ι n → Pat M) (c : ∀ n, κ n → Pat M)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => SGDPop.Ps (ι n) (κ n) (D.law (Measure.dirac (s n, c n)))
      {ω | ENNReal.ofReal ε < W2.W2 (empM fun j : κ n => (D.sgd (emp (s n)) (emp (c n))).trv ω j)
        (D.sgd (emp (s n)) (emp (c n))).dmft}) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨v, φ, hv, hφ, hvl⟩ := exists_subseq fun k => s (ns k)
  obtain ⟨v', φ', hv', hφ', hvl'⟩ := exists_subseq fun k => c (ns (φ k))
  have := mkπ_prob hv
  have := mkπ_prob hv'
  set m : ℕ → ℕ := fun k => ns (φ (φ' k)) with hm
  have hmt : Tendsto m atTop atTop := hns.comp (hφ.tendsto_atTop.comp hφ'.tendsto_atTop)
  have hvl2 : Tendsto (fun k => l1 (emp (s (m k))) (mkπ v)) atTop (𝓝 0) := hvl.comp hφ'.tendsto_atTop
  have hvl2' : Tendsto (fun k => l1 (emp (c (m k))) (mkπ v')) atTop (𝓝 0) := hvl'
  refine ⟨fun k => φ (φ' k), ?_⟩
  have Z' := grow_sub Z hmt
  have hF : Freqs (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) (mkπ v) (mkπ v')
      fun k => Measure.dirac (s (m k), c (m k)) :=
    freqs_det (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) (fun k => s (m k)) (fun k => c (m k)) hvl2 hvl2'
  have h1 := masks_w2 (N := fun k => Measure.dirac (s (m k), c (m k))) Z' hM hF ((ε / 2) ^ 2) (by positivity)
  have h2 := dmft_cont Z hM hvl2 hvl2'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => bot_le) ?_
  have hε2 : (0 : ENNReal) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (by positivity)
  filter_upwards [h2.eventually (ge_mem_nhds hε2)] with k hk
  refine measure_mono fun ω hω => ?_
  by_contra hno
  have hB := w2_lt (half_pos hε) hno
  have ht : (fun j : κ (m k) => (D.sgd (emp (s (m k))) (emp (c (m k)))).trv ω j) =
      fun j => (D.sgd (mkπ v) (mkπ v')).trv ω j := funext fun j => D.trv_congr ω j
  have hp := empM_prob (α := κ (m k)) fun j => (D.sgd (mkπ v) (mkπ v')).trv ω j
  have hω' : ENNReal.ofReal ε < W2.W2 (empM fun j : κ (m k) => (D.sgd (emp (s (m k))) (emp (c (m k)))).trv ω j)
        (D.sgd (emp (s (m k))) (emp (c (m k)))).dmft := hω
  rw [ht] at hω'
  refine absurd hω' (not_lt.2 ?_)
  rw [W2.W2_comm] at hk
  refine (W2.W2_triangle _ (D.sgd (mkπ v) (mkπ v')).dmft _).trans ((add_le_add hB hk).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end Seq

end MaskPop

end FrozenCGMT.MSR
