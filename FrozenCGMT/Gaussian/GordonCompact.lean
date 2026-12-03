/-
**Gordon's min–max theorem on compact index sets** (the form used in the proof of `lem:gedge`).

For compact non-empty `S_u ⊂ ℝ^n` (max) and `S_v ⊂ ℝ^p` (min) and continuous `ψ`,
  `P(min_{v ∈ S_v} max_{u ∈ S_u} [uᵀGv + ψ(u,v)] < c) ≤ 2 P(min_v max_u [‖u‖gᵀv + ‖v‖hᵀu + ψ(u,v)] ≤ c)`
(`gordon_cgmt_compact`).

Proof: for fixed Gaussian data the objective is uniformly continuous on `S_u × S_v`, so the min–max over finite
`δ`-nets is within `ε` of the compact min–max (`abs_mm2_sub_mmS`). Along nets of mesh `1/(k+1)` the finite
min–maxes converge pointwise (`tendsto_mm2_nets`). The finite theorem `gordon_cgmt` holds for each `k`, and
continuity of measure along `⋂_{k ≥ N}` and `⋃_{k ≥ N}` passes it to the limit.
-/
import FrozenCGMT.Gaussian.GordonCGMT

open MeasureTheory ProbabilityTheory Real Finset Matrix Filter Topology Metric

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

section MM

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- `max_{u ∈ S_u} f(u, v)`. -/
noncomputable def supU (Su : Set E) (f : E → F → ℝ) (v : F) : ℝ := sSup ((fun u => f u v) '' Su)

/-- `min_{v ∈ S_v} max_{u ∈ S_u} f(u, v)`. -/
noncomputable def mmS (Su : Set E) (Sv : Set F) (f : E → F → ℝ) : ℝ := sInf (supU Su f '' Sv)

variable {Su : Set E} {Sv : Set F} (hSu : IsCompact Su) (hSv : IsCompact Sv) (hu0 : Su.Nonempty)
  (hv0 : Sv.Nonempty) {f : E → F → ℝ} (hf : Continuous fun q : E × F => f q.1 q.2)
include hSu hSv hu0 hv0 hf

lemma bddAbove_U (v : F) : BddAbove ((fun u => f u v) '' Su) :=
  (hSu.image (hf.comp (continuous_id.prodMk continuous_const))).bddAbove

lemma le_supU {u : E} (hu : u ∈ Su) (v : F) : f u v ≤ supU Su f v :=
  le_csSup (bddAbove_U hSu hSv hu0 hv0 hf v) ⟨u, hu, rfl⟩

lemma supU_le {v : F} {a : ℝ} (h : ∀ u ∈ Su, f u v ≤ a) : supU Su f v ≤ a :=
  csSup_le (hu0.image _) (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)

lemma bddBelow_supU : BddBelow (supU Su f '' Sv) := by
  obtain ⟨C, hC⟩ := (hSu.prod hSv).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨u0, hu0'⟩ := hu0
  refine ⟨-C, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have := hC (u0, v) ⟨hu0', hv⟩
  rw [Real.norm_eq_abs] at this
  exact (by linarith [neg_abs_le (f u0 v)] : -C ≤ f u0 v).trans (le_supU hSu hSv ⟨u0, hu0'⟩ hv0 hf hu0' v)

lemma mmS_le {v : F} (hv : v ∈ Sv) : mmS Su Sv f ≤ supU Su f v :=
  csInf_le (bddBelow_supU hSu hSv hu0 hv0 hf) ⟨v, hv, rfl⟩

lemma le_mmS {a : ℝ} (h : ∀ v ∈ Sv, a ≤ supU Su f v) : a ≤ mmS Su Sv f :=
  le_csInf (hv0.image _) (by rintro _ ⟨v, hv, rfl⟩; exact h v hv)

/-- Uniform continuity of the objective on `S_u × S_v`. -/
lemma unif_mm {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ u ∈ Su, ∀ u' ∈ Su, ∀ v ∈ Sv, ∀ v' ∈ Sv,
    dist u u' < δ → dist v v' < δ → |f u v - f u' v'| ≤ ε := by
  have huc := (hSu.prod hSv).uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨δ, hδ, fun u hu u' hu' v hv v' hv' h1 h2 => ?_⟩
  have := h (u, v) ⟨hu, hv⟩ (u', v') ⟨hu', hv'⟩ (by rw [Prod.dist_eq]; exact max_lt h1 h2)
  rw [Real.dist_eq] at this
  exact this.le

/-- **Net approximation**: the min–max over `δ`-nets is within `ε` of the compact min–max. -/
lemma abs_mm2_sub_mmS {K L : ℕ} [NeZero K] [NeZero L] (U : Fin L → E) (V : Fin K → F)
    (hU : ∀ l, U l ∈ Su) (hV : ∀ k, V k ∈ Sv) {δ ε : ℝ} (hδ0 : 0 < δ)
    (hUn : ∀ u ∈ Su, ∃ l, dist u (U l) < δ) (hVn : ∀ v ∈ Sv, ∃ k, dist v (V k) < δ)
    (hδ : ∀ u ∈ Su, ∀ u' ∈ Su, ∀ v ∈ Sv, ∀ v' ∈ Sv, dist u u' < δ → dist v v' < δ → |f u v - f u' v'| ≤ ε) :
    |mm2 (fun k l => f (U l) (V k)) - mmS Su Sv f| ≤ ε := by
  set Mx : F → ℝ := fun v => univ.sup' univ_nonempty fun l => f (U l) v
  have ha : ∀ v ∈ Sv, supU Su f v ≤ Mx v + ε := fun v hv => supU_le hSu hSv hu0 hv0 hf fun u hu => by
    obtain ⟨l, hl⟩ := hUn u hu
    have := (abs_le.1 (hδ u hu (U l) (hU l) v hv v hv hl (by simpa using hδ0))).2
    have h2 : f (U l) v ≤ Mx v := Finset.le_sup' (fun l => f (U l) v) (mem_univ l)
    linarith
  have hb : ∀ v ∈ Sv, ∀ k, dist v (V k) < δ → Mx (V k) ≤ supU Su f v + ε := fun v hv k hk =>
    Finset.sup'_le _ _ fun l _ => by
      have := (abs_le.1 (hδ (U l) (hU l) (U l) (hU l) v hv (V k) (hV k) (by simpa using hδ0) hk)).1
      have h2 := le_supU hSu hSv hu0 hv0 hf (hU l) v
      linarith
  have hmm : mm2 (fun k l => f (U l) (V k)) = univ.inf' univ_nonempty fun k => Mx (V k) := rfl
  rw [hmm, abs_le]
  constructor
  · have : mmS Su Sv f - ε ≤ univ.inf' univ_nonempty fun k => Mx (V k) :=
      Finset.le_inf' _ _ fun k _ => by
        have h1 := mmS_le hSu hSv hu0 hv0 hf (hV k)
        have h2 := ha (V k) (hV k)
        linarith
    linarith
  · have : (univ.inf' univ_nonempty fun k => Mx (V k)) - ε ≤ mmS Su Sv f :=
      le_mmS hSu hSv hu0 hv0 hf fun v hv => by
        obtain ⟨k, hk⟩ := hVn v hv
        have h1 : (univ.inf' univ_nonempty fun k => Mx (V k)) ≤ Mx (V k) := Finset.inf'_le _ (mem_univ k)
        have h2 := hb v hv k hk
        linarith
    linarith

/-- **Convergence along nets** of mesh `1/(k+1)`. -/
lemma tendsto_mm2_nets {K L : ℕ → ℕ} [∀ k, NeZero (K k)] [∀ k, NeZero (L k)]
    (U : ∀ k, Fin (L k) → E) (V : ∀ k, Fin (K k) → F) (hU : ∀ k l, U k l ∈ Su) (hV : ∀ k a, V k a ∈ Sv)
    (hUn : ∀ k, ∀ u ∈ Su, ∃ l, dist u (U k l) < 1 / ((k:ℝ) + 1))
    (hVn : ∀ k, ∀ v ∈ Sv, ∃ a, dist v (V k a) < 1 / ((k:ℝ) + 1)) :
    Tendsto (fun k => mm2 (fun a l => f (U k l) (V k a))) atTop (𝓝 (mmS Su Sv f)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδu⟩ := unif_mm hSu hSv hu0 hv0 hf (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun k hk => ?_⟩
  have hk' : 1 / ((k:ℝ) + 1) ≤ 1 / ((N:ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have := abs_mm2_sub_mmS hSu hSv hu0 hv0 hf (U k) (V k) (hU k) (hV k) hδ
    (fun u hu => let ⟨l, hl⟩ := hUn k u hu; ⟨l, by linarith⟩)
    (fun v hv => let ⟨a, ha⟩ := hVn k v hv; ⟨a, by linarith⟩) hδu
  rw [Real.dist_eq]
  linarith

end MM

/-- **Finite nets** of a compact non-empty set. -/
lemma exists_net {E : Type*} [PseudoMetricSpace E] {S : Set E} (hS : IsCompact S) (h0 : S.Nonempty) {δ : ℝ}
    (hδ : 0 < δ) : ∃ L : ℕ, 0 < L ∧ ∃ U : Fin L → E, (∀ l, U l ∈ S) ∧ ∀ u ∈ S, ∃ l, dist u (U l) < δ := by
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact hS hδ
  set T := htf.toFinset
  have hT : T.Nonempty := by
    obtain ⟨u, hu⟩ := h0
    obtain ⟨x, hx, -⟩ := Set.mem_iUnion₂.1 (hcov hu)
    exact ⟨x, htf.mem_toFinset.2 hx⟩
  refine ⟨T.card, Finset.card_pos.2 hT, fun i => (T.equivFin.symm i : E), fun l => hts ?_, fun u hu => ?_⟩
  · exact htf.mem_toFinset.1 (T.equivFin.symm l).2
  · obtain ⟨x, hx, hux⟩ := Set.mem_iUnion₂.1 (hcov hu)
    refine ⟨T.equivFin ⟨x, htf.mem_toFinset.2 hx⟩, ?_⟩
    simpa using hux

lemma continuous_enrm {d : ℕ} : Continuous (enrm (d := d)) :=
  Real.continuous_sqrt.comp (by fun_prop)

section Compact

variable {n p : ℕ} {W : Type*} [PseudoMetricSpace W]

/-- The primary objective `uᵀ G V(w) + ψ(u, w)`; the min variable `w` lives in a metric space `W` and enters
the bilinear term through `V : W → ℝ^p`. -/
noncomputable def fPO (V : W → Fin p → ℝ) (ψ : (Fin n → ℝ) → W → ℝ) (x : Fin (n * p + p + n + 1) → ℝ)
    (u : Fin n → ℝ) (w : W) : ℝ := ∑ i, ∑ j, u i * x (iG i j) * V w j + ψ u w

/-- The auxiliary objective `‖u‖ gᵀV(w) + ‖V(w)‖ hᵀu + ψ(u, w)`. -/
noncomputable def fAO (V : W → Fin p → ℝ) (ψ : (Fin n → ℝ) → W → ℝ) (x : Fin (n * p + p + n + 1) → ℝ)
    (u : Fin n → ℝ) (w : W) : ℝ :=
  enrm u * ∑ j, x (ig n j) * V w j + enrm (V w) * ∑ i, x (ih p i) * u i + ψ u w

/-- **Gordon's min–max theorem on compact sets**: for compact non-empty `S_u ⊂ ℝ^n`, `S_w ⊂ W`, continuous
`V` and `ψ`, `P(min_{w ∈ S_w} max_{u ∈ S_u} [uᵀGV(w) + ψ] < c) ≤ 2 P(min_w max_u [‖u‖gᵀV(w) + ‖V(w)‖hᵀu + ψ] ≤ c)`. -/
theorem gordon_cgmt_compact {Su : Set (Fin n → ℝ)} {Sw : Set W} (hSu : IsCompact Su)
    (hSw : IsCompact Sw) (hu0 : Su.Nonempty) (hw0 : Sw.Nonempty)
    (V : W → Fin p → ℝ) (hV : Continuous V)
    (ψ : (Fin n → ℝ) → W → ℝ) (hψ : Continuous fun q : (Fin n → ℝ) × W => ψ q.1 q.2) (c : ℝ) :
    (gaussPi (n * p + p + n + 1)).real {x | mmS Su Sw (fPO V ψ x) < c} ≤
      2 * (gaussPi (n * p + p + n + 1)).real {x | mmS Su Sw (fAO V ψ x) ≤ c} := by
  set μ := gaussPi (n * p + p + n + 1)
  choose L hL U hU hUn using fun k : ℕ => exists_net hSu hu0 (δ := 1 / ((k:ℝ) + 1)) (by positivity)
  choose K hK Wn hWn hWnn using fun k : ℕ => exists_net hSw hw0 (δ := 1 / ((k:ℝ) + 1)) (by positivity)
  have : ∀ k, NeZero (L k) := fun k => ⟨(hL k).ne'⟩
  have : ∀ k, NeZero (K k) := fun k => ⟨(hK k).ne'⟩
  have hVq : Continuous fun q : (Fin n → ℝ) × W => V q.2 := hV.comp continuous_snd
  have cP : ∀ x, Continuous fun q : (Fin n → ℝ) × W => fPO V ψ x q.1 q.2 := fun x => by
    unfold fPO
    have : ∀ j, Continuous fun q : (Fin n → ℝ) × W => V q.2 j := fun j => (continuous_apply j).comp hVq
    fun_prop
  have cA : ∀ x, Continuous fun q : (Fin n → ℝ) × W => fAO V ψ x q.1 q.2 := fun x => by
    unfold fAO
    have : ∀ j, Continuous fun q : (Fin n → ℝ) × W => V q.2 j := fun j => (continuous_apply j).comp hVq
    have := (continuous_enrm (d := n)).comp (continuous_fst (X := Fin n → ℝ) (Y := W))
    have := (continuous_enrm (d := p)).comp hVq
    fun_prop
  set Φk : ℕ → (Fin (n * p + p + n + 1) → ℝ) → ℝ := fun k x => mm2 fun a l => fPO V ψ x (U k l) (Wn k a)
  set φk : ℕ → (Fin (n * p + p + n + 1) → ℝ) → ℝ := fun k x => mm2 fun a l => fAO V ψ x (U k l) (Wn k a)
  have tP : ∀ x, Tendsto (fun k => Φk k x) atTop (𝓝 (mmS Su Sw (fPO V ψ x))) := fun x =>
    tendsto_mm2_nets hSu hSw hu0 hw0 (cP x) U Wn hU hWn hUn hWnn
  have tA : ∀ x, Tendsto (fun k => φk k x) atTop (𝓝 (mmS Su Sw (fAO V ψ x))) := fun x =>
    tendsto_mm2_nets hSu hSw hu0 hw0 (cA x) U Wn hU hWn hUn hWnn
  have cφ : ∀ k, Continuous (φk k) := fun k => by
    simp only [φk, mm2]
    refine Continuous.finset_inf'_apply _ fun a _ => Continuous.finset_sup'_apply _ fun l _ => ?_
    unfold fAO; fun_prop
  have hk : ∀ k, μ.real {x | Φk k x ≤ c} ≤ 2 * μ.real {x | φk k x ≤ c} := fun k =>
    gordon_cgmt (U k) (fun a => V (Wn k a)) (fun a l => ψ (U k l) (Wn k a)) c
  set A : ℕ → Set (Fin (n * p + p + n + 1) → ℝ) := fun N => ⋂ k, ⋂ (_ : N ≤ k), {x | Φk k x ≤ c}
  set B : ℕ → Set (Fin (n * p + p + n + 1) → ℝ) := fun N => ⋃ k, ⋃ (_ : N ≤ k), {x | φk k x ≤ c}
  have hAm : Monotone A := fun N N' h x hx =>
    Set.mem_iInter₂.2 fun k hk => Set.mem_iInter₂.1 hx k (h.trans hk)
  have hBa : Antitone B := fun N N' h x hx => by
    obtain ⟨k, hk, hx⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨k, h.trans hk, hx⟩
  have hBm : ∀ N, MeasurableSet (B N) := fun N =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      measurableSet_le (cφ k).measurable measurable_const
  have h1 : {x | mmS Su Sw (fPO V ψ x) < c} ⊆ ⋃ N, A N := fun x hx => by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tP x).eventually (Iio_mem_nhds hx))
    exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun k hk => (le_of_lt (hN k hk) : Φk k x ≤ c)⟩
  have h2 : ⋂ N, B N ⊆ {x | mmS Su Sw (fAO V ψ x) ≤ c} := fun x hx => by
    by_contra hc'
    have hc : c < mmS Su Sw (fAO V ψ x) := not_le.1 hc'
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tA x).eventually (Ioi_mem_nhds hc))
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hx N)
    exact absurd (hN k hk) (not_lt.2 hxk)
  have hAB : ∀ N, μ.real (A N) ≤ 2 * μ.real (B N) := fun N =>
    (measureReal_mono (Set.iInter₂_subset N le_rfl)).trans ((hk N).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_iUnion₂ (s := fun k (_ : N ≤ k) =>
        {x | φk k x ≤ c}) N le_rfl)) (by norm_num)))
  have tAr : Tendsto (fun N => μ.real (A N)) atTop (𝓝 (μ.real (⋃ N, A N))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hAm)
  have tBr : Tendsto (fun N => μ.real (B N)) atTop (𝓝 (μ.real (⋂ N, B N))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (fun N => (hBm N).nullMeasurableSet) hBa ⟨0, measure_ne_top μ _⟩)
  have hlim := le_of_tendsto_of_tendsto' tAr (tBr.const_mul 2) hAB
  calc μ.real {x | mmS Su Sw (fPO V ψ x) < c} ≤ μ.real (⋃ N, A N) := measureReal_mono h1
    _ ≤ 2 * μ.real (⋂ N, B N) := hlim
    _ ≤ 2 * μ.real {x | mmS Su Sw (fAO V ψ x) ≤ c} :=
        mul_le_mul_of_nonneg_left (measureReal_mono h2) (by norm_num)

end Compact

end FrozenCGMT.Gauss
