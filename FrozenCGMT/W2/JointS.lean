/-
**`thm:obs-w2`(i)–(ii) for the convex model, at every `s ∈ [0,1]` and in `L¹`.**

The sequence of i.i.d.-row problems `SeqHyp` of `W2/Asymp`. The limit law does not depend on `s`.

* `EFam_congr`, `cG_congr`, `Vβ_congr`: the constants of the pseudo-Lipschitz rate do not depend on `n`.
* `seq_good`: up to probability `ε`, eventually, the row inputs satisfy the gradient bound and `√n‖β(0)‖ ≤ D`.
* `convSL`, `convSR`: convergence in probability for `g(ξ, a)` continuous, with `g(ξ, 0)` bounded and `g(ξ, ·)`
  pseudo-Lipschitz uniformly in `ξ`.
* `X4_seq`: `E(1 + ‖x_s‖/√n)⁴ ≤ M_G` over the row inputs and the Gaussian variables.
* **`rowConvL`, `rowConvR`**: the hypotheses of `RowConv`, hence bounded a.e. continuous test functions and continuous
  ones of quadratic growth, each in probability and in `L¹`, and `W₂`, at every `s`.
-/
import FrozenCGMT.W2.ConvGood
import FrozenCGMT.W2.JointW2R
import FrozenCGMT.W2.RatesIID2

open Matrix Finset FrozenCGMT.Gauss MeasureTheory Filter Topology ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Consts)
open W2 (ConvP)
open MSR.PopProb (prod_fst_le)

local notation "θs" => Frozen.Core.thS

/-! ### The constants do not depend on `n` -/

section Congr

variable {ι κ ι' κ' K : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] [DecidableEq K]
  {N N' : ℕ} {Λ Λ' : Type*} [Fintype Λ] [Fintype Λ']
  {m : Frozen.Model (EuclideanSpace ℝ ((ι ⊕ κ) × K)) N} (C : Coords m Λ) {Q : Consts ι κ}
  {m' : Frozen.Model (EuclideanSpace ℝ ((ι' ⊕ κ') × K)) N'} (C' : Coords m' Λ') {Q' : Consts ι' κ'}

lemma EFam_congr (hQ : SameScalars Q Q') (hL : C.QL = C'.QL) (hR : C.QR = C'.QR) (hm : m.μ = m'.μ)
    (c₀ Eb : ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    EFam C Q K c₀ Eb hA hB = EFam C' Q' K c₀ Eb hA hB := by
  simp only [EFam, KOE2, KΦ, G0_eq C Q, G0_eq C' Q', M4c_congr C C' hQ hL hR hm, Vc_congr C C' hQ hL hR hm,
    Cvar_congr hQ, Est.Frozen.A1, Est.Frozen.B1, Est.Frozen.C1', Est.Frozen.K1, Est.Frozen.K2, Est.Frozen.K3,
    Est.Frozen.K11, Est.Frozen.K12, Est.Frozen.K13, wObs, Est.Consts.β, hL, hR, hm,
    hQ.hμ, hQ.hc₃, hQ.hφ₁, hQ.hφ₂, hQ.hπ₀, hQ.hα]

end Congr

section SeqS

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  {ι κ Λ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, Fintype (Λ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  {N : ℕ → ℕ} {Q : ∀ n, Consts (ι n) (κ n)}
  {F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)} {PL : Measure ΞL} {PR : Measure ΞR}
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

lemma cG_congr (S : SeqHyp F PL PR) (n : ℕ) : cG (Q n) FL FR PL PR = cG (Q 0) FL FR PL PR := by
  simp only [cG, (S.hQ n).hα]

lemma Vβ_congr (S : SeqHyp F PL PR) (n : ℕ) : Vβ (F n) PL PR = Vβ (F 0) PL PR := by
  simp only [Vβ, S.hL n, S.hR n, (S.hQ n).hα]

lemma MG_congr (S : SeqHyp F PL PR) (n : ℕ) : MG (F n) PL PR = MG (F 0) PL PR := by
  simp only [MG, S.hL n, S.hR n, S.hm n, (S.hQ n).hα]

lemma seq_hp (S : SeqHyp F PL PR) : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) atTop atTop := by
  refine (S.hn.atTop_div_const (Q 0).hα).congr fun n => ?_
  rw [(Q n).hnp, ← (S.hQ n).hα]
  field_simp [(Q n).hα.ne']

/-- **The good row inputs**: the gradient bound and `√n‖β(0)‖ ≤ D` (through `S_β`). -/
theorem seq_good (S : SeqHyp F PL PR) {ε : ENNReal} (hε : 0 < ε) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop,
    ((Measure.pi fun _ : ι n => PL).prod (Measure.pi fun _ : κ n => PR))
      {w | w ∈ Ggood (Q n) FL FR PL PR ∧ (Q n).s * Sβ (F n) PL PR w ≤ D}ᶜ ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h1 : Tendsto (fun D : ℝ => ENNReal.ofReal (Vβ (F 0) PL PR / D)) atTop (𝓝 0) := by
    have : Tendsto (fun D : ℝ => Vβ (F 0) PL PR / D) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using ENNReal.tendsto_ofReal this
  obtain ⟨D, hD1, hD⟩ := ((h1.eventually (ge_mem_nhds hε2)).and (eventually_gt_atTop 0)).exists
  have h2 : Tendsto (fun n => ENNReal.ofReal (VG (ι := ι n) (κ := κ n) FL FR PL PR)) atTop (𝓝 0) := by
    have : Tendsto (fun n => VG (ι := ι n) (κ := κ n) FL FR PL PR) atTop (𝓝 (0 + 0)) :=
      (tendsto_const_nhds.div_atTop S.hn).add (tendsto_const_nhds.div_atTop (seq_hp S))
    simpa using ENNReal.tendsto_ofReal this
  refine ⟨D, hD, ?_⟩
  filter_upwards [h2.eventually (ge_mem_nhds hε2)] with n hn
  set PP := (Measure.pi fun _ : ι n => PL).prod (Measure.pi fun _ : κ n => PR)
  have hs := (Q n).s_pos
  have hi := Sβ_int (F n) PL PR S.hg4L S.hg4R
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := PP)
    (ae_of_all _ fun w => mul_nonneg hs.le (Sβ_nonneg (F n) PL PR w)) (hi.const_mul (Q n).s) D
  rw [integral_const_mul] at hmk
  have hm := Sβ_mean (F n) PL PR S.hg4L S.hg4R
  rw [Vβ_congr S n] at hm
  have hb : PP {w | D ≤ (Q n).s * Sβ (F n) PL PR w} ≤ ε / 2 := by
    refine le_trans ?_ hD1
    rw [← ENNReal.ofReal_toReal (measure_ne_top PP _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hD, mul_comm]
    exact hmk.trans hm
  have hsub : {w | w ∈ Ggood (Q n) FL FR PL PR ∧ (Q n).s * Sβ (F n) PL PR w ≤ D}ᶜ ⊆
      (Ggood (Q n) FL FR PL PR)ᶜ ∪ {w | D ≤ (Q n).s * Sβ (F n) PL PR w} := fun w hw => by
    by_contra h
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not, not_le] at h
    exact hw ⟨h.1, h.2.le⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add ((Ggood_bad PL PR S.hg4L S.hg4R).trans hn) hb).trans (ENNReal.add_halves ε).le))

/-- On the good row inputs, `‖β(s)‖ + n^{-1/2} ≤ (1 + D)e^K n^{-1/2}`. -/
lemma good_beta (S : SeqHyp F PL PR) {D : ℝ} (n : ℕ) {w : (ι n → ΞL) × (κ n → ΞR)}
    (hw : w ∈ Ggood (Q n) FL FR PL PR) (hD : (Q n).s * Sβ (F n) PL PR w ≤ D) :
    ‖((F n).m w).gf 0‖ ≤ cG (Q 0) FL FR PL PR * Real.sqrt (Fintype.card (ι n)) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv ((F n).C w) s‖ + (Q n).s⁻¹ ≤
        ((1 + D) * Real.exp (Kbc (F 0).C₀ (Q 0) K (cG (Q 0) FL FR PL PR))) * (Q n).s⁻¹ := by
  obtain ⟨h1, h2⟩ := Ggood_hyps (F n) PL PR hw
  rw [cG_congr S n] at h1 h2
  rw [Kbc_congr _ _ (S.hQ n) (S.hL n) (S.hR n) (S.hm n)] at h2
  refine ⟨h1, fun s hs => (h2 s hs).trans ?_⟩
  have hsp := (Q n).s_pos
  have h3 := (mul_le_mul_of_nonneg_left (beta0_Sβ (F n) (S.fp n) w) hsp.le).trans hD
  have := inv_pos.2 hsp
  gcongr

lemma continuous_XsC (n : ℕ) (s : ℝ) : Continuous fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) =>
    ((F n).m ω.1).X (θs s ω.2) :=
  (F n).continuous_X.comp (continuous_fst.prodMk ((continuous_thS s).comp continuous_snd))

/-- **`E(1 + ‖x_s‖/√n)⁴ ≤ M_G`** over the row inputs and the Gaussian variables, for every `s ∈ [0,1]`. -/
theorem X4_seq (S : SeqHyp F PL PR) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Integrable (fun ω => (1 + ‖((F n).m ω.1).X (θs s ω.2)‖ / (Q n).s) ^ 4) (Pn (N := N) PL PR n) ∧
    ∫ ω, (1 + ‖((F n).m ω.1).X (θs s ω.2)‖ / (Q n).s) ^ 4 ∂(Pn (N := N) PL PR n) ≤ MG (F 0) PL PR := by
  have hsp := (Q n).s_pos
  have hn := nR_pos (Q n)
  set μW := (Measure.pi fun _ : ι n => PL).prod (Measure.pi fun _ : κ n => PR)
  obtain ⟨hGi, hGe⟩ := G4_int (ι := ι n) (κ := κ n) PL PR (F n) S.hg4L S.hg4R
  have hX := (continuous_XsC (F := F) n s).norm
  have hc : Continuous fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) =>
      (1 + ‖((F n).m ω.1).X (θs s ω.2)‖ / (Q n).s) ^ 4 := (continuous_const.add (hX.div_const _)).pow 4
  have hw : ∀ w, Integrable (fun g => (1 + ‖((F n).m w).X (θs s g)‖ / (Q n).s) ^ 4) (gaussPi (N n + 1)) ∧
      ∫ g, (1 + ‖((F n).m w).X (θs s g)‖ / (Q n).s) ^ 4 ∂(gaussPi (N n + 1)) ≤ G4 (F n) w := fun w => by
    set c := ‖((F n).m w).gf 0‖ / (Q n).s
    have hc0 : 0 ≤ c := div_nonneg (norm_nonneg _) hsp.le
    have hf0 : ‖((F n).m w).gf 0‖ ≤ c * Real.sqrt (Fintype.card (ι n)) := le_of_eq (by
      simp only [c]; change _ = _ / (Q n).s * (Q n).s; field_simp)
    have hT : Tv ((F n).m w).nv ≤ (trace ((F n).C w).QR + trace ((F n).C w).QL) * (Fintype.card (ι n) : ℝ) := by
      rw [Tv_eq ((F n).C w) (Q := Q n), mul_comm]
    have hpg : PolyGrowth (fun z : EuclideanSpace ℝ ((ι n ⊕ κ n) × K) => 1 + ‖z‖ / (Q n).s) :=
      polyGrowth_of_linear (K := 1 + (Q n).s⁻¹) fun z => by
        have := norm_nonneg z; have := inv_pos.2 hsp
        rw [abs_of_nonneg (by positivity), div_eq_mul_inv]; nlinarith
    have hcw : Continuous fun g => 1 + ‖((F n).m w).X (θs s g)‖ / (Q n).s :=
      continuous_const.add ((continuous_X_s (m := (F n).m w) s).norm.div_const _)
    exact ⟨((((F n).m w).pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) hpg).pow 4).integrable
      (hcw.pow 4).aestronglyMeasurable,
      (((F n).m w).apriori4 hn hc0 hf0 hT hs).trans (M4_le_G4 (F n) w)⟩
  have hI : Integrable (fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) =>
      (1 + ‖((F n).m ω.1).X (θs s ω.2)‖ / (Q n).s) ^ 4) (μW.prod (gaussPi (N n + 1))) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).2 ⟨Eventually.of_forall fun w => (hw w).1, ?_⟩
    refine Integrable.mono' hGi hc.aestronglyMeasurable.norm.integral_prod_right'
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have e : ∫ g, ‖(1 + ‖((F n).m w).X (θs s g)‖ / (Q n).s) ^ 4‖ ∂(gaussPi (N n + 1)) =
        ∫ g, (1 + ‖((F n).m w).X (θs s g)‖ / (Q n).s) ^ 4 ∂(gaussPi (N n + 1)) :=
      integral_congr_ae (Eventually.of_forall fun g => Real.norm_of_nonneg (by positivity))
    rw [e]; exact (hw w).2
  refine ⟨hI, ?_⟩
  rw [← MG_congr S n, ← hGe]
  refine (le_of_eq (integral_prod _ hI)).trans ?_
  exact integral_mono hI.integral_prod_left hGi fun w => (hw w).2

/-- `E g` under the joint law, for `g` of quadratic growth. -/
lemma integral_jointQ {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    [SecondCountableTopology Ξ] (G : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    (hg4 : Integrable (fun ξ => ‖G.g ξ 0‖ ^ 4) P) {g : Ξ × EuclideanSpace ℝ K → ℝ} (hg : Continuous g) {a b : ℝ}
    (hb : 0 ≤ b) (hgb : ∀ ξ v, |g (ξ, v)| ≤ a + b * ‖v‖ ^ 2) :
    ∫ q, g q ∂(jointLaw G Sg P) = ∫ x, rE Sg (fun ξ z => g (ξ, G.sol ξ z)) x ∂P := by
  have hc : Continuous fun p : Ξ × EuclideanSpace ℝ K => g (p.1, G.sol p.1 p.2) :=
    hg.comp (continuous_fst.prodMk G.continuous_sol)
  have hi : Integrable (fun p : Ξ × EuclideanSpace ℝ K => g (p.1, G.sol p.1 p.2))
      (P.prod (multivariateGaussian 0 Sg)) :=
    (integrable_bound G Sg P hg4 a (b * (2 / G.μ ^ 2))).mono' hc.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      have h1 := hgb p.1 (G.sol p.1 p.2)
      have h2 := mul_le_mul_of_nonneg_left (sol_sq_le G p.1 p.2) hb
      nlinarith)
  rw [jointLaw, integral_map (measurable_jsol G).aemeasurable hg.aestronglyMeasurable, integral_prod _ hi]
  rfl

/-- The law of large numbers for the `L`-inputs. -/
lemma lln_inLC (hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop) {Y : ΞL → ℝ}
    (hY : MemLp Y 2 PL) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => ((Measure.pi fun _ : ι n => PL).prod (Measure.pi fun _ : κ n => PR))
      {w | t ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (w.1 i) - ∫ x, Y x ∂PL|}) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => ENNReal.ofReal (variance Y PL / ((Fintype.card (ι n) : ℝ) * t ^ 2)))
      atTop (𝓝 0) := by
    have : Tendsto (fun n => variance Y PL / ((Fintype.card (ι n) : ℝ) * t ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hn.atTop_mul_const (by positivity))
    simpa using ENNReal.tendsto_ofReal this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le) fun n =>
    (MSR.PopProb.prod_fst_le (Measure.pi fun _ : ι n => PL) (Measure.pi fun _ : κ n => PR)
      {ξ | t ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂PL|}).trans (lln_cheb PL hY ht)

/-- The law of large numbers for the `R`-inputs. -/
lemma lln_inRC (hn : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) atTop atTop) {Y : ΞR → ℝ}
    (hY : MemLp Y 2 PR) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => ((Measure.pi fun _ : ι n => PL).prod (Measure.pi fun _ : κ n => PR))
      {w | t ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, Y (w.2 i) - ∫ x, Y x ∂PR|}) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => ENNReal.ofReal (variance Y PR / ((Fintype.card (κ n) : ℝ) * t ^ 2)))
      atTop (𝓝 0) := by
    have : Tendsto (fun n => variance Y PR / ((Fintype.card (κ n) : ℝ) * t ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hn.atTop_mul_const (by positivity))
    simpa using ENNReal.tendsto_ofReal this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le) fun n =>
    (MSR.PopProb.prod_snd_le (Measure.pi fun _ : ι n => PL) (Measure.pi fun _ : κ n => PR)
      {ξ | t ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂PR|}).trans (lln_cheb PR hY ht)

/-- The pairs `(ξ, row of x_s)`, `L`-rows. -/
noncomputable def pairCL (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (s : ℝ) (n : ℕ)
    (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) (i : ι n) : ΞL × EuclideanSpace ℝ K :=
  (ω.1.1 i, rowL (Sum.inl i) (((F n).m ω.1).X (θs s ω.2)))

lemma continuous_pairCL (s : ℝ) (n : ℕ) (i : ι n) :
    Continuous fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) => pairCL F s n ω i :=
  ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).prodMk
    ((rowL _).continuous.comp (continuous_XsC n s))

/-- **Joint row averages at `s`, `L`-rows**: `g` is continuous, `g(ξ, 0)` is bounded, and `g(ξ, ·)` is
pseudo-Lipschitz uniformly in `ξ`. -/
theorem convSL (S : SeqHyp F PL PR) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) {g : ΞL × EuclideanSpace ℝ K → ℝ}
    (hg : Continuous g) {B L : ℝ} (hL0 : 0 ≤ L) (hB : ∀ ξ, |g (ξ, 0)| ≤ B)
    (hL : ∀ ξ, IsPLip (fun a => g (ξ, a)) L 1) :
    ConvP (Pn PL PR) (fun n ω => empM (pairCL F s n ω)) (jointLaw FL ((F 0).C₀.QR) PL) g := by
  intro t ht
  set Φ : ΞL → EuclideanSpace ℝ K → ℝ := fun ξ a => g (ξ, a) with hΦ
  have hgb : ∀ ξ v, |g (ξ, v)| ≤ (B + L) + 2 * L * ‖v‖ ^ 2 := fun ξ v => plip_growth hL0 (hB ξ) (hL ξ) v
  have hL2 : 0 ≤ 2 * L := by positivity
  have hΦc : ∀ ξ, Continuous (Φ ξ) := fun ξ => hg.comp (continuous_const.prodMk continuous_id)
  have hpg : ∀ ξ, PolyGrowth (Φ ξ) := fun ξ => ⟨|B + L| + 2 * L, 2, fun v => (hgb ξ v).trans (by
    have h1 := le_abs_self (B + L)
    have h2 := abs_nonneg (B + L)
    have h3 := norm_nonneg v
    nlinarith [mul_nonneg h2 h3, mul_nonneg h2 (sq_nonneg ‖v‖), mul_nonneg hL2 h3])⟩
  have eΦ : ∀ n, PhiL (F n) Φ = PhiL (F 0) Φ := fun n => by simp only [PhiL, S.hR n]
  have hm : MemLp (PhiL (F 0) Φ) 2 PL := memLp_PhiL (F 0) PL S.hg4L hg.measurable
    (memLp_const (B + L)) hL2 fun ξ a => hgb ξ a
  have hcs : Continuous fun p : ΞL × EuclideanSpace ℝ K => g (p.1, FL.sol p.1 p.2) :=
    hg.comp (continuous_fst.prodMk FL.continuous_sol)
  have hbm : Measurable (PhiL (F 0) Φ) := (RowSide.stronglyMeasurable_rowE _ hcs).measurable
  have hsq : Tendsto (fun n => Real.sqrt (Q n).s) atTop atTop := by
    simp only [Est.Consts.s]
    exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp S.hn)
  set c₀ := cG (Q 0) FL FR PL PR with hc₀d
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have eI : ∫ q, g q ∂(jointLaw FL ((F 0).C₀.QR) PL) = ∫ x, PhiL (F 0) Φ x ∂PL :=
    integral_jointQ FL _ PL S.hg4L hg hL2 hgb
  refine (conv_good (PW := fun n => (Measure.pi fun _ : ι n => PL).prod (Measure.pi fun _ : κ n => PR))
    (PG := fun n => gaussPi (N n + 1))
    (X := fun n ω => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, g (pairCL F s n ω i))
    (Y := fun n w => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, PhiL (F 0) Φ (w.1 i))
    (c := ∫ x, PhiL (F 0) Φ x ∂PL)
    (fun n => ?_) (fun n => ?_) (fun n w => ?_) (fun ε hε => ?_) (fun t ht => ?_) ht).congr fun n => ?_
  · exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      hg.comp (continuous_pairCL s n i))).measurable
  · exact (Finset.measurable_sum _ fun i _ =>
      hbm.comp ((measurable_pi_apply i).comp measurable_fst)).const_mul _
  · exact (zeta_w (F n) hΦc hL2 (A := fun _ => B + L) (fun ξ a => hgb ξ a) w hs).1
  · obtain ⟨D, hD, hgood⟩ := seq_good S hε
    set Eb := (1 + D) * Real.exp (Kbc (F 0).C₀ (Q 0) K c₀) with hEb
    set C := 2 * (L * (4 + 2) * M4c (F 0).C₀ c₀) +
      EPLS (F 0).C₀ (Q 0) K c₀ Eb (by norm_num : (0:ℝ) ≤ 4) hL0 with hC
    refine ⟨fun n => {w | w ∈ Ggood (Q n) FL FR PL PR ∧ (Q n).s * Sβ (F n) PL PR w ≤ D},
      fun n => C / Real.sqrt (Q n).s, tendsto_const_nhds.div_atTop hsq, hgood, fun n w hw => ?_⟩
    obtain ⟨hf0, hβ⟩ := good_beta S n hw.1 hw.2
    obtain ⟨hδ, hδ1, hopt⟩ := MSR.delta_opt (Q n)
    have h := rate_plip_LS_s hs ((F n).H w) hc₀ hf0 hβ hL0 (φ := fun i => Φ (w.1 i)) (β := fun _ => 1)
      (fun _ => zero_le_one) (fun i => hL _) (by norm_num : (0:ℝ) ≤ 4) MSR.rms_one hδ hδ1
    rw [hopt] at h
    have e1 : EPLS ((F n).C w) (Q n) K c₀ Eb (by norm_num : (0:ℝ) ≤ 4) hL0 =
        EPLS (F 0).C₀ (Q 0) K c₀ Eb (by norm_num : (0:ℝ) ≤ 4) hL0 := by
      unfold EPLS
      rw [EFam_eq (F n) w, EFam_congr _ (F 0).C₀ (S.hQ n) (S.hL n) (S.hR n) (S.hm n)]
    rw [e1, (F n).M4c_eq w, M4c_congr _ _ (S.hQ n) (S.hL n) (S.hR n) (S.hm n)] at h
    have e0 := E0_eq (F n) hΦc hpg w
    rw [eΦ n] at e0
    rw [e0] at h
    exact h
  · exact lln_inLC S.hn hm ht
  · simp only [integral_empM' _ hg.measurable, eI]

/-- **`thm:obs-w2`(i)–(ii) for the convex model at `s ∈ [0,1]`, `L`-rows, jointly with the row inputs.** -/
theorem rowConvL (S : SeqHyp F PL PR) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    RowConv (Pn PL PR) (fun n ω => pairCL F s n ω) (jointLaw FL ((F 0).C₀.QR) PL) PL (1 * MG (F 0) PL PR) := by
  have key : ∀ n, Integrable (fun ω => ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖(pairCL F s n ω i).2‖ ^ 2) ^ 2)
      (Pn (N := N) PL PR n) ∧
      ∫ ω, ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖(pairCL F s n ω i).2‖ ^ 2) ^ 2 ∂(Pn (N := N) PL PR n) ≤
        1 * MG (F 0) PL PR := fun n => by
    obtain ⟨hI, hM⟩ := X4_seq S hs n
    have hpt : ∀ ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ),
        ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖(pairCL F s n ω i).2‖ ^ 2) ^ 2 ≤
        1 * (1 + ‖((F n).m ω.1).X (θs s ω.2)‖ / (Q n).s) ^ 4 := fun ω => by
      have h := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (sum_nonneg fun _ _ => sq_nonneg _)) (rowsL_sq_le (Q n) (((F n).m ω.1).X (θs s ω.2))) 2
      refine h.trans (le_of_eq ?_)
      ring
    have hc : Continuous fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) =>
        ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖(pairCL F s n ω i).2‖ ^ 2) ^ 2 :=
      (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_snd.comp (continuous_pairCL s n i)).norm.pow 2)).pow 2
    have hi := (hI.const_mul (1)).mono' hc.measurable.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt q)
    refine ⟨hi, (integral_mono hi (hI.const_mul (1)) hpt).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have hsq : Integrable (fun a => ‖a‖ ^ 2) ((jointLaw FL ((F 0).C₀.QR) PL).map Prod.snd) := by
    have e : (jointLaw FL ((F 0).C₀.QR) PL).map Prod.snd = rowLaw FL ((F 0).C₀.QR) PL := by
      rw [jointLaw, Measure.map_map measurable_snd (measurable_jsol FL)]; rfl
    rw [e]
    exact integrable_sq_of_one_add (integrable_sq_rowLaw FL _ PL S.hg4L)
  have hfst : (jointLaw FL ((F 0).C₀.QR) PL).map Prod.fst = PL := by
    rw [jointLaw, Measure.map_map measurable_fst (measurable_jsol FL)]
    exact (Measure.map_fst_prod).trans (by simp)
  have hmeas : ∀ n i, Measurable fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) =>
      pairCL F s n ω i := fun n i =>
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
      ((rowL _).continuous.comp (continuous_XsC n s)).measurable
  have hinp : ∀ n i, MeasurePreserving (fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) => ω.1.1 i)
      (Pn (N := N) PL PR n) PL := fun n i =>
    (((measurePreserving_eval (fun _ : ι n => PL) i).comp
      (measurePreserving_fst (μ := Measure.pi fun _ : ι n => PL) (ν := Measure.pi fun _ : κ n => PR)))).comp
      (measurePreserving_fst (ν := gaussPi (N n + 1)))
  have hlln : ∀ Y : ΞL → ℝ, MemLp Y 2 PL → ∀ t : ℝ, 0 < t → Tendsto (fun n => Pn (N := N) PL PR n
      {ω | t ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (ω.1.1 i) - ∫ x, Y x ∂PL|}) atTop (𝓝 0) :=
    fun Y hY t ht => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (lln_inLC (ι := ι) (κ := κ) (PL := PL) (PR := PR) S.hn hY ht)
      (fun _ => bot_le) fun n => prod_fst_le ((Measure.pi fun _ : ι n => PL).prod
        (Measure.pi fun _ : κ n => PR)) (gaussPi (N n + 1))
        {w | t ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (w.1 i) - ∫ x, Y x ∂PL|}
  exact
  { pr := fun n => inferInstance
    pJ := inferInstance
    fst := hfst
    sq := hsq
    meas := hmeas
    inp := hinp
    lln := hlln
    conv := fun g B L hg hL0 hB hL => convSL S hs hg hL0 hB hL
    int4 := fun n => (key n).1
    mom4 := fun n => (key n).2 }

/-- The pairs `(ξ, row of x_s)`, `R`-rows. -/
noncomputable def pairCR (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (s : ℝ) (n : ℕ)
    (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) (i : κ n) : ΞR × EuclideanSpace ℝ K :=
  (ω.1.2 i, rowL (Sum.inr i) (((F n).m ω.1).X (θs s ω.2)))

lemma continuous_pairCR (s : ℝ) (n : ℕ) (i : κ n) :
    Continuous fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) => pairCR F s n ω i :=
  ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).prodMk
    ((rowL _).continuous.comp (continuous_XsC n s))

/-- **Joint row averages at `s`, `R`-rows**: `g` is continuous, `g(ξ, 0)` is bounded, and `g(ξ, ·)` is
pseudo-Lipschitz uniformly in `ξ`. -/
theorem convSR (S : SeqHyp F PL PR) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) {g : ΞR × EuclideanSpace ℝ K → ℝ}
    (hg : Continuous g) {B L : ℝ} (hL0 : 0 ≤ L) (hB : ∀ ξ, |g (ξ, 0)| ≤ B)
    (hL : ∀ ξ, IsPLip (fun a => g (ξ, a)) L 1) :
    ConvP (Pn PL PR) (fun n ω => empM (pairCR F s n ω)) (jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR) g := by
  intro t ht
  set Φ : ΞR → EuclideanSpace ℝ K → ℝ := fun ξ a => g (ξ, a) with hΦ
  have hgb : ∀ ξ v, |g (ξ, v)| ≤ (B + L) + 2 * L * ‖v‖ ^ 2 := fun ξ v => plip_growth hL0 (hB ξ) (hL ξ) v
  have hL2 : 0 ≤ 2 * L := by positivity
  have hΦc : ∀ ξ, Continuous (Φ ξ) := fun ξ => hg.comp (continuous_const.prodMk continuous_id)
  have hpg : ∀ ξ, PolyGrowth (Φ ξ) := fun ξ => ⟨|B + L| + 2 * L, 2, fun v => (hgb ξ v).trans (by
    have h1 := le_abs_self (B + L)
    have h2 := abs_nonneg (B + L)
    have h3 := norm_nonneg v
    nlinarith [mul_nonneg h2 h3, mul_nonneg h2 (sq_nonneg ‖v‖), mul_nonneg hL2 h3])⟩
  have eΦ : ∀ n, PhiR (F n) Φ = PhiR (F 0) Φ := fun n => by simp only [PhiR, S.hL n, (S.hQ n).hα]
  have hm : MemLp (PhiR (F 0) Φ) 2 PR := memLp_PhiR (F 0) PR S.hg4R hg.measurable
    (memLp_const (B + L)) hL2 fun ξ a => hgb ξ a
  have hcs : Continuous fun p : ΞR × EuclideanSpace ℝ K => g (p.1, FR.sol p.1 p.2) :=
    hg.comp (continuous_fst.prodMk FR.continuous_sol)
  have hbm : Measurable (PhiR (F 0) Φ) := (RowSide.stronglyMeasurable_rowE _ hcs).measurable
  have hsq : Tendsto (fun n => Real.sqrt (Q n).s) atTop atTop := by
    simp only [Est.Consts.s]
    exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp S.hn)
  set c₀ := cG (Q 0) FL FR PL PR with hc₀d
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have eI : ∫ q, g q ∂(jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR) = ∫ x, PhiR (F 0) Φ x ∂PR :=
    integral_jointQ FR _ PR S.hg4R hg hL2 hgb
  refine (conv_good (PW := fun n => (Measure.pi fun _ : ι n => PL).prod (Measure.pi fun _ : κ n => PR))
    (PG := fun n => gaussPi (N n + 1))
    (X := fun n ω => (Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, g (pairCR F s n ω i))
    (Y := fun n w => (Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, PhiR (F 0) Φ (w.2 i))
    (c := ∫ x, PhiR (F 0) Φ x ∂PR)
    (fun n => ?_) (fun n => ?_) (fun n w => ?_) (fun ε hε => ?_) (fun t ht => ?_) ht).congr fun n => ?_
  · exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      hg.comp (continuous_pairCR s n i))).measurable
  · exact (Finset.measurable_sum _ fun i _ =>
      hbm.comp ((measurable_pi_apply i).comp measurable_snd)).const_mul _
  · exact (zeta_wR (F n) hΦc hL2 (A := fun _ => B + L) (fun ξ a => hgb ξ a) w hs).1
  · obtain ⟨D, hD, hgood⟩ := seq_good S hε
    set Eb := (1 + D) * Real.exp (Kbc (F 0).C₀ (Q 0) K c₀) with hEb
    set C := 2 * (L * (4 + 2 * Real.sqrt (Q 0).α) * M4c (F 0).C₀ c₀) +
      EPLRS (F 0).C₀ (Q 0) K c₀ Eb (by norm_num : (0:ℝ) ≤ 4) hL0 with hC
    refine ⟨fun n => {w | w ∈ Ggood (Q n) FL FR PL PR ∧ (Q n).s * Sβ (F n) PL PR w ≤ D},
      fun n => C / Real.sqrt (Q n).s, tendsto_const_nhds.div_atTop hsq, hgood, fun n w hw => ?_⟩
    obtain ⟨hf0, hβ⟩ := good_beta S n hw.1 hw.2
    obtain ⟨hδ, hδ1, hopt⟩ := MSR.delta_opt (Q n)
    have h := rate_plip_RS_s hs ((F n).H w) hc₀ hf0 hβ hL0 (φ := fun i => Φ (w.2 i)) (β := fun _ => 1)
      (fun _ => zero_le_one) (fun i => hL _) (by norm_num : (0:ℝ) ≤ 4) MSR.rms_one hδ hδ1
    rw [hopt] at h
    have e1 : EPLRS ((F n).C w) (Q n) K c₀ Eb (by norm_num : (0:ℝ) ≤ 4) hL0 =
        EPLRS (F 0).C₀ (Q 0) K c₀ Eb (by norm_num : (0:ℝ) ≤ 4) hL0 := by
      unfold EPLRS
      rw [EFam_eq (F n) w, EFam_congr _ (F 0).C₀ (S.hQ n) (S.hL n) (S.hR n) (S.hm n)]
      simp only [(S.hQ n).hα]
    rw [e1, (F n).M4c_eq w, M4c_congr _ _ (S.hQ n) (S.hL n) (S.hR n) (S.hm n), (S.hQ n).hα] at h
    have e0 := E0_eqR (F n) hΦc hpg w
    rw [eΦ n] at e0
    rw [e0] at h
    exact h
  · exact lln_inRC (seq_hp S) hm ht
  · simp only [integral_empM' _ hg.measurable, eI]

/-- **`thm:obs-w2`(i)–(ii) for the convex model at `s ∈ [0,1]`, `R`-rows, jointly with the row inputs.** -/
theorem rowConvR (S : SeqHyp F PL PR) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    RowConv (Pn PL PR) (fun n ω => pairCR F s n ω) (jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR) PR ((Q 0).α ^ 2 * MG (F 0) PL PR) := by
  have key : ∀ n, Integrable (fun ω => ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, ‖(pairCR F s n ω i).2‖ ^ 2) ^ 2)
      (Pn (N := N) PL PR n) ∧
      ∫ ω, ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, ‖(pairCR F s n ω i).2‖ ^ 2) ^ 2 ∂(Pn (N := N) PL PR n) ≤
        (Q 0).α ^ 2 * MG (F 0) PL PR := fun n => by
    obtain ⟨hI, hM⟩ := X4_seq S hs n
    have hpt : ∀ ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ),
        ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, ‖(pairCR F s n ω i).2‖ ^ 2) ^ 2 ≤
        (Q 0).α ^ 2 * (1 + ‖((F n).m ω.1).X (θs s ω.2)‖ / (Q n).s) ^ 4 := fun ω => by
      have h := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (sum_nonneg fun _ _ => sq_nonneg _)) (rowsR_sq_le (Q n) (((F n).m ω.1).X (θs s ω.2))) 2
      refine h.trans (le_of_eq ?_)
      rw [← (S.hQ n).hα]; ring
    have hc : Continuous fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) =>
        ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, ‖(pairCR F s n ω i).2‖ ^ 2) ^ 2 :=
      (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_snd.comp (continuous_pairCR s n i)).norm.pow 2)).pow 2
    have hi := (hI.const_mul ((Q 0).α ^ 2)).mono' hc.measurable.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt q)
    refine ⟨hi, (integral_mono hi (hI.const_mul ((Q 0).α ^ 2)) hpt).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have hsq : Integrable (fun a => ‖a‖ ^ 2) ((jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR).map Prod.snd) := by
    have e : (jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR).map Prod.snd = rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR := by
      rw [jointLaw, Measure.map_map measurable_snd (measurable_jsol FR)]; rfl
    rw [e]
    exact integrable_sq_of_one_add (integrable_sq_rowLaw FR _ PR S.hg4R)
  have hfst : (jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR).map Prod.fst = PR := by
    rw [jointLaw, Measure.map_map measurable_fst (measurable_jsol FR)]
    exact (Measure.map_fst_prod).trans (by simp)
  have hmeas : ∀ n i, Measurable fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) =>
      pairCR F s n ω i := fun n i =>
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk
      ((rowL _).continuous.comp (continuous_XsC n s)).measurable
  have hinp : ∀ n i, MeasurePreserving (fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) => ω.1.2 i)
      (Pn (N := N) PL PR n) PR := fun n i =>
    (((measurePreserving_eval (fun _ : κ n => PR) i).comp
      (measurePreserving_snd (μ := Measure.pi fun _ : ι n => PL) (ν := Measure.pi fun _ : κ n => PR)))).comp
      (measurePreserving_fst (ν := gaussPi (N n + 1)))
  have hlln : ∀ Y : ΞR → ℝ, MemLp Y 2 PR → ∀ t : ℝ, 0 < t → Tendsto (fun n => Pn (N := N) PL PR n
      {ω | t ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, Y (ω.1.2 i) - ∫ x, Y x ∂PR|}) atTop (𝓝 0) :=
    fun Y hY t ht => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (lln_inRC (ι := ι) (κ := κ) (PL := PL) (PR := PR) (seq_hp S) hY ht)
      (fun _ => bot_le) fun n => prod_fst_le ((Measure.pi fun _ : ι n => PL).prod
        (Measure.pi fun _ : κ n => PR)) (gaussPi (N n + 1))
        {w | t ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, Y (w.2 i) - ∫ x, Y x ∂PR|}
  exact
  { pr := fun n => inferInstance
    pJ := inferInstance
    fst := hfst
    sq := hsq
    meas := hmeas
    inp := hinp
    lln := hlln
    conv := fun g B L hg hL0 hB hL => convSR S hs hg hL0 hB hL
    int4 := fun n => (key n).1
    mom4 := fun n => (key n).2 }

end SeqS

end FrozenCGMT.Bridge
