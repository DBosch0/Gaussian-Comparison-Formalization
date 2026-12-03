/-
**Fixed and random masks** (`ass:mask`, `thm:sgd`(ii)–(iii)).

The masks are independent of `X`, `y` and `w₀`. Nothing else is assumed: they may be deterministic, and dependent across
rows and steps. Only the frequencies of the patterns matter.

* `tvd s π = Σ_σ |freq_σ(s) - π(σ)|` is twice the total variation distance of the empirical law of the patterns to `π`.
* `dev_masks`, **`good_masks`**: for fixed masks, the row averages are within `B·tvd + u` of their means under `P ⊗ π`, with
  probability at least `1 - V/(nu²)` over the i.i.d. `y` (or `w₀`). `B`, `V` do not depend on the masks or on `n`.
* `MaskPop`: the data. `MaskPop.sgd πL πR`: the `SGDPop` with patterns from `πL`, `πR`.
* **`MaskPop.rate`, `MaskPop.prob_good`**: for fixed masks, the order parameters are within `C(tvd + d n^{-1/2})` of the fixed
  point for `(πL, πR)`, with probability at least `1 - C/d²` over `(y, w₀)`.
* `MaskPop.law`: the law of the inputs for random masks. `inputs`: if `tvd → 0` in probability, then `PopProb.Inputs` holds.
  **`MaskPop.masks_weak`, `masks_w2`, `masks_chaos`**: the limits of the SGD trajectories.
* **`tvd_iid`**: for i.i.d. patterns, `E tvd ≤ (2^M/n)^{1/2}`. `tvd_iid_tendsto`: so `tvd → 0` in probability.
-/
import FrozenCGMT.MSR.SGDLimit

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
open FrozenCGMT.Est (Consts)

/-! ### Frequencies -/

/-- The patterns. -/
abbrev Pat (M : ℕ) := Fin M → Bool

variable {M : ℕ}

section Freq

variable {σ : Type*} [Fintype σ]

/-- The frequency of a pattern. -/
noncomputable def freq (s : σ → Pat M) (q : Pat M) : ℝ := (Fintype.card σ : ℝ)⁻¹ * ∑ i, if s i = q then 1 else 0

/-- Twice the total variation distance of the empirical law of the patterns to `π`. -/
noncomputable def tvd (s : σ → Pat M) (π : Measure (Pat M)) : ℝ := ∑ q, |freq s q - π.real {q}|

lemma tvd_nonneg (s : σ → Pat M) (π : Measure (Pat M)) : 0 ≤ tvd s π := sum_nonneg fun _ _ => abs_nonneg _

lemma avg_freq (s : σ → Pat M) (m : Pat M → ℝ) :
    (Fintype.card σ : ℝ)⁻¹ * ∑ i, m (s i) = ∑ q, freq s q * m q := by
  have h : ∀ i, m (s i) = ∑ q, (if s i = q then 1 else 0) * m q := fun i => by simp
  simp_rw [h, freq]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun q _ => by rw [← sum_mul]; ring

end Freq

/-! ### Row averages with given patterns -/

section Avg

variable {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K]
variable {Y : Lay K} (F : RowFam (Inp M) Y τ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
  (π : Measure (Pat M)) [IsProbabilityMeasure π]

/-- The moment condition for every pattern. -/
def Mom4 : Prop := ∀ q : Pat M, MemLp (fun y => g0sq F (y, q)) 2 μ

/-- The constant in front of `tvd`. -/
noncomputable def Bf (f : Inp M → ℝ) : ℝ := ∑ q, |∫ y, f (y, q) ∂μ|

/-- The sum of the variances. -/
noncomputable def Vf (f : Inp M → ℝ) : ℝ := ∑ q, variance (fun y => f (y, q)) μ

lemma Bf_nonneg (f : Inp M → ℝ) : 0 ≤ Bf μ f := sum_nonneg fun _ _ => abs_nonneg _

lemma Vf_nonneg (f : Inp M → ℝ) : 0 ≤ Vf μ f := sum_nonneg fun _ _ => variance_nonneg _ _

variable {F μ}

lemma Test.slice {f : Inp M → ℝ} (hf : Test F f) (h4 : Mom4 F μ) (q : Pat M) : MemLp (fun y => f (y, q)) 2 μ := by
  obtain ⟨C, hC, hb⟩ := hf.bd
  have hc : Continuous fun y : ℝ => f (y, q) :=
    Continuous.comp (g := f) (f := fun y : ℝ => (y, q)) hf.cont (continuous_id.prodMk continuous_const)
  exact (((memLp_const (1:ℝ)).add (h4 q)).const_mul C).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb (y, q))

variable {π}

lemma Test.mean {f : Inp M → ℝ} (hf : Test F f) (hi : Integrable (g0sq F) (μ.prod π)) :
    ∫ x, f x ∂(μ.prod π) = ∑ q, π.real {q} * ∫ y, f (y, q) ∂μ := by
  obtain ⟨C, hC, hb⟩ := hf.bd
  have hI : Integrable f (μ.prod π) := (((integrable_const (1:ℝ)).add hi).const_mul C).mono'
    hf.cont.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  rw [integral_prod_symm f hI, integral_fintype Integrable.of_finite]
  rfl

variable {σ : Type*} [Fintype σ] [Nonempty σ]

/-- **The bias and the fluctuations of a row average, for fixed patterns `s`.** -/
theorem dev_masks (h4 : Mom4 F μ) (hi : Integrable (g0sq F) (μ.prod π)) {f : Inp M → ℝ} (hf : Test F f)
    (s : σ → Pat M) {u : ℝ} (hu : 0 < u) :
    (Measure.pi fun _ : σ => μ) {y | Bf μ f * tvd s π + u ≤ |dev (μ.prod π) f fun i => (y i, s i)|} ≤
      ENNReal.ofReal (Vf μ f / (Fintype.card σ * u ^ 2)) := by
  have hn : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h := cheb_indep (σ := σ) μ (f := fun i y => f (y, s i)) (fun i => hf.slice h4 (s i)) hu
  refine (measure_mono fun y hy => ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [Set.mem_setOf_eq] at hy ⊢
    have hb : |(Fintype.card σ : ℝ)⁻¹ * ∑ i, ∫ y, f (y, s i) ∂μ - ∫ x, f x ∂(μ.prod π)| ≤ Bf μ f * tvd s π := by
      rw [hf.mean hi, avg_freq s fun q => ∫ y, f (y, q) ∂μ, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_comm, tvd, sum_mul]
      refine sum_le_sum fun q _ => ?_
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun q => |∫ y, f (y, q) ∂μ|) (fun _ _ => abs_nonneg _) (mem_univ q)) (abs_nonneg _)
    have h3 := abs_sub_le ((Fintype.card σ : ℝ)⁻¹ * ∑ i, f (y i, s i))
      ((Fintype.card σ : ℝ)⁻¹ * ∑ i, ∫ y, f (y, s i) ∂μ) (∫ x, f x ∂(μ.prod π))
    have h5 : |dev (μ.prod π) f fun i => (y i, s i)| =
      |(Fintype.card σ : ℝ)⁻¹ * ∑ i, f (y i, s i) - ∫ x, f x ∂(μ.prod π)| := rfl
    rw [h5] at hy
    linarith
  · have hv : (Fintype.card σ : ℝ)⁻¹ * ∑ i, variance (fun y => f (y, s i)) μ ≤ Vf μ f := by
      have h1 : ∑ i : σ, variance (fun y => f (y, s i)) μ ≤ ∑ i : σ, Vf μ f := sum_le_sum fun i _ =>
        single_le_sum (f := fun q => variance (fun y => f (y, q)) μ) (fun _ _ => variance_nonneg _ _) (mem_univ (s i))
      rw [sum_const, card_univ, nsmul_eq_mul] at h1
      calc _ ≤ (Fintype.card σ : ℝ)⁻¹ * (Fintype.card σ * Vf μ f) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by field_simp
    calc _ ≤ (Fintype.card σ : ℝ)⁻¹ * Vf μ f / u ^ 2 := by gcongr
      _ = _ := by field_simp

variable (F μ) in
/-- The constant `B` for the good event. -/
noncomputable def BG (Sg T : Matrix K K ℝ) : ℝ :=
  (∑ ab : K × K, (Bf μ (F.yQ Sg T ab.1 ab.2) + Bf μ (F.yχ Sg T ab.1 ab.2))) + Bf μ (g0sq F)

variable (F μ) in
/-- The constant `V` for the good event. -/
noncomputable def VG (Sg T : Matrix K K ℝ) : ℝ :=
  (∑ ab : K × K, (Vf μ (F.yQ Sg T ab.1 ab.2) + Vf μ (F.yχ Sg T ab.1 ab.2))) + Vf μ (g0sq F)

lemma BG_nonneg (Sg T : Matrix K K ℝ) : 0 ≤ BG F μ Sg T :=
  add_nonneg (sum_nonneg fun _ _ => add_nonneg (Bf_nonneg _ _) (Bf_nonneg _ _)) (Bf_nonneg _ _)

lemma VG_nonneg (Sg T : Matrix K K ℝ) : 0 ≤ VG F μ Sg T :=
  add_nonneg (sum_nonneg fun _ _ => add_nonneg (Vf_nonneg _ _) (Vf_nonneg _ _)) (Vf_nonneg _ _)

/-- **The good event, for fixed patterns**, with `δ = B·tvd + u`. -/
theorem good_masks (h4 : Mom4 F μ) (hi : Integrable (g0sq F) (μ.prod π)) (Sg : Matrix K K ℝ) {T : Matrix K K ℝ}
    (hT : SOk Y T) (s : σ → Pat M) {u : ℝ} (hu : 0 < u) :
    (Measure.pi fun _ : σ => μ)
      {y | ¬ Good F (μ.prod π) Sg T (BG F μ Sg T * tvd s π + u) fun i => (y i, s i)} ≤
      ENNReal.ofReal (VG F μ Sg T / (Fintype.card σ * u ^ 2)) := by
  set μs := Measure.pi fun _ : σ => μ
  have ht := tvd_nonneg s π
  set E := fun f : Inp M → ℝ => {y : σ → ℝ | Bf μ f * tvd s π + u ≤ |dev (μ.prod π) f fun i => (y i, s i)|} with hE
  have hEb : ∀ f, Test F f → μs (E f) ≤ ENNReal.ofReal (Vf μ f / (Fintype.card σ * u ^ 2)) := fun f hf =>
    dev_masks h4 hi hf s hu
  have hv : ∀ f : Inp M → ℝ, 0 ≤ Vf μ f / (Fintype.card σ * u ^ 2) := fun f =>
    div_nonneg (Vf_nonneg _ _) (by positivity)
  have p1 : ∀ ab : K × K, Bf μ (F.yQ Sg T ab.1 ab.2) + Bf μ (F.yχ Sg T ab.1 ab.2) ≤ BG F μ Sg T := fun ab => by
    have := single_le_sum (f := fun ab : K × K => Bf μ (F.yQ Sg T ab.1 ab.2) + Bf μ (F.yχ Sg T ab.1 ab.2))
      (fun _ _ => add_nonneg (Bf_nonneg _ _) (Bf_nonneg _ _)) (mem_univ ab)
    have h0 := Bf_nonneg μ (g0sq F)
    unfold BG
    linarith
  have b1 : ∀ a b, Bf μ (F.yQ Sg T a b) ≤ BG F μ Sg T := fun a b =>
    (le_add_of_nonneg_right (Bf_nonneg μ (F.yχ Sg T a b))).trans (p1 (a, b))
  have b2 : ∀ a b, Bf μ (F.yχ Sg T a b) ≤ BG F μ Sg T := fun a b =>
    (le_add_of_nonneg_left (Bf_nonneg μ (F.yQ Sg T a b))).trans (p1 (a, b))
  have b3 : Bf μ (g0sq F) ≤ BG F μ Sg T :=
    le_add_of_nonneg_left (sum_nonneg fun _ _ => add_nonneg (Bf_nonneg _ _) (Bf_nonneg _ _))
  have hsub : {y | ¬ Good F (μ.prod π) Sg T (BG F μ Sg T * tvd s π + u) fun i => (y i, s i)} ⊆
      (⋃ ab : K × K, (E (F.yQ Sg T ab.1 ab.2) ∪ E (F.yχ Sg T ab.1 ab.2))) ∪ E (g0sq F) := by
    intro y hy
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, E, Set.mem_setOf_eq, not_le] at hno
    refine hy ⟨fun a b => (hno.1 (a, b)).1.le.trans ?_, fun a b => (hno.1 (a, b)).2.le.trans ?_, hno.2.le.trans ?_⟩
    · linarith [mul_le_mul_of_nonneg_right (b1 a b) ht]
    · linarith [mul_le_mul_of_nonneg_right (b2 a b) ht]
    · linarith [mul_le_mul_of_nonneg_right b3 ht]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_iUnion_fintype_le _ _).trans (sum_le_sum fun ab _ => (measure_union_le _ _).trans
    (add_le_add (hEb _ (test_yQ F Sg hT ab.1 ab.2)) (hEb _ (test_yχ F Sg hT ab.1 ab.2)))))
    (hEb _ (test_g0sq F))).trans (le_of_eq ?_)
  simp_rw [← ENNReal.ofReal_add (hv _) (hv _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ab _ => add_nonneg (hv _) (hv _)),
    ← ENNReal.ofReal_add (sum_nonneg fun ab _ => add_nonneg (hv _) (hv _)) (hv _)]
  congr 1
  unfold VG
  rw [add_div, sum_div]
  simp_rw [add_div]

end Avg

/-! ### The data -/

/-- **The data of SGD, without the patterns**: `y_i ∼ μy` and `w_{0,j} ∼ μw`, i.i.d. and independent of the masks. -/
structure MaskPop where
  G : GD ℝ ℝ
  b : ℝ
  hl0 : Continuous fun q : ℝ × ℝ => G.lp q.1 q.2
  hl1 : Continuous fun q : ℝ × ℝ => iteratedDeriv 1 (G.lp q.1) q.2
  μy : Measure ℝ
  μw : Measure ℝ
  py : IsProbabilityMeasure μy
  pw : IsProbabilityMeasure μw
  my : Integrable (fun y => |G.lp y 0| ^ 4) μy
  mw : Integrable (fun w => |w| ^ 4) μw
  α : ℝ
  hα : 0 ≤ α

namespace MaskPop

variable (D : MaskPop)

instance : IsProbabilityMeasure D.μy := D.py

instance : IsProbabilityMeasure D.μw := D.pw

/-- **SGD with patterns from `πL` and `πR`**, independent of the labels and of the start. -/
noncomputable def sgd (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR] : SGDPop M where
  G := D.G
  b := D.b
  hl0 := D.hl0
  hl1 := D.hl1
  PL := D.μy.prod πL
  PR := D.μw.prod πR
  pL := by have := D.py; infer_instance
  pR := by have := D.pw; infer_instance
  mL := by have := D.py; exact D.my.comp_fst πL
  mR := by have := D.pw; exact D.mw.comp_fst πR
  α := D.α
  hα := D.hα

/-- From a Dirac pattern to all laws of patterns. -/
lemma slice_of_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : Inp M → ℝ} {q : Pat M}
    (hh : MemLp h 2 (μ.prod (Measure.dirac q))) : MemLp (fun y => h (y, q)) 2 μ := by
  have hm : Measurable fun y : ℝ => (y, q) := measurable_id.prodMk measurable_const
  rw [Measure.prod_dirac] at hh
  exact (memLp_map_measure_iff hh.aestronglyMeasurable hm.aemeasurable).1 hh

lemma mom4_of {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K] {Y : Lay K} (F : RowFam (Inp M) Y τ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ → ℝ} (hh : Integrable (fun y => |h y| ^ 4) μ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : ∀ x : Inp M, ‖(F.R x).gr 0‖ ≤ a * |h x.1| + b) : Mom4 F μ := fun q =>
  slice_of_dirac (SGDPop.memLp_g0' F (μ.prod (Measure.dirac q)) (h := fun x => h x.1)
    (hh.comp_fst (Measure.dirac q)) ha hb hle)

variable (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR]

lemma momL : Mom4 (D.sgd πL πR).famL D.μy := by
  have := D.py
  have hc := (D.sgd πL πR).cm_nonneg
  exact mom4_of _ D.my (by positivity) (Nat.cast_nonneg M) (D.sgd πL πR).norm_grL

lemma momR : Mom4 (D.sgd πL πR).famR D.μw := by
  have := D.pw
  have hc := (D.sgd πL πR).cm_nonneg
  exact mom4_of (h := fun w => w) _ D.mw zero_le_one (by positivity) (D.sgd πL πR).norm_grR

/-! ### Rates for fixed masks -/

section Rate

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]

/-- The good event for fixed masks, with `δ = B_L tvd_L + B_R tvd_R + u`. -/
noncomputable def δ (s : ι → Pat M) (c : κ → Pat M) (u : ℝ) : ℝ :=
  BG (D.sgd πL πR).famL D.μy (D.sgd πL πR).pop.fp.QR (-(D.sgd πL πR).pop.fp.χR) * tvd s πL +
  BG (D.sgd πL πR).famR D.μw (D.α • (D.sgd πL πR).pop.fp.QL) (-(D.α • (D.sgd πL πR).pop.fp.χL)) * tvd c πR + u

/-- Both families of row averages are within `δ` of their means. -/
structure GoodM (s : ι → Pat M) (c : κ → Pat M) (u : ℝ) (y : ι → ℝ) (w : κ → ℝ) : Prop where
  L : Good (D.sgd πL πR).famL (D.sgd πL πR).PL (D.sgd πL πR).pop.fp.QR (-(D.sgd πL πR).pop.fp.χR)
    (D.δ πL πR s c u) fun i => (y i, s i)
  R : Good (D.sgd πL πR).famR (D.sgd πL πR).PR ((D.sgd πL πR).α • (D.sgd πL πR).pop.fp.QL)
    (-((D.sgd πL πR).α • (D.sgd πL πR).pop.fp.χL)) (D.δ πL πR s c u) fun j => (w j, c j)

lemma good_mono {K τ Ξ σ : Type*} [Fintype K] [Fintype τ] [DecidableEq K] [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [Fintype σ] {Y : Lay K} {F : RowFam Ξ Y τ} {P : Measure Ξ} {Sg T : Matrix K K ℝ} {δ δ' : ℝ} {ξ : σ → Ξ}
    (h : Good F P Sg T δ ξ) (hδ : δ ≤ δ') : Good F P Sg T δ' ξ :=
  ⟨fun a b => (h.hQ a b).trans hδ, fun a b => (h.hχ a b).trans hδ, h.h0.trans hδ⟩

/-- **The good event has probability at least `1 - V_L/(nu²) - V_R/(pu²)` over `(y, w₀)`, for all masks.** -/
theorem prob_good (s : ι → Pat M) (c : κ → Pat M) {u : ℝ} (hu : 0 < u) :
    ((Measure.pi fun _ : ι => D.μy).prod (Measure.pi fun _ : κ => D.μw))
      {q | ¬ D.GoodM πL πR s c u q.1 q.2} ≤
      ENNReal.ofReal (VG (D.sgd πL πR).famL D.μy (D.sgd πL πR).pop.fp.QR (-(D.sgd πL πR).pop.fp.χR) /
        (Fintype.card ι * u ^ 2)) +
      ENNReal.ofReal (VG (D.sgd πL πR).famR D.μw (D.α • (D.sgd πL πR).pop.fp.QL)
        (-(D.α • (D.sgd πL πR).pop.fp.χL)) / (Fintype.card κ * u ^ 2)) := by
  have := D.py
  have := D.pw
  have h1 := good_masks (σ := ι) (D.momL πL πR) (D.sgd πL πR).pop.iL (D.sgd πL πR).pop.fp.QR
    (D.sgd πL πR).pop.fp.sokL s hu
  have h2 := good_masks (σ := κ) (D.momR πL πR) (D.sgd πL πR).pop.iR (D.α • (D.sgd πL πR).pop.fp.QL)
    ((D.sgd πL πR).pop.fp.sokR D.α) c hu
  set BL := BG (D.sgd πL πR).famL D.μy (D.sgd πL πR).pop.fp.QR (-(D.sgd πL πR).pop.fp.χR) with hBL
  set BR := BG (D.sgd πL πR).famR D.μw (D.α • (D.sgd πL πR).pop.fp.QL) (-(D.α • (D.sgd πL πR).pop.fp.χL)) with hBR
  have e1 : BL * tvd s πL + u ≤ D.δ πL πR s c u := by
    have := mul_nonneg (BG_nonneg (F := (D.sgd πL πR).famR) (μ := D.μw) (D.α • (D.sgd πL πR).pop.fp.QL)
      (-(D.α • (D.sgd πL πR).pop.fp.χL))) (tvd_nonneg c πR)
    unfold δ
    linarith
  have e2 : BR * tvd c πR + u ≤ D.δ πL πR s c u := by
    have := mul_nonneg (BG_nonneg (F := (D.sgd πL πR).famL) (μ := D.μy) (D.sgd πL πR).pop.fp.QR
      (-(D.sgd πL πR).pop.fp.χR)) (tvd_nonneg s πL)
    unfold δ
    linarith
  set NL := {y : ι → ℝ | ¬ Good (D.sgd πL πR).famL (D.μy.prod πL) (D.sgd πL πR).pop.fp.QR
    (-(D.sgd πL πR).pop.fp.χR) (BL * tvd s πL + u) fun i => (y i, s i)}
  set NR := {w : κ → ℝ | ¬ Good (D.sgd πL πR).famR (D.μw.prod πR) (D.α • (D.sgd πL πR).pop.fp.QL)
    (-(D.α • (D.sgd πL πR).pop.fp.χL)) (BR * tvd c πR + u) fun j => (w j, c j)}
  have hsub : {q : (ι → ℝ) × (κ → ℝ) | ¬ D.GoodM πL πR s c u q.1 q.2} ⊆ NL ×ˢ Set.univ ∪ Set.univ ×ˢ NR := by
    intro q hq
    by_contra hno
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or, NL, NR, Set.mem_setOf_eq,
      not_not] at hno
    exact hq ⟨good_mono hno.1 e1, good_mono hno.2 e2⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
  exact add_le_add h1 h2

/-- **`thm:sgd`(ii), order parameters, for fixed masks.** On the good event all entries of the coupled Gram matrices and
responses are within `(δ + n^{-1/2})e^K - n^{-1/2}` of the fixed point for `(πL, πR)`, where
`δ = B_L tvd_L + B_R tvd_R + u`. Take `u = d n^{-1/2}`. With `πL`, `πR` the empirical laws of the patterns, `tvd = 0`. -/
theorem rate (hM : 0 < M) {Q : Consts ι κ} (H : (D.sgd πL πR).pop.QHyps Q) (s : ι → Pat M) (c : κ → Pat M) {u : ℝ}
    (hu : 0 ≤ u) (h1 : D.δ πL πR s c u ≤ 1) {y : ι → ℝ} {w : κ → ℝ} (hG : D.GoodM πL πR s c u y w) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, ‖Mask.βC ((D.sgd πL πR).path (D.sgd πL πR).pop.fp
      (fun i => (y i, s i)) fun j => (w j, c j)).coords t‖ ≤
      (D.δ πL πR s c u + Q.s⁻¹) * Real.exp ((D.sgd πL πR).pop.Ko (D.sgd πL πR).pop.fp Q 1) - Q.s⁻¹ := by
  have h0 : 0 ≤ D.δ πL πR s c u :=
    add_nonneg (add_nonneg (mul_nonneg (BG_nonneg _ _) (tvd_nonneg _ _))
      (mul_nonneg (BG_nonneg _ _) (tvd_nonneg _ _))) hu
  exact (D.sgd πL πR).sgd_order H hM h0 h1 hG.L hG.R

end Rate

/-! ### Random masks -/

section Law

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Masks, labels and starts as row inputs. -/
def zip (q : ((ι → Pat M) × (κ → Pat M)) × ((ι → ℝ) × (κ → ℝ))) : (ι → Inp M) × (κ → Inp M) :=
  (fun i => (q.2.1 i, q.1.1 i), fun j => (q.2.2 j, q.1.2 j))

lemma measurable_zip : Measurable (zip (M := M) (ι := ι) (κ := κ)) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun i => Measurable.prodMk ?_ ?_)
    (measurable_pi_iff.2 fun j => Measurable.prodMk ?_ ?_)
  · exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  · exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  · exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)

/-- **`ass:mask`**: the law of the row inputs, for masks with joint law `N` (a Dirac mass for fixed masks). -/
noncomputable def law (N : Measure ((ι → Pat M) × (κ → Pat M))) : Measure ((ι → Inp M) × (κ → Inp M)) :=
  (N.prod ((Measure.pi fun _ : ι => D.μy).prod (Measure.pi fun _ : κ => D.μw))).map zip

instance law_prob (N : Measure ((ι → Pat M) × (κ → Pat M))) [IsProbabilityMeasure N] :
    IsProbabilityMeasure (D.law N) := by
  have := D.py
  have := D.pw
  exact (Measure.isProbabilityMeasure_map_iff measurable_zip.aemeasurable).2 inferInstance

end Law

section Limit

variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

/-- **The frequencies of the patterns converge in probability.** For fixed masks this is `π_n → π` in total
variation. -/
structure Freqs (N : ∀ n, Measure ((ι n → Pat M) × (κ n → Pat M))) : Prop where
  L : ∀ t : ℝ, 0 < t → Tendsto (fun n => N n {m | t ≤ tvd m.1 πL}) atTop (𝓝 0)
  R : ∀ t : ℝ, 0 < t → Tendsto (fun n => N n {m | t ≤ tvd m.2 πR}) atTop (𝓝 0)

/-- Averages over one side. -/
lemma avg_aux {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K] {Y : Lay K} {F : RowFam (Inp M) Y τ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {π : Measure (Pat M)} [IsProbabilityMeasure π]
    (h4 : Mom4 F μ) (hi : Integrable (g0sq F) (μ.prod π))
    {Ms Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ms n)] [∀ n, MeasurableSpace (Ω n)]
    {N : ∀ n, Measure (Ms n)} [∀ n, IsProbabilityMeasure (N n)] {B : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (B n)] {σ : ℕ → Type*} [∀ n, Fintype (σ n)] [∀ n, Nonempty (σ n)]
    (hn : Tendsto (fun n => (Fintype.card (σ n) : ℝ)) atTop atTop)
    {s : ∀ n, Ms n → σ n → Pat M} (hs : ∀ n, Measurable (s n))
    {y : ∀ n, Ω n → σ n → ℝ} (hy : ∀ n, MeasurePreserving (y n) (B n) (Measure.pi fun _ : σ n => μ))
    (hN : ∀ t : ℝ, 0 < t → Tendsto (fun n => N n {m | t ≤ tvd (s n m) π}) atTop (𝓝 0))
    {f : Inp M → ℝ} (hf : Test F f) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => ((N n).prod (B n)) {q | t ≤ |dev (μ.prod π) f fun i => (y n q.2 i, s n q.1 i)|})
      atTop (𝓝 0) := by
  set b := Bf μ f + 1 with hb
  have hb0 : 0 < b := by have := Bf_nonneg μ f; linarith
  have h1 : Tendsto (fun n => ENNReal.ofReal (Vf μ f / (Fintype.card (σ n) * (t / 2) ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop (hn.atTop_mul_const (by positivity)))
  have h2 := (hN (t / 2 / b) (by positivity)).add h1
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) fun n => ?_
  have hm : MeasurableSet {q : Ms n × Ω n | t ≤ |dev (μ.prod π) f fun i => (y n q.2 i, s n q.1 i)|} := by
    refine measurableSet_le measurable_const (Measurable.abs (Measurable.sub ?_ measurable_const))
    refine (Finset.measurable_sum _ fun i _ => hf.cont.measurable.comp ?_).const_mul _
    exact ((measurable_pi_apply i).comp ((hy n).measurable.comp measurable_snd)).prodMk
      ((measurable_pi_apply i).comp ((hs n).comp measurable_fst))
  have h := prod_le_of_sections (N n) (B n) hm {m | t / 2 / b ≤ tvd (s n m) π}ᶜ
    (ε := ENNReal.ofReal (Vf μ f / (Fintype.card (σ n) * (t / 2) ^ 2))) fun m hm' => ?_
  · rwa [compl_compl] at h
  · simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hm'
    refine le_trans ?_ (dev_masks h4 hi hf (s n m) (half_pos ht))
    refine le_trans (measure_mono fun ω hω => ?_) ((Measure.le_map_apply (μ := B n) (hy n).measurable.aemeasurable
      {y' | Bf μ f * tvd (s n m) π + t / 2 ≤ |dev (μ.prod π) f fun i => (y' i, s n m i)|}).trans (le_of_eq ?_))
    · have hω' : t ≤ |dev (μ.prod π) f fun i => (y n ω i, s n m i)| := hω
      have h3 : Bf μ f * tvd (s n m) π ≤ t / 2 := by
        have h4 := tvd_nonneg (s n m) π
        calc _ ≤ b * tvd (s n m) π := mul_le_mul_of_nonneg_right (by rw [hb]; linarith) h4
          _ ≤ b * (t / 2 / b) := mul_le_mul_of_nonneg_left hm'.le hb0.le
          _ = t / 2 := by field_simp
      show _ ≤ |dev (μ.prod π) f fun i => (y n ω i, s n m i)|
      linarith
    · rw [(hy n).map_eq]

variable {D πL πR}
variable {N : ∀ n, Measure ((ι n → Pat M) × (κ n → Pat M))} [∀ n, IsProbabilityMeasure (N n)]

/-- **If the frequencies converge, the row averages do.** -/
theorem inputs (Z : SGDPop.Grow D.α ι κ) (hN : Freqs πL πR N) :
    (D.sgd πL πR).pop.Inputs fun n => D.law (N n) := by
  have := D.py
  have := D.pw
  have hp : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) atTop atTop := by
    have h := Z.hn.const_mul_atTop (inv_pos.2 Z.hα)
    refine h.congr fun n => ?_
    rw [Z.hnp n]
    have := Z.hα
    field_simp
  refine ⟨fun f hf t ht => ?_, fun f hf t ht => ?_⟩
  · have h := avg_aux (D.momL πL πR) (D.sgd πL πR).pop.iL (N := N)
      (B := fun n => (Measure.pi fun _ : ι n => D.μy).prod (Measure.pi fun _ : κ n => D.μw)) Z.hn
      (s := fun n m => m.1) (fun n => measurable_fst) (y := fun n q => q.1)
      (fun n => measurePreserving_fst) hN.L hf ht
    refine h.congr fun n => ?_
    have hm : MeasurableSet {w : (ι n → Inp M) × (κ n → Inp M) | t ≤ |dev (D.μy.prod πL) f w.1|} := by
      refine measurableSet_le measurable_const (Measurable.abs (Measurable.sub ?_ measurable_const))
      exact (Finset.measurable_sum _ fun i _ => hf.cont.measurable.comp
        ((measurable_pi_apply i).comp measurable_fst)).const_mul _
    exact (Measure.map_apply measurable_zip hm).symm
  · have h := avg_aux (D.momR πL πR) (D.sgd πL πR).pop.iR (N := N)
      (B := fun n => (Measure.pi fun _ : ι n => D.μy).prod (Measure.pi fun _ : κ n => D.μw)) hp
      (s := fun n m => m.2) (fun n => measurable_snd) (y := fun n q => q.2)
      (fun n => measurePreserving_snd) hN.R hf ht
    refine h.congr fun n => ?_
    have hm : MeasurableSet {w : (ι n → Inp M) × (κ n → Inp M) | t ≤ |dev (D.μw.prod πR) f w.2|} := by
      refine measurableSet_le measurable_const (Measurable.abs (Measurable.sub ?_ measurable_const))
      exact (Finset.measurable_sum _ fun i _ => hf.cont.measurable.comp
        ((measurable_pi_apply i).comp measurable_snd)).const_mul _
    exact (Measure.map_apply measurable_zip hm).symm

/-- The law of the masks is invariant under permutations of the features. -/
def ExchC (N : ∀ n, Measure ((ι n → Pat M) × (κ n → Pat M))) : Prop :=
  ∀ n (ρ : Equiv.Perm (κ n)), MeasurePreserving
    (fun m : (ι n → Pat M) × (κ n → Pat M) => (m.1, m.2 ∘ ρ)) (N n) (N n)

lemma invR (hN : ExchC N) : PopProb.InvR fun n => D.law (N n) := fun n ρ => by
  have := D.py
  have := D.pw
  have h := (hN n ρ).prod ((MeasurePreserving.id (Measure.pi fun _ : ι n => D.μy)).prod (mp_comp_perm D.μw ρ))
  have hm : Measurable fun w : (ι n → Inp M) × (κ n → Inp M) => (w.1, w.2 ∘ ρ) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun j => (measurable_pi_apply (ρ j)).comp measurable_snd)
  refine ⟨hm, ?_⟩
  show (Measure.map zip _).map _ = Measure.map zip _
  rw [Measure.map_map hm measurable_zip]
  conv_rhs => rw [← h.map_eq]
  rw [Measure.map_map measurable_zip h.measurable]
  rfl

/-- **`thm:sgd`(iii): the empirical law of `(c_j, w_{0,j}, …, w_{M,j})` converges to the DMFT law for `(πL, πR)`.** -/
theorem masks_weak (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) (hN : Freqs πL πR N) :
    (∀ (f : EuclideanSpace ℝ (SGDPop.TI M) → ℝ) (B : ℝ), Measurable f → (∀ x, |f x| ≤ B) →
      (∀ᵐ x ∂(D.sgd πL πR).dmft, ContinuousAt f x) →
      W2.ConvP (fun n => SGDPop.Ps (ι n) (κ n) (D.law (N n)))
        (fun n ω => empM fun j : κ n => (D.sgd πL πR).trv ω j) (D.sgd πL πR).dmft f) ∧
    (∀ (f : EuclideanSpace ℝ (SGDPop.TI M) → ℝ) (C : ℝ), Continuous f → 0 ≤ C → (∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) →
      W2.ConvP (fun n => SGDPop.Ps (ι n) (κ n) (D.law (N n)))
        (fun n ω => empM fun j : κ n => (D.sgd πL πR).trv ω j) (D.sgd πL πR).dmft f) :=
  SGDPop.traj_weak (D := D.sgd πL πR) Z hM (inputs Z hN)

/-- **`thm:sgd`(iii), in `W₂`.** -/
theorem masks_w2 (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) (hN : Freqs πL πR N) : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => SGDPop.Ps (ι n) (κ n) (D.law (N n))
      {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM fun j : κ n => (D.sgd πL πR).trv ω j) (D.sgd πL πR).dmft})
      atTop (𝓝 0) :=
  SGDPop.traj_w2 (D := D.sgd πL πR) Z hM (inputs Z hN)

/-- **`thm:sgd`: propagation of chaos**, if the masks are exchangeable over the features. -/
theorem masks_chaos (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) (hN : Freqs πL πR N) (hE : ExchC N) {m : ℕ}
    (e : ∀ n, Fin m → κ n) (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => W2.tupPM (SGDPop.Ps (ι n) (κ n) (D.law (N n)))
      (fun ω j => (D.sgd πL πR).trv ω (e n j))) atTop (𝓝 (W2.piPM (D.sgd πL πR).dmft m)) :=
  SGDPop.traj_chaos (D := D.sgd πL πR) Z hM (inputs Z hN) (invR hE) e he

end Limit

end MaskPop

/-! ### I.i.d. patterns -/

section Iid

variable (π : Measure (Pat M)) [IsProbabilityMeasure π]

/-- **For i.i.d. patterns `E tvd ≤ (2^M/n)^{1/2}`**, that is, `E‖π_n - π‖_TV ≤ 2^{M/2}/(2√n)`. -/
theorem tvd_iid {σ : Type*} [Fintype σ] [Nonempty σ] :
    ∫ s : σ → Pat M, tvd s π ∂(Measure.pi fun _ : σ => π) ≤ Real.sqrt (2 ^ M / Fintype.card σ) := by
  set μ := Measure.pi fun _ : σ => π
  have hn : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have mp : ∀ i, MeasurePreserving (Function.eval i) μ π := fun i => measurePreserving_eval _ i
  set Z : Pat M → Pat M → ℝ := fun q x => if x = q then 1 else 0 with hZ
  have hL : ∀ q, MemLp (Z q) 2 π := fun q => MemLp.of_discrete
  have hX : ∀ q i, MemLp (fun s : σ → Pat M => Z q (s i)) 2 μ := fun q i => (hL q).comp_measurePreserving (mp i)
  have hF : ∀ q, MemLp (fun s : σ → Pat M => freq s q) 2 μ := fun q =>
    (memLp_finsetSum univ fun i _ => hX q i).const_mul _
  have hEZ : ∀ q, ∫ x, Z q x ∂π = π.real {q} := fun q => by
    rw [integral_fintype Integrable.of_finite]
    simp [hZ]
  have hmean : ∀ q, ∫ s, freq s q ∂μ = π.real {q} := fun q => by
    have e : ∀ i, ∫ s, Z q (s i) ∂μ = π.real {q} := fun i => by
      have h := integral_map (μ := μ) (mp i).measurable.aemeasurable (f := Z q)
        (by rw [(mp i).map_eq]; exact (hL q).aestronglyMeasurable)
      rw [(mp i).map_eq, hEZ] at h
      exact h.symm
    show ∫ s, (Fintype.card σ : ℝ)⁻¹ * ∑ i, Z q (s i) ∂μ = _
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hX q i).integrable one_le_two]
    simp only [e, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have hvar : ∀ q, variance (fun s : σ → Pat M => freq s q) μ ≤ π.real {q} / Fintype.card σ := fun q => by
    have hind : iIndepFun (fun i (s : σ → Pat M) => Z q (s i)) μ :=
      iIndepFun_pi (X := fun _ => Z q) fun _ => (hL q).aestronglyMeasurable.aemeasurable
    show variance (fun s : σ → Pat M => (Fintype.card σ : ℝ)⁻¹ * ∑ i, Z q (s i)) μ ≤ _
    rw [variance_const_mul]
    have e : (fun s : σ → Pat M => ∑ i, Z q (s i)) = ∑ i, fun s : σ → Pat M => Z q (s i) := by
      ext s; simp [Finset.sum_apply]
    rw [e, IndepFun.variance_sum (fun i _ => hX q i) (fun i _ j _ hij => hind.indepFun hij)]
    simp_rw [fun i => (mp i).variance_fun_comp (f := Z q) (hL q).aestronglyMeasurable.aemeasurable]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    have hv : variance (Z q) π ≤ π.real {q} := by
      refine (variance_le_expectation_sq (hL q).aestronglyMeasurable).trans (le_of_eq ?_)
      rw [← hEZ q]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hZ, Pi.pow_apply]
      split_ifs <;> norm_num
    calc _ = variance (Z q) π / Fintype.card σ := by field_simp
      _ ≤ _ := by gcongr
  have habs : ∀ q, ∫ s, |freq s q - π.real {q}| ∂μ ≤ Real.sqrt (π.real {q} / Fintype.card σ) := fun q => by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (hvar q))
    have hd : MemLp (fun s : σ → Pat M => |freq s q - π.real {q}|) 2 μ := ((hF q).sub (memLp_const _)).abs
    have h0 := variance_nonneg (fun s : σ → Pat M => |freq s q - π.real {q}|) μ
    rw [variance_eq_sub hd] at h0
    rw [variance_eq_integral (hF q).aestronglyMeasurable.aemeasurable, hmean]
    have e : ∫ s, (fun s : σ → Pat M => |freq s q - π.real {q}|) s ^ 2 ∂μ =
      ∫ s, (freq s q - π.real {q}) ^ 2 ∂μ := integral_congr_ae (ae_of_all _ fun s => sq_abs _)
    have e' : ∫ s, ((fun s : σ → Pat M => |freq s q - π.real {q}|) ^ 2) s ∂μ =
      ∫ s, (freq s q - π.real {q}) ^ 2 ∂μ := e
    rw [e'] at h0
    linarith
  have hint : ∀ q, Integrable (fun s : σ → Pat M => |freq s q - π.real {q}|) μ := fun q =>
    (((hF q).sub (memLp_const _)).integrable one_le_two).abs
  unfold tvd
  rw [integral_finsetSum _ fun q _ => hint q]
  refine (sum_le_sum fun q _ => habs q).trans ?_
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Pat M)))
    (f := fun q => Real.sqrt (π.real {q} / Fintype.card σ))
  refine hcs.trans (le_of_eq ?_)
  have h1 : ∑ q : Pat M, π.real {q} = 1 := by simp
  have h2 : ∀ q : Pat M, Real.sqrt (π.real {q} / Fintype.card σ) ^ 2 = π.real {q} / Fintype.card σ := fun q =>
    Real.sq_sqrt (by positivity)
  simp_rw [h2]
  rw [← sum_div, h1, card_univ]
  simp
  ring

/-- So the frequencies converge in probability. -/
theorem tvd_iid_tendsto {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {R : ∀ n, Measure (Ω n)}
    {σ : ℕ → Type*} [∀ n, Fintype (σ n)] [∀ n, Nonempty (σ n)]
    (hn : Tendsto (fun n => (Fintype.card (σ n) : ℝ)) atTop atTop) {s : ∀ n, Ω n → σ n → Pat M}
    (hs : ∀ n, MeasurePreserving (s n) (R n) (Measure.pi fun _ : σ n => π)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => R n {w | t ≤ tvd (s n w) π}) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => ENNReal.ofReal (Real.sqrt (2 ^ M / Fintype.card (σ n)) / t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.sqrt (2 ^ M / Fintype.card (σ n)) / t) atTop (𝓝 (Real.sqrt 0 / t)) :=
      ((Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop hn)).div_const t
    rw [Real.sqrt_zero, zero_div] at h1
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le) fun n => ?_
  have h1 := Measure.le_map_apply (μ := R n) (hs n).measurable.aemeasurable {s' : σ n → Pat M | t ≤ tvd s' π}
  rw [(hs n).map_eq] at h1
  refine h1.trans ?_
  have h2 := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi fun _ : σ n => π)
    (f := fun s' : σ n → Pat M => tvd s' π) (ae_of_all _ fun s' => tvd_nonneg s' π) Integrable.of_finite t
  have h3 := h2.trans (tvd_iid π (σ := σ n))
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ ht, mul_comm]
  exact h3

end Iid

end FrozenCGMT.MSR
