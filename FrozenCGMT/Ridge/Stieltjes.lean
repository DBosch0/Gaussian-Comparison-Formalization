/-
**Stieltjes transforms of probability measures on `[0, ∞)`**, `S_ν(x) = ∫ (λ + x)⁻¹ dν(λ)` for `x > 0`.

* `stieltjes_ext`: `S_μ = S_ν` on `(0, ∞)` implies `μ = ν` (partial fractions and Stone–Weierstrass).
* `isCompact_mom`: measures with `∫ λ dν ≤ C` have compact closure (Prokhorov).
* `stieltjes_exists`: if every finite set of conditions `|S_ν(x) − m(x)| ≤ δ` is met by some `ν` with `∫ λ dν ≤ C`,
  then `m` is the Stieltjes transform of a probability measure.
* `stieltjes_close`: if `S_μ = m`, then for every bounded continuous `f` and `ε > 0` finitely many such conditions
  imply `|∫ f dν − ∫ f dμ| < ε`. This is the deterministic form of "convergence of Stieltjes transforms implies weak
  convergence", and it applies to random measures without any measurability.
-/
import Mathlib

open MeasureTheory Filter Topology Set BoundedContinuousFunction
open scoped NNReal ENNReal

set_option linter.unusedVariables false

namespace FrozenCGMT.Stieltjes

/-- `λ ↦ (λ + x)⁻¹`. -/
noncomputable def res (x : ℝ) (l : ℝ≥0) : ℝ := ((l : ℝ) + x)⁻¹

lemma res_pos {x : ℝ} (hx : 0 < x) (l : ℝ≥0) : 0 < res x l := by
  unfold res; have := l.2; positivity

lemma res_le {x : ℝ} (hx : 0 < x) (l : ℝ≥0) : res x l ≤ x⁻¹ :=
  inv_anti₀ hx (le_add_of_nonneg_left l.2)

lemma continuous_res {x : ℝ} (hx : 0 < x) : Continuous (res x) :=
  (NNReal.continuous_coe.add continuous_const).inv₀ fun l => (add_pos_of_nonneg_of_pos l.2 hx).ne'

/-- The resolvent function as a bounded continuous function. -/
noncomputable def resB (x : ℝ) (hx : 0 < x) : ℝ≥0 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (res x) (continuous_res hx) x⁻¹ fun l => by
    rw [Real.norm_eq_abs, abs_of_pos (res_pos hx l)]; exact res_le hx l

@[simp] lemma resB_apply {x : ℝ} (hx : 0 < x) (l : ℝ≥0) : resB x hx l = res x l := rfl

/-- The Stieltjes transform. -/
noncomputable def S (ν : Measure ℝ≥0) (x : ℝ) : ℝ := ∫ l, res x l ∂ν

/-- Products of resolvent functions. -/
noncomputable def pr (t : List ℝ) (l : ℝ≥0) : ℝ := (t.map fun x => res x l).prod

lemma pr_cons (x : ℝ) (t : List ℝ) (l : ℝ≥0) : pr (x :: t) l = res x l * pr t l := by simp [pr]

lemma pr_nonneg {t : List ℝ} (ht : ∀ x ∈ t, 0 < x) (l : ℝ≥0) : 0 ≤ pr t l := by
  induction t with
  | nil => simp [pr]
  | cons x t ih =>
    rw [pr_cons]
    exact mul_nonneg (res_pos (ht x (by simp)) l).le (ih fun y hy => ht y (by simp [hy]))

lemma pr_bdd {t : List ℝ} (ht : ∀ x ∈ t, 0 < x) : Continuous (pr t) ∧ ∃ C, 0 ≤ C ∧ ∀ l, pr t l ≤ C := by
  induction t with
  | nil => exact ⟨(continuous_const : Continuous fun _ : ℝ≥0 => (1:ℝ)), 1, zero_le_one,
      fun l => by simp [pr]⟩
  | cons x t ih =>
    obtain ⟨h1, C, hC, h2⟩ := ih fun y hy => ht y (by simp [hy])
    have hx : 0 < x := ht x (by simp)
    have e : pr (x :: t) = fun l => res x l * pr t l := funext fun l => pr_cons x t l
    refine ⟨by rw [e]; exact (continuous_res hx).mul h1, x⁻¹ * C, by positivity, fun l => ?_⟩
    rw [pr_cons]
    exact mul_le_mul (res_le hx l) (h2 l) (pr_nonneg (fun y hy => ht y (by simp [hy])) l) (by positivity)

lemma integrable_pr (ν : Measure ℝ≥0) [IsFiniteMeasure ν] {t : List ℝ} (ht : ∀ x ∈ t, 0 < x) :
    Integrable (pr t) ν := by
  obtain ⟨h1, C, -, h2⟩ := pr_bdd ht
  exact Integrable.mono' (integrable_const C) h1.aestronglyMeasurable
    (Eventually.of_forall fun l => by rw [Real.norm_eq_abs, abs_of_nonneg (pr_nonneg ht l)]; exact h2 l)

/-- Partial fractions. -/
lemma pr_split {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (t : List ℝ) (l : ℝ≥0) :
    pr (x :: y :: t) l = (y - x)⁻¹ * (pr (x :: t) l - pr (y :: t) l) := by
  have h1 : (l : ℝ) + x ≠ 0 := by have := l.2; positivity
  have h2 : (l : ℝ) + y ≠ 0 := by have := l.2; positivity
  have h3 : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  simp only [pr_cons, res]
  field_simp
  ring

/-- Equal Stieltjes transforms integrate all products of resolvent functions equally. -/
lemma integral_pr {μ ν : Measure ℝ≥0} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x, 0 < x → S μ x = S ν x) (n : ℕ) :
    ∀ t : List ℝ, (∀ x ∈ t, 0 < x) → t.length = n → ∫ l, pr t l ∂μ = ∫ l, pr t l ∂ν := by
  induction n with
  | zero =>
    intro t _ hl
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simp [pr]
  | succ n ih =>
    intro t ht hl
    match t, ht, hl with
    | [x], ht, _ =>
      have := h x (ht x (by simp))
      simpa [pr, S] using this
    | x :: y :: t, ht, hl =>
      have hx : 0 < x := ht x (by simp)
      have hy : 0 < y := ht y (by simp)
      have htt : ∀ z ∈ t, 0 < z := fun z hz => ht z (by simp [hz])
      have hc : ∀ z, 0 < z → ∀ w ∈ z :: t, 0 < w := fun z hz w hw => by
        rcases List.mem_cons.1 hw with rfl | hw
        exacts [hz, htt w hw]
      have hlen : ∀ z : ℝ, (z :: t).length = n := fun z => by simpa using hl
      -- distinct nodes
      have key : ∀ z, 0 < z → z ≠ y → ∫ l, pr (z :: y :: t) l ∂μ = ∫ l, pr (z :: y :: t) l ∂ν := by
        intro z hz hzy
        simp_rw [pr_split hz hy hzy]
        rw [integral_const_mul, integral_const_mul,
          integral_sub (integrable_pr μ (hc z hz)) (integrable_pr μ (hc y hy)),
          integral_sub (integrable_pr ν (hc z hz)) (integrable_pr ν (hc y hy)),
          ih _ (hc z hz) (hlen z), ih _ (hc y hy) (hlen y)]
      by_cases hxy : x = y
      · subst hxy
        -- approximate by distinct nodes
        set z : ℕ → ℝ := fun k => x + 1 / ((k : ℝ) + 1)
        have hzx : ∀ k, x < z k := fun k => lt_add_of_pos_right _ (by positivity)
        have hz0 : ∀ k, 0 < z k := fun k => hx.trans (hzx k)
        have hzl : Tendsto z atTop (𝓝 x) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add x
          rwa [add_zero] at this
        have hyt : ∀ w ∈ x :: t, 0 < w := hc x hx
        have hlim : ∀ (P : Measure ℝ≥0) [IsProbabilityMeasure P],
            Tendsto (fun k => ∫ l, pr (z k :: x :: t) l ∂P) atTop (𝓝 (∫ l, pr (x :: x :: t) l ∂P)) := by
          intro P _
          refine tendsto_integral_of_dominated_convergence (fun l => pr (x :: x :: t) l) (fun k => ?_)
            (integrable_pr P ht) (fun k => Eventually.of_forall fun l => ?_) (Eventually.of_forall fun l => ?_)
          · refine (pr_bdd fun w hw => ?_).1.aestronglyMeasurable
            rcases List.mem_cons.1 hw with rfl | hw
            exacts [hz0 k, hyt w hw]
          · rw [pr_cons, pr_cons x (x :: t), Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (res_pos (hz0 k) l).le (pr_nonneg hyt l))]
            refine mul_le_mul_of_nonneg_right ?_ (pr_nonneg hyt l)
            exact inv_anti₀ (by have := l.2; positivity) (by linarith [hzx k])
          · simp_rw [pr_cons _ (x :: t)]
            refine Tendsto.mul_const _ ?_
            exact (hzl.const_add (l : ℝ)).inv₀ (by have := l.2; positivity)
        refine tendsto_nhds_unique (hlim μ) ?_
        refine (hlim ν).congr fun k => ?_
        exact (key (z k) (hz0 k) (hzx k).ne').symm
      · exact key x hx hxy

/-- The algebra generated by the resolvent functions. -/
noncomputable def alg : StarSubalgebra ℝ (ℝ≥0 →ᵇ ℝ) where
  toSubalgebra := Algebra.adjoin ℝ {f | ∃ x, ∃ hx : 0 < x, f = resB x hx}
  star_mem' := fun {a} ha => by
    have : star a = a := by ext l; simp
    rw [this]; exact ha

lemma list_prod (L : List (ℝ≥0 →ᵇ ℝ)) (hL : ∀ f ∈ L, ∃ x, ∃ hx : 0 < x, f = resB x hx) :
    ∃ t : List ℝ, (∀ x ∈ t, 0 < x) ∧ ∀ l, L.prod l = pr t l := by
  induction L with
  | nil => exact ⟨[], by simp, fun l => by simp [pr]⟩
  | cons f L ih =>
    obtain ⟨t, ht, h⟩ := ih fun g hg => hL g (by simp [hg])
    obtain ⟨x, hx, rfl⟩ := hL f (by simp)
    refine ⟨x :: t, fun y hy => ?_, fun l => ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [hx, ht y hy]
    · rw [List.prod_cons, mul_apply, h, pr_cons]; rfl

/-- **The Stieltjes transform determines the measure.** -/
theorem stieltjes_ext {μ ν : Measure ℝ≥0} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x, 0 < x → S μ x = S ν x) : μ = ν := by
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ) (A := alg) ?_ ?_
  · intro a b hab
    refine ⟨fun l => res 1 l, ⟨(resB 1 one_pos).toContinuousMap, ?_, rfl⟩, ?_⟩
    · exact ⟨resB 1 one_pos, Algebra.subset_adjoin ⟨1, one_pos, rfl⟩, rfl⟩
    · intro h'
      refine hab (NNReal.coe_injective ?_)
      have := inv_injective h'
      linarith
  · intro g hg
    have hg' : g ∈ Submodule.span ℝ
        (Submonoid.closure {f : ℝ≥0 →ᵇ ℝ | ∃ x, ∃ hx : 0 < x, f = resB x hx} : Set (ℝ≥0 →ᵇ ℝ)) := by
      rw [← Algebra.adjoin_eq_span]; exact hg
    induction hg' using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨L, hL, rfl⟩ := Submonoid.exists_list_of_mem_closure hf
      obtain ⟨t, ht, e⟩ := list_prod L hL
      simp_rw [e]
      exact integral_pr h _ t ht rfl
    | zero => simp
    | add f f' hf hf' ih ih' =>
      have i1 := ih (by rw [← Algebra.adjoin_eq_span] at hf; exact hf)
      have i2 := ih' (by rw [← Algebra.adjoin_eq_span] at hf'; exact hf')
      simp only [add_apply]
      rw [integral_add (f.integrable μ) (f'.integrable μ), integral_add (f.integrable ν) (f'.integrable ν), i1, i2]
    | smul c f hf ih =>
      have i1 := ih (by rw [← Algebra.adjoin_eq_span] at hf; exact hf)
      simp only [smul_apply]
      rw [integral_smul, integral_smul, i1]

/-! ### Compactness -/

/-- Probability measures with first moment at most `C`. -/
def mom (C : ℝ≥0) : Set (ProbabilityMeasure ℝ≥0) := {ν | ∫⁻ l, (l : ℝ≥0∞) ∂(ν : Measure ℝ≥0) ≤ C}

/-- **Measures with bounded first moment are tight**, so they have compact closure (Prokhorov). -/
theorem isCompact_mom (C : ℝ≥0) : IsCompact (closure (mom C)) := by
  refine isCompact_closure_of_isTightMeasureSet ?_
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε' : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun _ _ => hε' ▸ le_top⟩
  set R : ℝ≥0 := C / ε.toNNReal + 1
  have he : 0 < ε.toNNReal := ENNReal.toNNReal_pos hε.ne' hε'
  refine ⟨Icc 0 R, isCompact_Icc, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  have hR : (0 : ℝ≥0) < R := by positivity
  have hsub : (Icc (0:ℝ≥0) R)ᶜ ⊆ {l | (R : ℝ≥0∞) ≤ (l : ℝ≥0∞)} := fun l hl => by
    simp only [mem_compl_iff, mem_Icc, zero_le, true_and, not_le] at hl
    exact ENNReal.coe_le_coe.2 hl.le
  refine (measure_mono hsub).trans ?_
  have hm := meas_ge_le_lintegral_div (μ := (ν : Measure ℝ≥0)) (f := fun l : ℝ≥0 => (l : ℝ≥0∞))
    measurable_coe_nnreal_ennreal.aemeasurable (ε := (R : ℝ≥0∞)) (by simpa using hR.ne') ENNReal.coe_ne_top
  refine hm.trans ((ENNReal.div_le_div_right hν _).trans ?_)
  rw [← ENNReal.coe_div hR.ne', ← ENNReal.coe_toNNReal hε']
  refine ENNReal.coe_le_coe.2 ?_
  rw [div_le_iff₀ hR]
  have : ε.toNNReal * R = C + ε.toNNReal := by
    simp only [R]; rw [mul_add, mul_div_cancel₀ _ he.ne', mul_one]
  rw [this]; exact le_self_add

lemma continuous_int (f : ℝ≥0 →ᵇ ℝ) :
    Continuous fun ν : ProbabilityMeasure ℝ≥0 => ∫ l, f l ∂(ν : Measure ℝ≥0) :=
  continuous_iff_continuousAt.2 fun ν =>
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (tendsto_id (x := 𝓝 ν))) f

/-- The condition `|S_ν(x) − m(x)| ≤ δ`, for `x, δ > 0`. -/
def cond (m : ℝ → ℝ) (i : {x : ℝ // 0 < x} × {δ : ℝ // 0 < δ}) : Set (ProbabilityMeasure ℝ≥0) :=
  {ν | |S (ν : Measure ℝ≥0) i.1 - m i.1| ≤ i.2}

lemma isClosed_cond (m : ℝ → ℝ) (i) : IsClosed (cond m i) :=
  isClosed_le ((continuous_int (resB i.1 i.1.2)).sub continuous_const).abs continuous_const

lemma eq_of_cond {m : ℝ → ℝ} {ν : ProbabilityMeasure ℝ≥0} (h : ∀ i, ν ∈ cond m i) {x : ℝ} (hx : 0 < x) :
    S (ν : Measure ℝ≥0) x = m x := by
  by_contra hne
  have hp : 0 < |S (ν : Measure ℝ≥0) x - m x| := abs_pos.2 (sub_ne_zero.2 hne)
  have := h (⟨x, hx⟩, ⟨_, half_pos hp⟩)
  simp only [cond, mem_ofPred_eq] at this
  linarith

/-- **Existence**: approximate solutions with bounded first moment give a measure with Stieltjes transform `m`. -/
theorem stieltjes_exists (C : ℝ≥0) (m : ℝ → ℝ)
    (h : ∀ F : Finset ({x : ℝ // 0 < x} × {δ : ℝ // 0 < δ}), ∃ ν ∈ mom C, ∀ i ∈ F, ν ∈ cond m i) :
    ∃ μ : ProbabilityMeasure ℝ≥0, ∀ x, 0 < x → S (μ : Measure ℝ≥0) x = m x := by
  obtain ⟨μ, -, hμ⟩ := (isCompact_mom C).inter_iInter_nonempty (cond m) (isClosed_cond m) fun F => by
    obtain ⟨ν, h1, h2⟩ := h F
    exact ⟨ν, subset_closure h1, mem_iInter₂.2 h2⟩
  exact ⟨μ, fun x hx => eq_of_cond (fun i => mem_iInter.1 hμ i) hx⟩

/-- **Stability**: finitely many conditions on the Stieltjes transform control `∫ f dν`. -/
theorem stieltjes_close (C : ℝ≥0) {μ : ProbabilityMeasure ℝ≥0} (f : ℝ≥0 →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ({x : ℝ // 0 < x} × {δ : ℝ // 0 < δ}), ∀ ν ∈ mom C,
      (∀ i ∈ F, ν ∈ cond (S (μ : Measure ℝ≥0)) i) →
        |∫ l, f l ∂(ν : Measure ℝ≥0) - ∫ l, f l ∂(μ : Measure ℝ≥0)| < ε := by
  set far : Set (ProbabilityMeasure ℝ≥0) :=
    {ν | ε ≤ |∫ l, f l ∂(ν : Measure ℝ≥0) - ∫ l, f l ∂(μ : Measure ℝ≥0)|}
  have hfar : IsClosed far := isClosed_le continuous_const ((continuous_int f).sub continuous_const).abs
  have hc : IsCompact (closure (mom C) ∩ far) := (isCompact_mom C).inter_right hfar
  by_contra hcon
  push Not at hcon
  obtain ⟨ν, hν, hν2⟩ := hc.inter_iInter_nonempty (cond (S (μ : Measure ℝ≥0))) (isClosed_cond _) fun F => by
    obtain ⟨ν, h1, h2, h3⟩ := hcon F
    exact ⟨ν, ⟨subset_closure h1, h3⟩, mem_iInter₂.2 h2⟩
  have : (ν : Measure ℝ≥0) = μ := stieltjes_ext fun x hx => eq_of_cond (fun i => mem_iInter.1 hν2 i) hx
  have hf : ε ≤ |∫ l, f l ∂(ν : Measure ℝ≥0) - ∫ l, f l ∂(μ : Measure ℝ≥0)| := hν.2
  rw [this, sub_self, abs_zero] at hf
  linarith

end FrozenCGMT.Stieltjes
