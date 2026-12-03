/-
**`cor:chaos` with dependence on the row inputs, with growth, and jointly for `L`- and `R`-rows.**

* Test functions of `((ξ_{e_1}, ℓ_{e_1}), …, (ξ_{e_m}, ℓ_{e_m}))`: the pairs `(ξ_i, ℓ_i(x₁))` are exchangeable, and their
  empirical law converges (`seq_joint_weak`), so Lévy's theorem applies on the Euclidean space `Ξ × ℝ^k`
  (`seq_chaosJ_weak`, `seq_chaosJ_aecont`; `R`-rows: `seq_chaosJR_weak`, `seq_chaosJR_aecont`).
-/
import FrozenCGMT.W2.Chaos2
import FrozenCGMT.W2.JointW2R
import FrozenCGMT.W2.RatesIID2

open MeasureTheory Filter Topology Finset WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 512

namespace FrozenCGMT.W2

/-! ### Weak convergence with bounded second moments: test functions of subquadratic growth -/

section Growth

lemma clamp_err {R : ℝ} (hR : 0 ≤ R) (y : ℝ) : |y - max (-R) (min R y)| ≤ max 0 (|y| - R) := by
  by_cases h1 : R ≤ y
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith : 0 ≤ y - R),
      abs_of_nonneg (by linarith : 0 ≤ y)]
    exact le_max_right _ _
  · have h1' : y < R := not_le.1 h1
    rw [min_eq_right h1'.le]
    by_cases h2 : -R ≤ y
    · rw [max_eq_right h2, sub_self, abs_zero]; exact le_max_left _ _
    · have h2' : y < -R := not_le.1 h2
      rw [max_eq_left h2'.le, abs_of_neg (by linarith : y - -R < 0), abs_of_neg (by linarith : y < 0)]
      exact le_trans (le_of_eq (by ring)) (le_max_right _ _)

lemma abs_clamp_le {R : ℝ} (hR : 0 ≤ R) (y : ℝ) : |max (-R) (min R y)| ≤ R := by
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

/-- **Subquadratic growth from a power bound**: `|Φ(x)| ≤ C(1 + ‖x‖^q)` with `0 ≤ q < 2` gives, for every `ε > 0`,
`|Φ(x)| ≤ C_ε + ε‖x‖²`. -/
lemma subquad_of_rpow {E : Type*} [NormedAddCommGroup E] {Φ : E → ℝ} {q C : ℝ} (hq0 : 0 ≤ q) (hq : q < 2)
    (hC : 0 ≤ C) (hΦ : ∀ x, |Φ x| ≤ C * (1 + ‖x‖ ^ q)) :
    ∀ ε > 0, ∃ C', ∀ x, |Φ x| ≤ C' + ε * ‖x‖ ^ 2 := by
  intro ε hε
  set R : ℝ := (C / ε + 1) ^ (1 / (2 - q))
  have h2q : 0 < 2 - q := by linarith
  have hb : 1 ≤ C / ε + 1 := by have := div_nonneg hC hε.le; linarith
  have hR1 : 1 ≤ R := Real.one_le_rpow hb (by positivity)
  have hR0 : 0 < R := by linarith
  have hRp : R ^ (2 - q) = C / ε + 1 := by
    simp only [R]; rw [← Real.rpow_mul (by linarith), one_div_mul_cancel h2q.ne', Real.rpow_one]
  -- `C R^{q-2} ≤ ε`
  have hRneg : R ^ (q - 2) = (R ^ (2 - q))⁻¹ := by
    rw [← Real.rpow_neg hR0.le]; ring_nf
  have hCR : C * R ^ (q - 2) ≤ ε := by
    rw [hRneg, hRp, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : C = ε * (C / ε) := by field_simp
    nlinarith
  refine ⟨C * (1 + R ^ q), fun x => ?_⟩
  set t := ‖x‖
  have ht := norm_nonneg x
  have key : t ^ q ≤ R ^ q + R ^ (q - 2) * t ^ 2 := by
    by_cases htR : t ≤ R
    · have := Real.rpow_le_rpow ht htR hq0
      have : 0 ≤ R ^ (q - 2) * t ^ 2 := by positivity
      linarith
    · have htR' : R < t := not_le.1 htR
      have ht0 : 0 < t := by linarith
      have e : t ^ q = t ^ (q - 2) * t ^ 2 := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]; norm_num
      have h1 : t ^ (q - 2) ≤ R ^ (q - 2) := Real.rpow_le_rpow_of_nonpos hR0 htR'.le (by linarith)
      have : 0 ≤ R ^ q := by positivity
      rw [e]; nlinarith [sq_nonneg t]
  calc |Φ x| ≤ C * (1 + t ^ q) := hΦ x
    _ ≤ C * (1 + R ^ q + R ^ (q - 2) * t ^ 2) := by nlinarith
    _ = C * (1 + R ^ q) + C * R ^ (q - 2) * t ^ 2 := by ring
    _ ≤ C * (1 + R ^ q) + ε * t ^ 2 := by nlinarith [sq_nonneg t]

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Weak convergence with bounded second moments** gives `∫ Φ dν_n → ∫ Φ dμ` for every continuous `Φ` with
`|Φ| ≤ C_ε + ε‖x‖²` for all `ε > 0` (by truncation at level `C_ε`). -/
theorem tendsto_integral_subquad {ν : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hw : Tendsto ν atTop (𝓝 μ)) {H : ℝ}
    (hνi : ∀ n, Integrable (fun x => ‖x‖ ^ 2) (ν n : Measure E))
    (hνH : ∀ n, ∫ x, ‖x‖ ^ 2 ∂(ν n : Measure E) ≤ H)
    (hμi : Integrable (fun x => ‖x‖ ^ 2) (μ : Measure E))
    {Φ : E → ℝ} (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ x, Φ x ∂(ν n : Measure E)) atTop (𝓝 (∫ x, Φ x ∂(μ : Measure E))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hw
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hμ0 : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂(μ : Measure E) := integral_nonneg fun _ => sq_nonneg _
  set Hm := max H (∫ x, ‖x‖ ^ 2 ∂(μ : Measure E)) + 1
  have hHm : 1 ≤ Hm := by have := le_max_right H (∫ x, ‖x‖ ^ 2 ∂(μ : Measure E)); linarith
  set ε := δ / (8 * Hm)
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := hsq ε hε
  set R := max C 0
  have hR : 0 ≤ R := le_max_right _ _
  set T : E → ℝ := fun x => max (-R) (min R (Φ x))
  have hTc : Continuous T := continuous_const.max (continuous_const.min hΦ)
  have hTb : ∀ x, ‖T x‖ ≤ R := fun x => by rw [Real.norm_eq_abs]; exact abs_clamp_le hR _
  have herr : ∀ x, |Φ x - T x| ≤ ε * ‖x‖ ^ 2 := fun x => by
    refine (clamp_err hR (Φ x)).trans (max_le (by positivity) ?_)
    have := hC x; have := le_max_left C 0; linarith
  have hT := hw (BoundedContinuousFunction.ofNormedAddCommGroup T hTc R hTb)
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at hT
  rw [Metric.tendsto_atTop] at hT
  obtain ⟨N0, hN0⟩ := hT (δ / 2) (by positivity)
  refine ⟨N0, fun n hn => ?_⟩
  have hd := hN0 n hn
  rw [Real.dist_eq] at hd ⊢
  -- integrability
  have hint : ∀ ρ : ProbabilityMeasure E, Integrable (fun x => ‖x‖ ^ 2) (ρ : Measure E) →
      Integrable Φ (ρ : Measure E) ∧ Integrable T (ρ : Measure E) ∧
        ∫ x, |Φ x - T x| ∂(ρ : Measure E) ≤ ε * ∫ x, ‖x‖ ^ 2 ∂(ρ : Measure E) := fun ρ hρ => by
    have hΦi : Integrable Φ (ρ : Measure E) :=
      ((integrable_const C).add (hρ.const_mul ε)).mono' hΦ.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
    have hTi : Integrable T (ρ : Measure E) :=
      (integrable_const R).mono' hTc.aestronglyMeasurable (ae_of_all _ hTb)
    refine ⟨hΦi, hTi, ?_⟩
    rw [← integral_const_mul]
    exact integral_mono (hΦi.sub hTi).abs (hρ.const_mul ε) herr
  obtain ⟨i1, i2, i3⟩ := hint (ν n) (hνi n)
  obtain ⟨j1, j2, j3⟩ := hint μ hμi
  have e : ∫ x, Φ x ∂(ν n : Measure E) - ∫ x, Φ x ∂(μ : Measure E) =
      ∫ x, (Φ x - T x) ∂(ν n : Measure E) + (∫ x, T x ∂(ν n : Measure E) - ∫ x, T x ∂(μ : Measure E)) -
        ∫ x, (Φ x - T x) ∂(μ : Measure E) := by
    rw [integral_sub i1 i2, integral_sub j1 j2]; ring
  rw [e]
  have a1 := (abs_integral_le_integral_abs (f := fun x => Φ x - T x) (μ := (ν n : Measure E))).trans i3
  have a2 := (abs_integral_le_integral_abs (f := fun x => Φ x - T x) (μ := (μ : Measure E))).trans j3
  have b1 : ε * ∫ x, ‖x‖ ^ 2 ∂(ν n : Measure E) ≤ ε * Hm :=
    mul_le_mul_of_nonneg_left ((hνH n).trans (by have := le_max_left H (∫ x, ‖x‖ ^ 2 ∂(μ : Measure E)); linarith)) hε.le
  have b2 : ε * ∫ x, ‖x‖ ^ 2 ∂(μ : Measure E) ≤ ε * Hm :=
    mul_le_mul_of_nonneg_left (by have := le_max_right H (∫ x, ‖x‖ ^ 2 ∂(μ : Measure E)); linarith) hε.le
  have hεH : ε * Hm = δ / 8 := by simp only [ε]; field_simp
  calc |∫ x, (Φ x - T x) ∂(ν n : Measure E) + (∫ x, T x ∂(ν n : Measure E) - ∫ x, T x ∂(μ : Measure E)) -
        ∫ x, (Φ x - T x) ∂(μ : Measure E)| ≤
        |∫ x, (Φ x - T x) ∂(ν n : Measure E)| + |∫ x, T x ∂(ν n : Measure E) - ∫ x, T x ∂(μ : Measure E)| +
          |∫ x, (Φ x - T x) ∂(μ : Measure E)| := by
        refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < δ := by linarith

end Growth

end FrozenCGMT.W2

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Consts)
open W2 (piLaw tupPM piPM ConvP Exch2 pi2Law)

/-- Two `ConvP` statements agree when the integrals agree pointwise. -/
lemma convP_congr {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {S S' : Type*} [MeasurableSpace S] [MeasurableSpace S'] {ν : ∀ n, Ω n → Measure S} {μ : Measure S}
    {f : S → ℝ} {ν' : ∀ n, Ω n → Measure S'} {μ' : Measure S'} {f' : S' → ℝ}
    (h1 : ∀ n ω, ∫ x, f' x ∂(ν' n ω) = ∫ x, f x ∂(ν n ω)) (h2 : ∫ x, f' x ∂μ' = ∫ x, f x ∂μ)
    (h : ConvP P ν μ f) : ConvP P ν' μ' f' := fun t ht => by
  simpa only [h1, h2] using h t ht

/-! ### Tuples: laws, second moments -/

section Tup

lemma integral_tupPM {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {y : Ω → Fin m → E}
    (hy : Measurable y) {f : (PiLp 2 fun _ : Fin m => E) → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(tupPM P y : Measure (PiLp 2 fun _ : Fin m => E)) = ∫ ω, f (toLp 2 (y ω)) ∂P :=
  integral_map ((WithLp.measurable_toLp 2 _).comp hy).aemeasurable hf.aestronglyMeasurable

lemma integrable_tupPM {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {y : Ω → Fin m → E}
    (hy : Measurable y) {f : (PiLp 2 fun _ : Fin m => E) → ℝ} (hf : Continuous f) :
    Integrable f (tupPM P y : Measure (PiLp 2 fun _ : Fin m => E)) ↔
      Integrable (fun ω => f (toLp 2 (y ω))) P :=
  integrable_map_measure hf.aestronglyMeasurable ((WithLp.measurable_toLp 2 _).comp hy).aemeasurable

/-- `E‖(y_1, …, y_m)‖² = Σ_j E‖y_j‖²`. -/
lemma tup_sq {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {P : Measure Ω} {m : ℕ}
    {y : Ω → Fin m → E} (hi : ∀ j, Integrable (fun ω => ‖y ω j‖ ^ 2) P) :
    Integrable (fun ω => ‖(toLp 2 (y ω) : PiLp 2 fun _ : Fin m => E)‖ ^ 2) P ∧
      ∫ ω, ‖(toLp 2 (y ω) : PiLp 2 fun _ : Fin m => E)‖ ^ 2 ∂P = ∑ j, ∫ ω, ‖y ω j‖ ^ 2 ∂P := by
  have e : (fun ω => ‖(toLp 2 (y ω) : PiLp 2 fun _ : Fin m => E)‖ ^ 2) = fun ω => ∑ j, ‖y ω j‖ ^ 2 :=
    funext fun ω => by rw [PiLp.norm_sq_eq_of_L2]
  rw [e]
  exact ⟨integrable_finsetSum _ fun j _ => hi j, integral_finsetSum _ fun j _ => hi j⟩

lemma integrable_sq_piLaw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (h : Integrable (fun x => ‖x‖ ^ 2) μ) (m : ℕ) :
    Integrable (fun x => ‖x‖ ^ 2) (piPM μ m : Measure (PiLp 2 fun _ : Fin m => E)) := by
  have hc : Continuous fun x : PiLp 2 (fun _ : Fin m => E) => ‖x‖ ^ 2 := by fun_prop
  refine (integrable_map_measure hc.aestronglyMeasurable (WithLp.measurable_toLp 2 _).aemeasurable).2 ?_
  exact (tup_sq (y := fun v : Fin m → E => v) fun j =>
    (measurePreserving_eval (fun _ => μ) j).integrable_comp_of_integrable h).1

/-- Exchangeability: `E h(Y_{i₀}) = E n⁻¹Σ_i h(Y_i)`. -/
lemma exch_avg {Ω α S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype α] [DecidableEq α]
    [Nonempty α] {P : Measure Ω} {Y : Ω → α → S} (hY : ∀ i, Measurable fun ω => Y ω i) (hex : W2.Exch P Y)
    {h : S → ℝ} (hh : Measurable h) (hi : ∀ i, Integrable (fun ω => h (Y ω i)) P) (i0 : α) :
    ∫ ω, h (Y ω i0) ∂P = ∫ ω, (Fintype.card α : ℝ)⁻¹ * ∑ i, h (Y ω i) ∂P := by
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  have he : ∀ i, ∫ ω, h (Y ω i) ∂P = ∫ ω, h (Y ω i0) ∂P := fun i => by
    have := W2.exch_integral hY hex (m := 1) (fun _ => h) (fun _ => hh) (f := fun _ => i) (g := fun _ => i0)
      (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
    simpa using this
  simp_rw [he]
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

end Tup

section SeqMom

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [BorelSpace ΞL] [BorelSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  {ι κ Λ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, Fintype (Λ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  {N : ℕ → ℕ} {Q : ∀ n, Consts (ι n) (κ n)}
  {F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)} {PL : Measure ΞL} {PR : Measure ΞR}
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

lemma MG_seq (S : SeqHyp F PL PR) (n : ℕ) : MG (F n) PL PR = MG (F 0) PL PR := by
  unfold MG; rw [S.hm n, S.hL n, S.hR n, (S.hQ n).hα]

/-- The row second moments are bounded along the sequence: `E‖ℓ_i(x₁)‖² ≤ 1 + M_G`. -/
lemma rowv_sq (S : SeqHyp F PL PR) (n : ℕ) (i : ι n) :
    Integrable (fun ω => ‖rowv F n ω i‖ ^ 2) (Pn PL PR n) ∧
      ∫ ω, ‖rowv F n ω i‖ ^ 2 ∂(Pn PL PR n) ≤ 1 + MG (F 0) PL PR := by
  obtain ⟨hI, hM⟩ := sqX_int (F n) PL PR S.hg4L S.hg4R
  have hn : (0:ℝ) < Fintype.card (ι n) := Nat.cast_pos.2 Fintype.card_pos
  have hpt : ∀ ω, (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i', ‖rowv F n ω i'‖ ^ 2 ≤
      (1 + ‖((F n).m ω.1).X (Frozen.Core.thS 1 ω.2)‖ / (Q n).s) ^ 2 := fun ω =>
    rowsL_sq_le (Q n) _
  have hi : ∀ i', Integrable (fun ω => ‖rowv F n ω i'‖ ^ 2) (Pn PL PR n) := fun i' =>
    (hI.const_mul (Fintype.card (ι n) : ℝ)).mono' ((measurable_rowv n i').norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : ‖rowv F n ω i'‖ ^ 2 ≤ ∑ i'', ‖rowv F n ω i''‖ ^ 2 :=
          single_le_sum (f := fun i'' => ‖rowv F n ω i''‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i')
        have h2 := mul_le_mul_of_nonneg_left (hpt ω) hn.le
        rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at h2
        linarith)
  refine ⟨hi i, ?_⟩
  rw [exch_avg (fun i' => measurable_rowv n i') (seq_exch_L n) (h := fun a => ‖a‖ ^ 2)
    (by fun_prop) hi i, ← MG_seq S n]
  exact (integral_mono ((integrable_finsetSum _ fun i' _ => hi i').const_mul _) hI hpt).trans hM

/-- `E‖ρ_j(x₁)‖² ≤ α(1 + M_G)`. -/
lemma rowvR_sq (S : SeqHyp F PL PR) (n : ℕ) (j : κ n) :
    Integrable (fun ω => ‖rowvR F n ω j‖ ^ 2) (Pn PL PR n) ∧
      ∫ ω, ‖rowvR F n ω j‖ ^ 2 ∂(Pn PL PR n) ≤ (Q 0).α * (1 + MG (F 0) PL PR) := by
  obtain ⟨hI, hM⟩ := sqX_int (F n) PL PR S.hg4L S.hg4R
  have hp : (0:ℝ) < Fintype.card (κ n) := Nat.cast_pos.2 Fintype.card_pos
  have hα := (Q n).hα
  have hpt : ∀ ω, (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j', ‖rowvR F n ω j'‖ ^ 2 ≤
      (Q n).α * (1 + ‖((F n).m ω.1).X (Frozen.Core.thS 1 ω.2)‖ / (Q n).s) ^ 2 := fun ω =>
    rowsR_sq_le (Q n) _
  have hi : ∀ j', Integrable (fun ω => ‖rowvR F n ω j'‖ ^ 2) (Pn PL PR n) := fun j' =>
    ((hI.const_mul (Q n).α).const_mul (Fintype.card (κ n) : ℝ)).mono'
      ((measurable_rowvR n j').norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : ‖rowvR F n ω j'‖ ^ 2 ≤ ∑ j'', ‖rowvR F n ω j''‖ ^ 2 :=
          single_le_sum (f := fun j'' => ‖rowvR F n ω j''‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j')
        have h2 := mul_le_mul_of_nonneg_left (hpt ω) hp.le
        rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at h2
        linarith)
  refine ⟨hi j, ?_⟩
  rw [exch_avg (fun j' => measurable_rowvR n j') (seq_exch_R n) (h := fun a => ‖a‖ ^ 2)
    (by fun_prop) hi j, ← MG_seq S n, ← (S.hQ n).hα]
  refine (integral_mono ((integrable_finsetSum _ fun j' _ => hi j').const_mul _) (hI.const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hM hα.le

/-- **`cor:chaos` with subquadratic growth, `L`-rows**: for continuous `Φ` on `(ℝ^k)^m` with, for every `ε > 0`,
`|Φ| ≤ C_ε + ε‖x‖²` (e.g. `|Φ| ≤ C(1 + ‖x‖^{2−ε})`, `subquad_of_rpow`),
`E Φ(ℓ_{e_n 1}(x₁), …, ℓ_{e_n m}(x₁)) → E Φ(ℓ*^{(1)}, …, ℓ*^{(m)})`. -/
theorem seq_chaos_subquad (S : SeqHyp F PL PR) {m : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) (Φ : (PiLp 2 fun _ : Fin m => EuclideanSpace ℝ K) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 fun j => rowv F n ω (e n j)) ∂(Pn PL PR n)) atTop
      (𝓝 (∫ x, Φ x ∂(piLaw (rowLaw FL (F 0).C₀.QR PL) m))) := by
  have hy : ∀ n, Measurable fun ω j => rowv F n ω (e n j) := fun n =>
    measurable_pi_iff.2 fun j => measurable_rowv n (e n j)
  have hsqc : Continuous fun x : PiLp 2 (fun _ : Fin m => EuclideanSpace ℝ K) => ‖x‖ ^ 2 := by fun_prop
  have hmom := fun n => tup_sq (P := Pn PL PR n) (y := fun ω j => rowv F n ω (e n j))
    fun j => (rowv_sq S n (e n j)).1
  have h := W2.tendsto_integral_subquad (seq_chaos_weak S e he) (H := m * (1 + MG (F 0) PL PR))
    (fun n => (integrable_tupPM (hy n) hsqc).2 (hmom n).1)
    (fun n => by
      rw [integral_tupPM (hy n) hsqc, (hmom n).2]
      calc ∑ j, ∫ ω, ‖rowv F n ω (e n j)‖ ^ 2 ∂(Pn PL PR n) ≤ ∑ _j : Fin m, (1 + MG (F 0) PL PR) :=
            sum_le_sum fun j _ => (rowv_sq S n (e n j)).2
        _ = _ := by simp; ring)
    (integrable_sq_piLaw _ (integrable_sq_of_one_add (integrable_sq_rowLaw FL (F 0).C₀.QR PL S.hg4L)) m)
    hΦ hsq
  simp_rw [integral_tupPM (hy _) hΦ] at h
  exact h

/-- **`cor:chaos` with subquadratic growth, `R`-rows.** -/
theorem seq_chaosR_subquad (S : SeqHyp F PL PR) {m : ℕ} (e : ∀ n, Fin m → κ n)
    (he : ∀ n, Function.Injective (e n)) (Φ : (PiLp 2 fun _ : Fin m => EuclideanSpace ℝ K) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 fun j => rowvR F n ω (e n j)) ∂(Pn PL PR n)) atTop
      (𝓝 (∫ x, Φ x ∂(piLaw (rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR) m))) := by
  have hy : ∀ n, Measurable fun ω j => rowvR F n ω (e n j) := fun n =>
    measurable_pi_iff.2 fun j => measurable_rowvR n (e n j)
  have hsqc : Continuous fun x : PiLp 2 (fun _ : Fin m => EuclideanSpace ℝ K) => ‖x‖ ^ 2 := by fun_prop
  have hmom := fun n => tup_sq (P := Pn PL PR n) (y := fun ω j => rowvR F n ω (e n j))
    fun j => (rowvR_sq S n (e n j)).1
  have h := W2.tendsto_integral_subquad (seq_chaosR_weak S e he)
    (H := m * ((Q 0).α * (1 + MG (F 0) PL PR)))
    (fun n => (integrable_tupPM (hy n) hsqc).2 (hmom n).1)
    (fun n => by
      rw [integral_tupPM (hy n) hsqc, (hmom n).2]
      calc ∑ j, ∫ ω, ‖rowvR F n ω (e n j)‖ ^ 2 ∂(Pn PL PR n) ≤
            ∑ _j : Fin m, (Q 0).α * (1 + MG (F 0) PL PR) :=
            sum_le_sum fun j _ => (rowvR_sq S n (e n j)).2
        _ = _ := by simp)
    (integrable_sq_piLaw _ (integrable_sq_of_one_add
      (integrable_sq_rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR S.hg4R)) m)
    hΦ hsq
  simp_rw [integral_tupPM (hy _) hΦ] at h
  exact h

end SeqMom

section PairL

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ΞL ΞR : Type*} [NormedAddCommGroup ΞL] [InnerProductSpace ℝ ΞL] [FiniteDimensional ℝ ΞL]
  [TopologicalSpace ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [BorelSpace ΞL] [BorelSpace ΞR]
  [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  {ι κ Λ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, Fintype (Λ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  {N : ℕ → ℕ} {Q : ∀ n, Consts (ι n) (κ n)}
  {F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)} {PL : Measure ΞL} {PR : Measure ΞR}
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

/-- The pairs `(ξ_i, ℓ_i(x₁))`, in the Euclidean space `Ξ_L × ℝ^k`. -/
noncomputable def pairv (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (n : ℕ)
    (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) (i : ι n) :
    WithLp 2 (ΞL × EuclideanSpace ℝ K) :=
  toLp 2 (ω.1.1 i, rowv F n ω i)

/-- `Law(ξ, ℓ*)` on the Euclidean space `Ξ_L × ℝ^k`. -/
noncomputable def jlawE (FL : RowSide ΞL K) (Sg : Matrix K K ℝ) (P : Measure ΞL) :
    Measure (WithLp 2 (ΞL × EuclideanSpace ℝ K)) :=
  (jointLaw FL Sg P).map (toLp 2)

instance (Sg : Matrix K K ℝ) (P : Measure ΞL) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (jlawE FL Sg P) := by
  unfold jlawE jointLaw; infer_instance

lemma measurable_pairv (n : ℕ) (i : ι n) : Measurable fun ω => pairv F n ω i :=
  (WithLp.measurable_toLp 2 _).comp
    (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk (measurable_rowv n i))

lemma exch_pairv (n : ℕ) : W2.Exch (Pn PL PR n) (pairv F n) := fun σ =>
  map_comp_eq_of_mp ((F n).mp_permΩ PL PR σ 1) (measurable_pi_iff.2 fun i => measurable_pairv n i) σ
    fun ω => funext fun i => by
      simp only [pairv, Function.comp]
      congr 2
      exact congrFun (((F n).rowAll_perm σ 1 ω)) (Sum.inl i)

lemma convP_pairv (S : SeqHyp F PL PR) (g : WithLp 2 (ΞL × EuclideanSpace ℝ K) → ℝ) (M : ℝ)
    (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) :
    ConvP (Pn PL PR) (fun n ω => empM (pairv F n ω)) (jlawE FL (F 0).C₀.QR PL) g := by
  have hgc : Continuous (g ∘ toLp 2) := hg.comp (WithLp.prod_continuous_toLp 2 _ _)
  refine convP_congr (f := g ∘ toLp 2) (fun n ω => ?_) ?_ ((seq_joint_weak S).1 _ M hgc.measurable
    (fun q => hM _) (ae_of_all _ fun q => hgc.continuousAt))
  · rw [integral_empM, empJ, integral_empM]; rfl
  · rw [jlawE, integral_map (WithLp.measurable_toLp 2 _).aemeasurable hg.aestronglyMeasurable]; rfl

/-- **`cor:chaos` with the row inputs, `L`-rows**: for a finite-dimensional Euclidean input space, the law of
`((ξ_{e_n 1}, ℓ_{e_n 1}(x₁)), …, (ξ_{e_n m}, ℓ_{e_n m}(x₁)))` converges weakly to `Law(ξ, ℓ*)^{⊗m}`. -/
theorem seq_chaosJ_weak (S : SeqHyp F PL PR) {m : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => tupPM (Pn PL PR n) (fun ω j => pairv F n ω (e n j))) atTop
      (𝓝 (piPM (jlawE FL (F 0).C₀.QR PL) m)) :=
  W2.chaos_weak (fun n => inferInstance) (pairv F) (fun n i => measurable_pairv n i) exch_pairv S.hn
    (fun g M hg hM => convP_pairv S g M hg hM) e he

/-- **`cor:chaos` with the row inputs, `L`-rows, bounded test functions continuous `Law(ξ, ℓ*)^{⊗m}`-a.e.** -/
theorem seq_chaosJ_aecont (S : SeqHyp F PL PR) {m : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n))
    (Φ : (PiLp 2 fun _ : Fin m => WithLp 2 (ΞL × EuclideanSpace ℝ K)) → ℝ)
    (hΦm : Measurable Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M)
    (hc : ∀ᵐ x ∂(piLaw (jlawE FL (F 0).C₀.QR PL) m), ContinuousAt Φ x) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 fun j => pairv F n ω (e n j)) ∂(Pn PL PR n)) atTop
      (𝓝 (∫ x, Φ x ∂(piLaw (jlawE FL (F 0).C₀.QR PL) m))) :=
  W2.chaos_aecont (fun n => inferInstance) (pairv F) (fun n i => measurable_pairv n i) exch_pairv S.hn
    (fun g M hg hM => convP_pairv S g M hg hM) e he Φ hΦm hM hc

lemma mp_xi (n : ℕ) (i : ι n) : MeasurePreserving (fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) =>
    ω.1.1 i) (Pn PL PR n) PL :=
  (measurePreserving_eval (fun _ => PL) i).comp (measurePreserving_fst.comp measurePreserving_fst)

lemma pairv_sq (S : SeqHyp F PL PR) (hξ : Integrable (fun x : ΞL => ‖x‖ ^ 2) PL) (n : ℕ) (i : ι n) :
    Integrable (fun ω => ‖pairv F n ω i‖ ^ 2) (Pn PL PR n) ∧
      ∫ ω, ‖pairv F n ω i‖ ^ 2 ∂(Pn PL PR n) ≤ ∫ x, ‖x‖ ^ 2 ∂PL + (1 + MG (F 0) PL PR) := by
  have e : (fun ω => ‖pairv F n ω i‖ ^ 2) = fun ω => ‖ω.1.1 i‖ ^ 2 + ‖rowv F n ω i‖ ^ 2 :=
    funext fun ω => by rw [pairv, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have h1 : Integrable (fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) => ‖ω.1.1 i‖ ^ 2)
      (Pn PL PR n) := (mp_xi n i).integrable_comp_of_integrable hξ
  have h1e : ∫ ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ), ‖ω.1.1 i‖ ^ 2 ∂(Pn PL PR n) =
      ∫ x, ‖x‖ ^ 2 ∂PL := by
    have hmp := mp_xi (ι := ι) (κ := κ) (N := N) (PL := PL) (PR := PR) n i
    exact (integral_map hmp.measurable.aemeasurable
      (by fun_prop : Continuous fun x : ΞL => ‖x‖ ^ 2).aestronglyMeasurable).symm.trans
      (congrArg (fun ν => ∫ x, ‖x‖ ^ 2 ∂ν) hmp.map_eq)
  obtain ⟨h2, h2e⟩ := rowv_sq S n i
  rw [e]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, h1e]; linarith

lemma integrable_sq_jlawE (S : SeqHyp F PL PR) (hξ : Integrable (fun x : ΞL => ‖x‖ ^ 2) PL) :
    Integrable (fun x => ‖x‖ ^ 2) (jlawE FL (F 0).C₀.QR PL) := by
  set J := jointLaw FL (F 0).C₀.QR PL
  have hc : Continuous fun x : WithLp 2 (ΞL × EuclideanSpace ℝ K) => ‖x‖ ^ 2 := by fun_prop
  refine (integrable_map_measure hc.aestronglyMeasurable (WithLp.measurable_toLp 2 _).aemeasurable).2 ?_
  have h1 : Integrable (fun q : ΞL × EuclideanSpace ℝ K => ‖q.1‖ ^ 2) J := by
    have := hξ
    rw [← jointLaw_fst FL (F 0).C₀.QR PL] at this
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_fst.aemeasurable).1 this
  have h2 : Integrable (fun q : ΞL × EuclideanSpace ℝ K => ‖q.2‖ ^ 2) J := by
    have := integrable_sq_of_one_add (integrable_sq_rowLaw FL (F 0).C₀.QR PL S.hg4L)
    rw [← jointLaw_snd FL (F 0).C₀.QR PL] at this
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_snd.aemeasurable).1 this
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Function.comp, WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- **`cor:chaos` with the row inputs and subquadratic growth, `L`-rows**: if `E‖ξ‖² < ∞`, then for continuous `Φ`
with `|Φ| ≤ C_ε + ε‖x‖²` for every `ε > 0` (e.g. `|Φ| ≤ C(1 + Σ_j(‖a_j‖ + ‖b_j‖)^{2−ε})`),
`E Φ((ξ_{e_n j}, ℓ_{e_n j}(x₁))_j) → E Φ((ξ^{(j)}, ℓ*^{(j)})_j)`. -/
theorem seq_chaosJ_subquad (S : SeqHyp F PL PR) (hξ : Integrable (fun x : ΞL => ‖x‖ ^ 2) PL) {m : ℕ}
    (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n))
    (Φ : (PiLp 2 fun _ : Fin m => WithLp 2 (ΞL × EuclideanSpace ℝ K)) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 fun j => pairv F n ω (e n j)) ∂(Pn PL PR n)) atTop
      (𝓝 (∫ x, Φ x ∂(piLaw (jlawE FL (F 0).C₀.QR PL) m))) := by
  have hy : ∀ n, Measurable fun ω j => pairv F n ω (e n j) := fun n =>
    measurable_pi_iff.2 fun j => measurable_pairv n (e n j)
  have hsqc : Continuous fun x : PiLp 2 (fun _ : Fin m => WithLp 2 (ΞL × EuclideanSpace ℝ K)) => ‖x‖ ^ 2 := by
    fun_prop
  have hmom := fun n => tup_sq (P := Pn PL PR n) (y := fun ω j => pairv F n ω (e n j))
    fun j => (pairv_sq S hξ n (e n j)).1
  have h := W2.tendsto_integral_subquad (seq_chaosJ_weak S e he)
    (H := m * (∫ x, ‖x‖ ^ 2 ∂PL + (1 + MG (F 0) PL PR)))
    (fun n => (integrable_tupPM (hy n) hsqc).2 (hmom n).1)
    (fun n => by
      rw [integral_tupPM (hy n) hsqc, (hmom n).2]
      calc ∑ j, ∫ ω, ‖pairv F n ω (e n j)‖ ^ 2 ∂(Pn PL PR n) ≤
            ∑ _j : Fin m, (∫ x, ‖x‖ ^ 2 ∂PL + (1 + MG (F 0) PL PR)) :=
            sum_le_sum fun j _ => (pairv_sq S hξ n (e n j)).2
        _ = _ := by simp; ring)
    (integrable_sq_piLaw _ (integrable_sq_jlawE S hξ) m) hΦ hsq
  simp_rw [integral_tupPM (hy _) hΦ] at h
  exact h

end PairL

section PairR

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ΞL ΞR : Type*} [NormedAddCommGroup ΞR] [InnerProductSpace ℝ ΞR] [FiniteDimensional ℝ ΞR]
  [TopologicalSpace ΞL]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [BorelSpace ΞL] [BorelSpace ΞR]
  [SecondCountableTopology ΞL]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  {ι κ Λ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, Fintype (Λ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  {N : ℕ → ℕ} {Q : ∀ n, Consts (ι n) (κ n)}
  {F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)} {PL : Measure ΞL} {PR : Measure ΞR}
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

/-- The pairs `(ς_j, ρ_j(x₁))`, in the Euclidean space `Ξ_R × ℝ^k`. -/
noncomputable def pairvR (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (n : ℕ)
    (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) (j : κ n) :
    WithLp 2 (ΞR × EuclideanSpace ℝ K) :=
  toLp 2 (ω.1.2 j, rowvR F n ω j)

/-- `Law(ς, ρ*)` on the Euclidean space `Ξ_R × ℝ^k`. -/
noncomputable def jlawER (FR : RowSide ΞR K) (Sg : Matrix K K ℝ) (P : Measure ΞR) :
    Measure (WithLp 2 (ΞR × EuclideanSpace ℝ K)) :=
  (jointLaw FR Sg P).map (toLp 2)

instance (Sg : Matrix K K ℝ) (P : Measure ΞR) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (jlawER FR Sg P) := by
  unfold jlawER jointLaw; infer_instance

lemma measurable_pairvR (n : ℕ) (j : κ n) : Measurable fun ω => pairvR F n ω j :=
  (WithLp.measurable_toLp 2 _).comp
    (((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).prodMk (measurable_rowvR n j))

lemma exch_pairvR (n : ℕ) : W2.Exch (Pn PL PR n) (pairvR F n) := fun τ =>
  map_comp_eq_of_mp ((F n).mp_permΩ PL PR 1 τ) (measurable_pi_iff.2 fun j => measurable_pairvR n j) τ
    fun ω => funext fun j => by
      simp only [pairvR, Function.comp]
      congr 2
      exact congrFun (((F n).rowAll_perm 1 τ ω)) (Sum.inr j)

lemma convP_pairvR (S : SeqHyp F PL PR) (g : WithLp 2 (ΞR × EuclideanSpace ℝ K) → ℝ) (M : ℝ)
    (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) :
    ConvP (Pn PL PR) (fun n ω => empM (pairvR F n ω)) (jlawER FR ((Q 0).α • (F 0).C₀.QL) PR) g := by
  have hgc : Continuous (g ∘ toLp 2) := hg.comp (WithLp.prod_continuous_toLp 2 _ _)
  refine convP_congr (f := g ∘ toLp 2) (fun n ω => ?_) ?_ ((seqR_joint_weak S).1 _ M hgc.measurable
    (fun q => hM _) (ae_of_all _ fun q => hgc.continuousAt))
  · rw [integral_empM, empJR, integral_empM]; rfl
  · rw [jlawER, integral_map (WithLp.measurable_toLp 2 _).aemeasurable hg.aestronglyMeasurable]; rfl

/-- **`cor:chaos` with the row inputs, `R`-rows**: weak convergence to `Law(ς, ρ*)^{⊗m}`. -/
theorem seq_chaosJR_weak (S : SeqHyp F PL PR) {m : ℕ} (e : ∀ n, Fin m → κ n)
    (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => tupPM (Pn PL PR n) (fun ω j => pairvR F n ω (e n j))) atTop
      (𝓝 (piPM (jlawER FR ((Q 0).α • (F 0).C₀.QL) PR) m)) :=
  W2.chaos_weak (fun n => inferInstance) (pairvR F) (fun n j => measurable_pairvR n j) exch_pairvR S.hp
    (fun g M hg hM => convP_pairvR S g M hg hM) e he

/-- **`cor:chaos` with the row inputs, `R`-rows, bounded test functions continuous a.e.** -/
theorem seq_chaosJR_aecont (S : SeqHyp F PL PR) {m : ℕ} (e : ∀ n, Fin m → κ n)
    (he : ∀ n, Function.Injective (e n))
    (Φ : (PiLp 2 fun _ : Fin m => WithLp 2 (ΞR × EuclideanSpace ℝ K)) → ℝ)
    (hΦm : Measurable Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M)
    (hc : ∀ᵐ x ∂(piLaw (jlawER FR ((Q 0).α • (F 0).C₀.QL) PR) m), ContinuousAt Φ x) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 fun j => pairvR F n ω (e n j)) ∂(Pn PL PR n)) atTop
      (𝓝 (∫ x, Φ x ∂(piLaw (jlawER FR ((Q 0).α • (F 0).C₀.QL) PR) m))) :=
  W2.chaos_aecont (fun n => inferInstance) (pairvR F) (fun n j => measurable_pairvR n j) exch_pairvR S.hp
    (fun g M hg hM => convP_pairvR S g M hg hM) e he Φ hΦm hM hc

lemma mp_xiR (n : ℕ) (j : κ n) : MeasurePreserving (fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) =>
    ω.1.2 j) (Pn PL PR n) PR :=
  (measurePreserving_eval (fun _ => PR) j).comp (measurePreserving_snd.comp measurePreserving_fst)

lemma pairvR_sq (S : SeqHyp F PL PR) (hξ : Integrable (fun x : ΞR => ‖x‖ ^ 2) PR) (n : ℕ) (j : κ n) :
    Integrable (fun ω => ‖pairvR F n ω j‖ ^ 2) (Pn PL PR n) ∧
      ∫ ω, ‖pairvR F n ω j‖ ^ 2 ∂(Pn PL PR n) ≤
        ∫ x, ‖x‖ ^ 2 ∂PR + (Q 0).α * (1 + MG (F 0) PL PR) := by
  have e : (fun ω => ‖pairvR F n ω j‖ ^ 2) = fun ω => ‖ω.1.2 j‖ ^ 2 + ‖rowvR F n ω j‖ ^ 2 :=
    funext fun ω => by rw [pairvR, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have h1 : Integrable (fun ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ) => ‖ω.1.2 j‖ ^ 2)
      (Pn PL PR n) := (mp_xiR n j).integrable_comp_of_integrable hξ
  have h1e : ∫ ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ), ‖ω.1.2 j‖ ^ 2 ∂(Pn PL PR n) =
      ∫ x, ‖x‖ ^ 2 ∂PR := by
    have hmp := mp_xiR (ι := ι) (κ := κ) (N := N) (PL := PL) (PR := PR) n j
    exact (integral_map hmp.measurable.aemeasurable
      (by fun_prop : Continuous fun x : ΞR => ‖x‖ ^ 2).aestronglyMeasurable).symm.trans
      (congrArg (fun ν => ∫ x, ‖x‖ ^ 2 ∂ν) hmp.map_eq)
  obtain ⟨h2, h2e⟩ := rowvR_sq S n j
  rw [e]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, h1e]; linarith

lemma integrable_sq_jlawER (S : SeqHyp F PL PR) (hξ : Integrable (fun x : ΞR => ‖x‖ ^ 2) PR) :
    Integrable (fun x => ‖x‖ ^ 2) (jlawER FR ((Q 0).α • (F 0).C₀.QL) PR) := by
  set J := jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR
  have hc : Continuous fun x : WithLp 2 (ΞR × EuclideanSpace ℝ K) => ‖x‖ ^ 2 := by fun_prop
  refine (integrable_map_measure hc.aestronglyMeasurable (WithLp.measurable_toLp 2 _).aemeasurable).2 ?_
  have h1 : Integrable (fun q : ΞR × EuclideanSpace ℝ K => ‖q.1‖ ^ 2) J := by
    have := hξ
    rw [← jointLaw_fst FR ((Q 0).α • (F 0).C₀.QL) PR] at this
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_fst.aemeasurable).1 this
  have h2 : Integrable (fun q : ΞR × EuclideanSpace ℝ K => ‖q.2‖ ^ 2) J := by
    have := integrable_sq_of_one_add (integrable_sq_rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR S.hg4R)
    rw [← jointLaw_snd FR ((Q 0).α • (F 0).C₀.QL) PR] at this
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_snd.aemeasurable).1 this
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Function.comp, WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- **`cor:chaos` with the row inputs and subquadratic growth, `R`-rows.** -/
theorem seq_chaosJR_subquad (S : SeqHyp F PL PR) (hξ : Integrable (fun x : ΞR => ‖x‖ ^ 2) PR) {m : ℕ}
    (e : ∀ n, Fin m → κ n) (he : ∀ n, Function.Injective (e n))
    (Φ : (PiLp 2 fun _ : Fin m => WithLp 2 (ΞR × EuclideanSpace ℝ K)) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 fun j => pairvR F n ω (e n j)) ∂(Pn PL PR n)) atTop
      (𝓝 (∫ x, Φ x ∂(piLaw (jlawER FR ((Q 0).α • (F 0).C₀.QL) PR) m))) := by
  have hy : ∀ n, Measurable fun ω j => pairvR F n ω (e n j) := fun n =>
    measurable_pi_iff.2 fun j => measurable_pairvR n (e n j)
  have hsqc : Continuous fun x : PiLp 2 (fun _ : Fin m => WithLp 2 (ΞR × EuclideanSpace ℝ K)) => ‖x‖ ^ 2 := by
    fun_prop
  have hmom := fun n => tup_sq (P := Pn PL PR n) (y := fun ω j => pairvR F n ω (e n j))
    fun j => (pairvR_sq S hξ n (e n j)).1
  have h := W2.tendsto_integral_subquad (seq_chaosJR_weak S e he)
    (H := m * (∫ x, ‖x‖ ^ 2 ∂PR + (Q 0).α * (1 + MG (F 0) PL PR)))
    (fun n => (integrable_tupPM (hy n) hsqc).2 (hmom n).1)
    (fun n => by
      rw [integral_tupPM (hy n) hsqc, (hmom n).2]
      calc ∑ j, ∫ ω, ‖pairvR F n ω (e n j)‖ ^ 2 ∂(Pn PL PR n) ≤
            ∑ _j : Fin m, (∫ x, ‖x‖ ^ 2 ∂PR + (Q 0).α * (1 + MG (F 0) PL PR)) :=
            sum_le_sum fun j _ => (pairvR_sq S hξ n (e n j)).2
        _ = _ := by simp; ring)
    (integrable_sq_piLaw _ (integrable_sq_jlawER S hξ) m) hΦ hsq
  simp_rw [integral_tupPM (hy _) hΦ] at h
  exact h

end PairR

/-! ### Jointly for `L`- and `R`-rows -/

lemma exch2_of_mp {Ω α β S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {P : Measure Ω} {Tm : Ω → Ω}
    (hT : MeasurePreserving Tm P P) {Y : Ω → α → S} {Z : Ω → β → T} (hY : Measurable Y) (hZ : Measurable Z)
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) (hYT : ∀ ω, Y (Tm ω) = Y ω ∘ σ) (hZT : ∀ ω, Z (Tm ω) = Z ω ∘ τ) :
    P.map (fun ω => (Y ω ∘ σ, Z ω ∘ τ)) = P.map (fun ω => (Y ω, Z ω)) := by
  have e : (fun ω => (Y ω ∘ σ, Z ω ∘ τ)) = (fun ω => (Y ω, Z ω)) ∘ Tm :=
    funext fun ω => by simp [hYT, hZT]
  rw [e, ← Measure.map_map (hY.prodMk hZ) hT.measurable, hT.map_eq]

/-! ### Second moments of joint tuples -/

section Tup2

variable {EL ER : Type*} [NormedAddCommGroup EL] [InnerProductSpace ℝ EL] [FiniteDimensional ℝ EL]
  [MeasurableSpace EL] [BorelSpace EL] [NormedAddCommGroup ER] [InnerProductSpace ℝ ER]
  [FiniteDimensional ℝ ER] [MeasurableSpace ER] [BorelSpace ER]

lemma norm_sq_tup2 {m m' : ℕ} (u : Fin m → EL) (v : Fin m' → ER) :
    ‖(toLp 2 (toLp 2 u, toLp 2 v) : WithLp 2 ((PiLp 2 fun _ : Fin m => EL) × (PiLp 2 fun _ : Fin m' => ER)))‖ ^ 2 =
      ‖(toLp 2 u : PiLp 2 fun _ : Fin m => EL)‖ ^ 2 + ‖(toLp 2 v : PiLp 2 fun _ : Fin m' => ER)‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

lemma integral_tup2PM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m m' : ℕ}
    {y : Ω → Fin m → EL} {z : Ω → Fin m' → ER} (hy : Measurable y) (hz : Measurable z)
    {f : WithLp 2 ((PiLp 2 fun _ : Fin m => EL) × (PiLp 2 fun _ : Fin m' => ER)) → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(W2.tup2PM P y z : Measure _) = ∫ ω, f (toLp 2 (toLp 2 (y ω), toLp 2 (z ω))) ∂P :=
  integral_map (W2.measurable_tup2 hy hz).aemeasurable hf.aestronglyMeasurable

lemma integrable_tup2PM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m m' : ℕ}
    {y : Ω → Fin m → EL} {z : Ω → Fin m' → ER} (hy : Measurable y) (hz : Measurable z)
    {f : WithLp 2 ((PiLp 2 fun _ : Fin m => EL) × (PiLp 2 fun _ : Fin m' => ER)) → ℝ} (hf : Continuous f) :
    Integrable f (W2.tup2PM P y z : Measure _) ↔ Integrable (fun ω => f (toLp 2 (toLp 2 (y ω), toLp 2 (z ω)))) P :=
  integrable_map_measure hf.aestronglyMeasurable (W2.measurable_tup2 hy hz).aemeasurable

lemma integrable_sq_pi2Law (μ : Measure EL) [IsProbabilityMeasure μ] (ν : Measure ER) [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x => ‖x‖ ^ 2) μ) (hν : Integrable (fun x => ‖x‖ ^ 2) ν) (m m' : ℕ) :
    Integrable (fun x => ‖x‖ ^ 2) (W2.pi2Law μ ν m m') := by
  haveI : IsProbabilityMeasure (piLaw μ m) := (piPM μ m).2
  haveI : IsProbabilityMeasure (piLaw ν m') := (piPM ν m').2
  have hc : Continuous fun x : WithLp 2 ((PiLp 2 fun _ : Fin m => EL) × (PiLp 2 fun _ : Fin m' => ER)) =>
    ‖x‖ ^ 2 := by fun_prop
  unfold W2.pi2Law
  refine (integrable_map_measure hc.aestronglyMeasurable (WithLp.measurable_toLp 2 _).aemeasurable).2 ?_
  have h1 := (measurePreserving_fst (μ := piLaw μ m) (ν := piLaw ν m')).integrable_comp_of_integrable
    (integrable_sq_piLaw μ hμ m)
  have h2 := (measurePreserving_snd (μ := piLaw μ m) (ν := piLaw ν m')).integrable_comp_of_integrable
    (integrable_sq_piLaw ν hν m')
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Function.comp, Pi.add_apply]
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

end Tup2

section SeqLR

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [BorelSpace ΞL] [BorelSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  {ι κ Λ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, Fintype (Λ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  {N : ℕ → ℕ} {Q : ∀ n, Consts (ι n) (κ n)}
  {F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)} {PL : Measure ΞL} {PR : Measure ΞR}
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

lemma exch2_rows (n : ℕ) : Exch2 (Pn PL PR n) (rowv F n) (rowvR F n) := fun σ τ =>
  exch2_of_mp ((F n).mp_permΩ PL PR σ τ) (measurable_pi_iff.2 fun i => measurable_rowv n i)
    (measurable_pi_iff.2 fun j => measurable_rowvR n j) σ τ
    (fun ω => funext fun i => congrFun ((F n).rowAll_perm σ τ ω) (Sum.inl i))
    (fun ω => funext fun j => congrFun ((F n).rowAll_perm σ τ ω) (Sum.inr j))

/-- **`cor:chaos` jointly for `L`- and `R`-rows**: the law of `(ℓ_{e_n 1}(x₁), …, ℓ_{e_n m}(x₁), ρ_{e'_n 1}(x₁), …,
ρ_{e'_n m'}(x₁))` converges weakly to `Law(ℓ*)^{⊗m} ⊗ Law(ρ*)^{⊗m'}`. -/
theorem seq_chaosLR_weak (S : SeqHyp F PL PR) {m m' : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n)) :
    Tendsto (fun n => W2.tup2PM (Pn PL PR n) (fun ω j => rowv F n ω (e n j)) (fun ω k => rowvR F n ω (e' n k)))
      atTop (𝓝 (W2.pi2PM (rowLaw FL (F 0).C₀.QR PL) (rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR) m m')) :=
  W2.chaos2_weak (fun n => inferInstance) (rowv F) (rowvR F) (fun n i => measurable_rowv n i)
    (fun n j => measurable_rowvR n j) exch2_rows S.hn S.hp
    (fun g M hg hM => (seq_rowlaw_weak' S).1 g M hg hM) (fun g M hg hM => (seq_rowlawR_weak' S).1 g M hg hM)
    e he e' he'

/-- **`cor:chaos` jointly for `L`- and `R`-rows, bounded test functions continuous a.e.** -/
theorem seq_chaosLR_aecont (S : SeqHyp F PL PR) {m m' : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => EuclideanSpace ℝ K) × (PiLp 2 fun _ : Fin m' => EuclideanSpace ℝ K)) → ℝ)
    (hΦm : Measurable Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M)
    (hc : ∀ᵐ x ∂(pi2Law (rowLaw FL (F 0).C₀.QR PL) (rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR) m m'),
      ContinuousAt Φ x) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 (toLp 2 fun j => rowv F n ω (e n j), toLp 2 fun k => rowvR F n ω (e' n k)))
        ∂(Pn PL PR n)) atTop
      (𝓝 (∫ x, Φ x ∂(pi2Law (rowLaw FL (F 0).C₀.QR PL) (rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR) m m'))) :=
  W2.chaos2_aecont (fun n => inferInstance) (rowv F) (rowvR F) (fun n i => measurable_rowv n i)
    (fun n j => measurable_rowvR n j) exch2_rows S.hn S.hp
    (fun g M hg hM => (seq_rowlaw_weak' S).1 g M hg hM) (fun g M hg hM => (seq_rowlawR_weak' S).1 g M hg hM)
    e he e' he' Φ hΦm hM hc

/-- **`cor:chaos` jointly for `L`- and `R`-rows, subquadratic growth.** -/
theorem seq_chaosLR_subquad (S : SeqHyp F PL PR) {m m' : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => EuclideanSpace ℝ K) × (PiLp 2 fun _ : Fin m' => EuclideanSpace ℝ K)) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 (toLp 2 fun j => rowv F n ω (e n j), toLp 2 fun k => rowvR F n ω (e' n k)))
        ∂(Pn PL PR n)) atTop
      (𝓝 (∫ x, Φ x ∂(pi2Law (rowLaw FL (F 0).C₀.QR PL) (rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR) m m'))) := by
  have hy : ∀ n, Measurable fun ω j => rowv F n ω (e n j) := fun n =>
    measurable_pi_iff.2 fun j => measurable_rowv n (e n j)
  have hz : ∀ n, Measurable fun ω k => rowvR F n ω (e' n k) := fun n =>
    measurable_pi_iff.2 fun k => measurable_rowvR n (e' n k)
  have hsqc : Continuous fun x : WithLp 2 ((PiLp 2 fun _ : Fin m => EuclideanSpace ℝ K) ×
      (PiLp 2 fun _ : Fin m' => EuclideanSpace ℝ K)) => ‖x‖ ^ 2 := by fun_prop
  have hmy := fun n => tup_sq (P := Pn PL PR n) (y := fun ω j => rowv F n ω (e n j))
    fun j => (rowv_sq S n (e n j)).1
  have hmz := fun n => tup_sq (P := Pn PL PR n) (y := fun ω k => rowvR F n ω (e' n k))
    fun k => (rowvR_sq S n (e' n k)).1
  have h := W2.tendsto_integral_subquad (seq_chaosLR_weak S e he e' he')
    (H := m * (1 + MG (F 0) PL PR) + m' * ((Q 0).α * (1 + MG (F 0) PL PR)))
    (fun n => (integrable_tup2PM (hy n) (hz n) hsqc).2 (by
      simp_rw [norm_sq_tup2]; exact (hmy n).1.add (hmz n).1))
    (fun n => by
      rw [integral_tup2PM (hy n) (hz n) hsqc]
      simp_rw [norm_sq_tup2]
      rw [integral_add (hmy n).1 (hmz n).1, (hmy n).2, (hmz n).2]
      have a1 : ∑ j, ∫ ω, ‖rowv F n ω (e n j)‖ ^ 2 ∂(Pn PL PR n) ≤ m * (1 + MG (F 0) PL PR) := by
        calc _ ≤ ∑ _j : Fin m, (1 + MG (F 0) PL PR) := sum_le_sum fun j _ => (rowv_sq S n (e n j)).2
          _ = _ := by simp <;> ring
      have a2 : ∑ k, ∫ ω, ‖rowvR F n ω (e' n k)‖ ^ 2 ∂(Pn PL PR n) ≤
          m' * ((Q 0).α * (1 + MG (F 0) PL PR)) := by
        calc _ ≤ ∑ _k : Fin m', (Q 0).α * (1 + MG (F 0) PL PR) :=
              sum_le_sum fun k _ => (rowvR_sq S n (e' n k)).2
          _ = _ := by simp <;> ring
      linarith)
    (integrable_sq_pi2Law _ _ (integrable_sq_of_one_add (integrable_sq_rowLaw FL (F 0).C₀.QR PL S.hg4L))
      (integrable_sq_of_one_add (integrable_sq_rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR S.hg4R)) m m')
    hΦ hsq
  simp_rw [integral_tup2PM (hy _) (hz _) hΦ] at h
  exact h

end SeqLR

section PairLR

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ΞL ΞR : Type*} [NormedAddCommGroup ΞL] [InnerProductSpace ℝ ΞL] [FiniteDimensional ℝ ΞL]
  [NormedAddCommGroup ΞR] [InnerProductSpace ℝ ΞR] [FiniteDimensional ℝ ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [BorelSpace ΞL] [BorelSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  {ι κ Λ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, Fintype (Λ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  {N : ℕ → ℕ} {Q : ∀ n, Consts (ι n) (κ n)}
  {F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)} {PL : Measure ΞL} {PR : Measure ΞR}
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

lemma exch2_pairs (n : ℕ) : Exch2 (Pn PL PR n) (pairv F n) (pairvR F n) := fun σ τ =>
  exch2_of_mp ((F n).mp_permΩ PL PR σ τ) (measurable_pi_iff.2 fun i => measurable_pairv n i)
    (measurable_pi_iff.2 fun j => measurable_pairvR n j) σ τ
    (fun ω => funext fun i => by
      simp only [pairv, Function.comp]
      congr 2
      exact congrFun ((F n).rowAll_perm σ τ ω) (Sum.inl i))
    (fun ω => funext fun j => by
      simp only [pairvR, Function.comp]
      congr 2
      exact congrFun ((F n).rowAll_perm σ τ ω) (Sum.inr j))

/-- **`cor:chaos` with the row inputs, jointly for `L`- and `R`-rows**: the law of
`((ξ_{e_n j}, ℓ_{e_n j}(x₁))_{j ≤ m}, (ς_{e'_n k}, ρ_{e'_n k}(x₁))_{k ≤ m'})` converges weakly to
`Law(ξ, ℓ*)^{⊗m} ⊗ Law(ς, ρ*)^{⊗m'}`. -/
theorem seq_chaosJLR_weak (S : SeqHyp F PL PR) {m m' : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n)) :
    Tendsto (fun n => W2.tup2PM (Pn PL PR n) (fun ω j => pairv F n ω (e n j))
        (fun ω k => pairvR F n ω (e' n k)))
      atTop (𝓝 (W2.pi2PM (jlawE FL (F 0).C₀.QR PL) (jlawER FR ((Q 0).α • (F 0).C₀.QL) PR) m m')) :=
  W2.chaos2_weak (fun n => inferInstance) (pairv F) (pairvR F) (fun n i => measurable_pairv n i)
    (fun n j => measurable_pairvR n j) exch2_pairs S.hn S.hp
    (fun g M hg hM => convP_pairv S g M hg hM) (fun g M hg hM => convP_pairvR S g M hg hM) e he e' he'

/-- **`cor:chaos` with the row inputs, jointly for `L`- and `R`-rows, bounded test functions continuous a.e.** -/
theorem seq_chaosJLR_aecont (S : SeqHyp F PL PR) {m m' : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (ΞL × EuclideanSpace ℝ K)) ×
      (PiLp 2 fun _ : Fin m' => WithLp 2 (ΞR × EuclideanSpace ℝ K))) → ℝ)
    (hΦm : Measurable Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M)
    (hc : ∀ᵐ x ∂(pi2Law (jlawE FL (F 0).C₀.QR PL) (jlawER FR ((Q 0).α • (F 0).C₀.QL) PR) m m'),
      ContinuousAt Φ x) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 (toLp 2 fun j => pairv F n ω (e n j),
        toLp 2 fun k => pairvR F n ω (e' n k))) ∂(Pn PL PR n)) atTop
      (𝓝 (∫ x, Φ x ∂(pi2Law (jlawE FL (F 0).C₀.QR PL) (jlawER FR ((Q 0).α • (F 0).C₀.QL) PR) m m'))) :=
  W2.chaos2_aecont (fun n => inferInstance) (pairv F) (pairvR F) (fun n i => measurable_pairv n i)
    (fun n j => measurable_pairvR n j) exch2_pairs S.hn S.hp
    (fun g M hg hM => convP_pairv S g M hg hM) (fun g M hg hM => convP_pairvR S g M hg hM) e he e' he'
    Φ hΦm hM hc

/-- **`cor:chaos` with the row inputs, jointly for `L`- and `R`-rows, subquadratic growth** (`E‖ξ‖², E‖ς‖² < ∞`). -/
theorem seq_chaosJLR_subquad (S : SeqHyp F PL PR) (hξ : Integrable (fun x : ΞL => ‖x‖ ^ 2) PL)
    (hς : Integrable (fun x : ΞR => ‖x‖ ^ 2) PR) {m m' : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (ΞL × EuclideanSpace ℝ K)) ×
      (PiLp 2 fun _ : Fin m' => WithLp 2 (ΞR × EuclideanSpace ℝ K))) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 (toLp 2 fun j => pairv F n ω (e n j),
        toLp 2 fun k => pairvR F n ω (e' n k))) ∂(Pn PL PR n)) atTop
      (𝓝 (∫ x, Φ x ∂(pi2Law (jlawE FL (F 0).C₀.QR PL) (jlawER FR ((Q 0).α • (F 0).C₀.QL) PR) m m'))) := by
  have hy : ∀ n, Measurable fun ω j => pairv F n ω (e n j) := fun n =>
    measurable_pi_iff.2 fun j => measurable_pairv n (e n j)
  have hz : ∀ n, Measurable fun ω k => pairvR F n ω (e' n k) := fun n =>
    measurable_pi_iff.2 fun k => measurable_pairvR n (e' n k)
  have hsqc : Continuous fun x : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (ΞL × EuclideanSpace ℝ K)) ×
      (PiLp 2 fun _ : Fin m' => WithLp 2 (ΞR × EuclideanSpace ℝ K))) => ‖x‖ ^ 2 := by fun_prop
  have hmy := fun n => tup_sq (P := Pn PL PR n) (y := fun ω j => pairv F n ω (e n j))
    fun j => (pairv_sq S hξ n (e n j)).1
  have hmz := fun n => tup_sq (P := Pn PL PR n) (y := fun ω k => pairvR F n ω (e' n k))
    fun k => (pairvR_sq S hς n (e' n k)).1
  have h := W2.tendsto_integral_subquad (seq_chaosJLR_weak S e he e' he')
    (H := m * (∫ x, ‖x‖ ^ 2 ∂PL + (1 + MG (F 0) PL PR)) +
      m' * (∫ x, ‖x‖ ^ 2 ∂PR + (Q 0).α * (1 + MG (F 0) PL PR)))
    (fun n => (integrable_tup2PM (hy n) (hz n) hsqc).2 (by
      simp_rw [norm_sq_tup2]; exact (hmy n).1.add (hmz n).1))
    (fun n => by
      rw [integral_tup2PM (hy n) (hz n) hsqc]
      simp_rw [norm_sq_tup2]
      rw [integral_add (hmy n).1 (hmz n).1, (hmy n).2, (hmz n).2]
      have a1 : ∑ j, ∫ ω, ‖pairv F n ω (e n j)‖ ^ 2 ∂(Pn PL PR n) ≤
          m * (∫ x, ‖x‖ ^ 2 ∂PL + (1 + MG (F 0) PL PR)) := by
        calc _ ≤ ∑ _j : Fin m, (∫ x, ‖x‖ ^ 2 ∂PL + (1 + MG (F 0) PL PR)) :=
              sum_le_sum fun j _ => (pairv_sq S hξ n (e n j)).2
          _ = _ := by simp <;> ring
      have a2 : ∑ k, ∫ ω, ‖pairvR F n ω (e' n k)‖ ^ 2 ∂(Pn PL PR n) ≤
          m' * (∫ x, ‖x‖ ^ 2 ∂PR + (Q 0).α * (1 + MG (F 0) PL PR)) := by
        calc _ ≤ ∑ _k : Fin m', (∫ x, ‖x‖ ^ 2 ∂PR + (Q 0).α * (1 + MG (F 0) PL PR)) :=
              sum_le_sum fun k _ => (pairvR_sq S hς n (e' n k)).2
          _ = _ := by simp <;> ring
      linarith)
    (integrable_sq_pi2Law _ _ (integrable_sq_jlawE S hξ) (integrable_sq_jlawER S hς) m m') hΦ hsq
  simp_rw [integral_tup2PM (hy _) (hz _) hΦ] at h
  exact h

end PairLR

end FrozenCGMT.Bridge
