/-
**`cor:chaos` (propagation of chaos), for product test functions.**

Let `Y_n = (Y_{n,i})_{i ∈ ι_n}` be exchangeable random rows (the law of `Y_n ∘ σ` is that of `Y_n` for every
permutation `σ`), with `|ι_n| → ∞`, and suppose `∫ φ dμ̂_n → ∫ φ dμ` in probability for the empirical law
`μ̂_n = |ι_n|⁻¹ Σ_i δ_{Y_{n,i}}` and every bounded test function `φ` used below. Then for every fixed `m`, all
injective `e_n : Fin m → ι_n` and bounded measurable `φ_0, …, φ_{m−1}`,
`E Π_j φ_j(Y_{n, e_n j}) → Π_j ∫ φ_j dμ` (`chaos`): any fixed set of rows becomes asymptotically i.i.d. with law `μ`.

The proof is the paper's: by exchangeability the left side is the expectation of the average over injective
index tuples; this differs from `Π_j ∫ φ_j dμ̂_n` by at most `2M^m (1 − n^{\underline m}/n^m)` (`avg_inj_close`);
and `Π_j ∫ φ_j dμ̂_n → Π_j ∫ φ_j dμ` in probability and in `L¹`.
-/
import FrozenCGMT.W2.AsympR

open MeasureTheory Filter Topology Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.W2

/-! ### Injective index tuples -/

section Comb

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The injective maps `Fin m → α`. -/
def injF (m : ℕ) : Finset (Fin m → α) := univ.filter Function.Injective

lemma card_injF (m : ℕ) : (injF (α := α) m).card = (Fintype.card α).descFactorial m := by
  rw [injF, ← Fintype.card_subtype,
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Fintype.card_embedding_eq,
    Fintype.card_fin]

lemma abs_prod_le {m : ℕ} (a : Fin m → ℝ) {M : ℝ} (hM : ∀ j, |a j| ≤ M) : |∏ j, a j| ≤ M ^ m := by
  rw [Finset.abs_prod]
  calc ∏ j, |a j| ≤ ∏ _j : Fin m, M := by gcongr with j; exact hM j
    _ = M ^ m := by simp

/-- **Averages over injective tuples are close to products of averages.** -/
theorem avg_inj_close {S : Type*} {m : ℕ} (hm : m ≤ Fintype.card α) (y : α → S) (φ : Fin m → S → ℝ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ j x, |φ j x| ≤ M) :
    |((Fintype.card α).descFactorial m : ℝ)⁻¹ * ∑ f ∈ injF m, ∏ j, φ j (y (f j)) -
        ∏ j, ((Fintype.card α : ℝ)⁻¹ * ∑ i, φ j (y i))| ≤
      2 * M ^ m * (1 - ((Fintype.card α).descFactorial m : ℝ) / (Fintype.card α : ℝ) ^ m) := by
  set n := Fintype.card α
  set D : ℝ := (n.descFactorial m : ℝ)
  set Nn : ℝ := (n : ℝ) ^ m
  have hDpos : 0 < D := by
    simp only [D]; exact_mod_cast Nat.descFactorial_pos.2 hm
  have hDN : D ≤ Nn := by simp only [D, Nn]; exact_mod_cast Nat.descFactorial_le_pow n m
  have hNpos : 0 < Nn := lt_of_lt_of_le hDpos hDN
  set T : (Fin m → α) → ℝ := fun f => ∏ j, φ j (y (f j))
  have hT : ∀ f, |T f| ≤ M ^ m := fun f => abs_prod_le _ fun j => hM j _
  -- the product of averages is the average over all tuples
  have hA : ∏ j, ((n : ℝ)⁻¹ * ∑ i, φ j (y i)) = Nn⁻¹ * ∑ f, T f := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
      ← sum_prod_piFinset, Fintype.piFinset_univ]
  have hsplit : ∑ f, T f = ∑ f ∈ injF m, T f + ∑ f ∈ univ.filter (fun f : Fin m → α => ¬ Function.Injective f), T f :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hcard_all : ((univ : Finset (Fin m → α)).card : ℝ) = Nn := by
    simp [Nn, n, Fintype.card_fun]
  have hcard_inj : ((injF (α := α) m).card : ℝ) = D := by rw [card_injF]
  have hcard_non : ((univ.filter (fun f : Fin m → α => ¬ Function.Injective f)).card : ℝ) = Nn - D := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → α))) (p := Function.Injective)
    rw [← hcard_all, ← hcard_inj, injF, ← this]; push_cast; ring
  have hbi : |∑ f ∈ injF m, T f| ≤ D * M ^ m := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ f ∈ injF m, |T f| ≤ ∑ _f ∈ injF (α := α) m, M ^ m := sum_le_sum fun f _ => hT f
      _ = D * M ^ m := by rw [sum_const, nsmul_eq_mul, hcard_inj]
  have hbn : |∑ f ∈ univ.filter (fun f : Fin m → α => ¬ Function.Injective f), T f| ≤ (Nn - D) * M ^ m := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _f ∈ univ.filter (fun f : Fin m → α => ¬ Function.Injective f), M ^ m := sum_le_sum fun f _ => hT f
      _ = (Nn - D) * M ^ m := by rw [sum_const, nsmul_eq_mul, hcard_non]
  rw [hA, hsplit]
  set I := ∑ f ∈ injF m, T f
  set J := ∑ f ∈ univ.filter (fun f : Fin m → α => ¬ Function.Injective f), T f
  have e : D⁻¹ * I - Nn⁻¹ * (I + J) = (D⁻¹ - Nn⁻¹) * I - Nn⁻¹ * J := by ring
  rw [e]
  have hinv : 0 ≤ D⁻¹ - Nn⁻¹ := sub_nonneg.2 (inv_anti₀ hDpos hDN)
  have hMm : 0 ≤ M ^ m := pow_nonneg hM0 m
  calc |(D⁻¹ - Nn⁻¹) * I - Nn⁻¹ * J| ≤ |(D⁻¹ - Nn⁻¹) * I| + |Nn⁻¹ * J| := abs_sub _ _
    _ = (D⁻¹ - Nn⁻¹) * |I| + Nn⁻¹ * |J| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hinv, abs_of_pos (inv_pos.2 hNpos)]
    _ ≤ (D⁻¹ - Nn⁻¹) * (D * M ^ m) + Nn⁻¹ * ((Nn - D) * M ^ m) :=
        add_le_add (mul_le_mul_of_nonneg_left hbi hinv)
          (mul_le_mul_of_nonneg_left hbn (inv_pos.2 hNpos).le)
    _ = 2 * M ^ m * (1 - D / Nn) := by field_simp; ring

end Comb

/-! ### Exchangeability -/

section Exch

variable {α S Ω : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace S] [MeasurableSpace Ω]

/-- Rows `Y` are **exchangeable** if the law of `Y ∘ σ` is that of `Y` for every permutation `σ`. -/
def Exch (P : Measure Ω) (Y : Ω → α → S) : Prop :=
  ∀ σ : Equiv.Perm α, P.map (fun ω => Y ω ∘ σ) = P.map Y

/-- A permutation carrying one injective tuple to another. -/
lemma exists_perm_comp {m : ℕ} {f g : Fin m → α} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : Equiv.Perm α, ∀ j, σ (f j) = g j := by
  classical
  let e : {x // x ∈ Set.range f} ≃ {x // x ∈ Set.range g} :=
    (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e.extendSubtype, fun j => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (f j) (Set.mem_range_self j)]
  simp [e, Equiv.ofInjective_symm_apply]

/-- **Exchangeability**: the expectation of `Π_j φ_j(Y_{f j})` does not depend on the injective tuple `f`. -/
theorem exch_integral {P : Measure Ω} {Y : Ω → α → S} (hY : ∀ i, Measurable fun ω => Y ω i)
    (hex : Exch P Y) {m : ℕ} (φ : Fin m → S → ℝ) (hφ : ∀ j, Measurable (φ j)) {f g : Fin m → α}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∫ ω, ∏ j, φ j (Y ω (f j)) ∂P = ∫ ω, ∏ j, φ j (Y ω (g j)) ∂P := by
  obtain ⟨σ, hσ⟩ := exists_perm_comp hf hg
  have hYm : Measurable Y := measurable_pi_iff.2 hY
  have hYσ : Measurable fun ω => Y ω ∘ σ := measurable_pi_iff.2 fun i => hY (σ i)
  set Fn : (α → S) → ℝ := fun y => ∏ j, φ j (y (f j))
  have hF : Measurable Fn := Finset.measurable_prod _ fun j _ => (hφ j).comp (measurable_pi_apply _)
  have h1 : ∫ ω, Fn (Y ω ∘ σ) ∂P = ∫ ω, Fn (Y ω) ∂P := by
    rw [← integral_map hYσ.aemeasurable hF.aestronglyMeasurable, hex σ,
      integral_map hYm.aemeasurable hF.aestronglyMeasurable]
  simp only [Fn, Function.comp, hσ] at h1
  exact h1.symm

end Exch

/-! ### Convergence in probability and in `L¹` of bounded variables -/

section L1

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}

lemma tendsto_integral_abs (hP : ∀ n, IsProbabilityMeasure (P n)) (Z : ∀ n, Ω n → ℝ)
    (hZ : ∀ n, Measurable (Z n)) {B : ℝ} (hB : ∀ n ω, |Z n ω| ≤ B)
    (h : ∀ t : ℝ, 0 < t → Tendsto (fun n => P n {ω | t ≤ |Z n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |Z n ω| ∂(P n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hl := h (ε / 2) (by linarith)
  rw [ENNReal.tendsto_nhds_zero] at hl
  have hB0 : ∀ n ω, 0 ≤ B := fun n ω => (abs_nonneg _).trans (hB n ω)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hl (ENNReal.ofReal (ε / (4 * (|B| + 1)))) (ENNReal.ofReal_pos.2 (by positivity)))
  refine ⟨N, fun n hn => ?_⟩
  have := hP n
  set A := {ω | ε / 2 ≤ |Z n ω|}
  have hA : MeasurableSet A := measurableSet_le measurable_const (hZ n).abs
  have hpt : ∀ ω, |Z n ω| ≤ ε / 2 + A.indicator (fun _ => |B|) ω := fun ω => by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]; linarith [hB n ω, le_abs_self B]
    · rw [Set.indicator_of_notMem hω]; simp only [A, Set.mem_setOf_eq, not_le] at hω; linarith
  have iZ : Integrable (fun ω => |Z n ω|) (P n) := (integrable_const |B|).mono' (hZ n).abs.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_abs]; exact (hB n ω).trans (le_abs_self B))
  have hPA : (P n A).toReal ≤ ε / (4 * (|B| + 1)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hN n hn)
  have hint : ∫ ω, |Z n ω| ∂(P n) ≤ ε / 2 + |B| * (P n A).toReal := by
    calc ∫ ω, |Z n ω| ∂(P n) ≤ ∫ ω, (ε / 2 + A.indicator (fun _ => |B|) ω) ∂(P n) :=
          integral_mono iZ ((integrable_const _).add ((integrable_const _).indicator hA)) hpt
      _ = ε / 2 + |B| * (P n A).toReal := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hA), integral_indicator hA]
          simp [Measure.real, mul_comm]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => abs_nonneg _)]
  have : |B| * (P n A).toReal ≤ ε / 4 := by
    calc |B| * (P n A).toReal ≤ (|B| + 1) * (ε / (4 * (|B| + 1))) :=
          mul_le_mul (by linarith) hPA ENNReal.toReal_nonneg (by positivity)
      _ = ε / 4 := by field_simp
  linarith

/-- `|Π a − Π b| ≤ M^m Σ |a_j − b_j|` when `|a_j|, |b_j| ≤ M` and `M ≥ 1`. -/
lemma abs_prod_sub_prod_le {m : ℕ} (a b : Fin m → ℝ) {M : ℝ} (hM1 : 1 ≤ M) (ha : ∀ j, |a j| ≤ M)
    (hb : ∀ j, |b j| ≤ M) : |∏ j, a j - ∏ j, b j| ≤ M ^ m * ∑ j, |a j - b j| := by
  have key : ∀ s : Finset (Fin m), |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ M ^ s.card * ∑ j ∈ s, |a j - b j| := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [prod_insert hi, prod_insert hi, sum_insert hi, card_insert_of_notMem hi]
      have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
          a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j := by ring
      have hbs : |∏ j ∈ s, b j| ≤ M ^ s.card := by
        rw [Finset.abs_prod]
        calc ∏ j ∈ s, |b j| ≤ ∏ _j ∈ s, M := by gcongr with j; exact hb j
          _ = M ^ s.card := by simp
      have hM0 : 0 ≤ M := by linarith
      have hpow : M ^ s.card ≤ M ^ (s.card + 1) := pow_le_pow_right₀ hM1 (Nat.le_succ _)
      have hS : 0 ≤ ∑ j ∈ s, |a j - b j| := sum_nonneg fun j _ => abs_nonneg _
      rw [e]
      calc |a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j|
          ≤ |a i| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| + |a i - b i| * |∏ j ∈ s, b j| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ M * (M ^ s.card * ∑ j ∈ s, |a j - b j|) + |a i - b i| * M ^ s.card :=
            add_le_add (mul_le_mul (ha i) ih (abs_nonneg _) hM0)
              (mul_le_mul_of_nonneg_left hbs (abs_nonneg _))
        _ ≤ M ^ (s.card + 1) * (|a i - b i| + ∑ j ∈ s, |a j - b j|) := by
            have h := mul_le_mul_of_nonneg_left hpow (abs_nonneg (a i - b i))
            rw [pow_succ] at h ⊢
            nlinarith [h]
  simpa using key univ

end L1

/-! ### Propagation of chaos -/

section Chaos

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  [MeasurableSingletonClass S]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]

lemma tendsto_descFactorial_ratio (m : ℕ) {n : ℕ → ℕ} (hn : Tendsto (fun k => (n k : ℝ)) atTop atTop) :
    Tendsto (fun k => ((n k).descFactorial m : ℝ) / (n k : ℝ) ^ m) atTop (𝓝 1) := by
  have hlow : Tendsto (fun k => (1 - (m : ℝ) / n k) ^ m) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (m:ℝ))).div_atTop hn)).pow m
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hn.eventually_ge_atTop (m + 1)] with k hk
    have hpos : (0 : ℝ) < n k := by linarith
    have hmk : m ≤ n k := by exact_mod_cast (by linarith : (m : ℝ) ≤ n k)
    have h1 : ((n k + 1 - m : ℕ) : ℝ) ^ m ≤ ((n k).descFactorial m : ℝ) := by
      exact_mod_cast Nat.pow_sub_le_descFactorial (n k) m
    have h2 : ((n k : ℝ) - m) ≤ ((n k + 1 - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have h3 : 0 ≤ (n k : ℝ) - m := by linarith
    rw [le_div_iff₀ (pow_pos hpos m), ← mul_pow,
      show (1 - (m : ℝ) / n k) * n k = n k - m by field_simp]
    exact (pow_le_pow_left₀ h3 h2 m).trans h1
  · filter_upwards [hn.eventually_gt_atTop 0] with k hk
    rw [div_le_one (pow_pos hk m)]
    exact_mod_cast Nat.descFactorial_le_pow (n k) m

/-- **`cor:chaos`, product test functions.** -/
theorem chaos (hP : ∀ n, IsProbabilityMeasure (P n)) (Y : ∀ n, Ω n → ι n → S)
    (hY : ∀ n i, Measurable fun ω => Y n ω i) (hex : ∀ n, Exch (P n) (Y n))
    (hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop)
    {μ : Measure S} [IsProbabilityMeasure μ] {m : ℕ} (φ : Fin m → S → ℝ) (hφ : ∀ j, Measurable (φ j))
    {M : ℝ} (hM : ∀ j x, |φ j x| ≤ M)
    (hconv : ∀ j, ConvP P (fun n ω => Bridge.empM (Y n ω)) μ (φ j))
    (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => ∫ ω, ∏ j, φ j (Y n ω (e n j)) ∂(P n)) atTop (𝓝 (∏ j, ∫ x, φ j x ∂μ)) := by
  set M' := max M 1
  have hM' : 1 ≤ M' := le_max_right _ _
  have hM'0 : 0 ≤ M' := by linarith
  have hφ' : ∀ j x, |φ j x| ≤ M' := fun j x => (hM j x).trans (le_max_left _ _)
  set b : Fin m → ℝ := fun j => ∫ x, φ j x ∂μ
  set nn : ℕ → ℕ := fun n => Fintype.card (ι n)
  -- the empirical averages
  set a : ∀ n, Ω n → Fin m → ℝ := fun n ω j => (nn n : ℝ)⁻¹ * ∑ i, φ j (Y n ω i)
  have hbnd : ∀ (ρ : Measure S) [IsProbabilityMeasure ρ] (j : Fin m), |∫ x, φ j x ∂ρ| ≤ M' := by
    intro ρ _ j
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ x, |φ j x| ∂ρ ≤ ∫ _x, M' ∂ρ :=
          integral_mono ((integrable_const M').mono' (hφ j).aestronglyMeasurable
            (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hφ' j x)).abs (integrable_const _)
            (fun x => hφ' j x)
      _ = M' := by simp
  have ha_eq : ∀ n ω j, a n ω j = ∫ x, φ j x ∂(Bridge.empM (Y n ω)) := fun n ω j => by
    rw [Bridge.integral_empM]
  have hab : ∀ n ω j, |a n ω j| ≤ M' := fun n ω j => by
    rw [ha_eq]; haveI := Bridge.empM_prob (Y n ω); exact hbnd _ j
  have hbb : ∀ j, |b j| ≤ M' := fun j => hbnd μ j
  have ham : ∀ n j, Measurable fun ω => a n ω j := fun n j =>
    (Finset.measurable_sum _ fun i _ => (hφ j).comp (hY n i)).const_mul _
  -- `Π a → Π b` in probability
  set Z : ∀ n, Ω n → ℝ := fun n ω => ∏ j, a n ω j - ∏ j, b j
  have hZm : ∀ n, Measurable (Z n) := fun n =>
    (Finset.measurable_prod _ fun j _ => ham n j).sub_const _
  have hZb : ∀ n ω, |Z n ω| ≤ 2 * M' ^ m := fun n ω => by
    have h1 := abs_prod_le (a n ω) (hab n ω)
    have h2 := abs_prod_le b hbb
    exact (abs_sub _ _).trans (by linarith)
  have hZp : ∀ t : ℝ, 0 < t → Tendsto (fun n => P n {ω | t ≤ |Z n ω|}) atTop (𝓝 0) := by
    intro t ht
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      have : ∀ n, {ω | t ≤ |Z n ω|} = ∅ := fun n => by
        ext ω; simp only [Z, Finset.univ_eq_empty, Finset.prod_empty, sub_self, abs_zero,
          Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]; exact ht
      simp [this]
    set τ := t / (m * M' ^ m)
    have hτ : 0 < τ := by positivity
    have hsub : ∀ n, {ω | t ≤ |Z n ω|} ⊆ ⋃ j, {ω | τ ≤ |a n ω j - b j|} := fun n ω hω => by
      simp only [Set.mem_setOf_eq] at hω
      by_contra hc
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_le] at hc
      have hs : ∑ j, |a n ω j - b j| < ∑ _j : Fin m, τ :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, mem_univ _⟩ fun j _ => hc j
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      have hp := abs_prod_sub_prod_le (a n ω) b hM' (hab n ω) hbb
      have hMp : 0 < M' ^ m := pow_pos (by linarith) m
      have : (m : ℝ) * τ * M' ^ m = t := by simp only [τ]; field_simp
      nlinarith
    have hj : ∀ j, Tendsto (fun n => P n {ω | τ ≤ |a n ω j - b j|}) atTop (𝓝 0) := fun j => by
      have := hconv j τ hτ
      simpa only [← ha_eq] using this
    have hsum : Tendsto (fun n => ∑ j, P n {ω | τ ≤ |a n ω j - b j|}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (univ : Finset (Fin m)) fun j _ => hj j
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
      fun n => (measure_mono (hsub n)).trans (measure_iUnion_fintype_le _ _)
  have hL1 := tendsto_integral_abs hP Z hZm hZb hZp
  -- exchangeability: the left side is the expectation of the average over injective tuples
  set G : ∀ n, Ω n → ℝ := fun n ω =>
    ((nn n).descFactorial m : ℝ)⁻¹ * ∑ f ∈ injF m, ∏ j, φ j (Y n ω (f j))
  have hTi : ∀ n (f : Fin m → ι n), Integrable (fun ω => ∏ j, φ j (Y n ω (f j))) (P n) := fun n f => by
    haveI := hP n
    exact (integrable_const (M' ^ m)).mono'
      (Finset.measurable_prod _ fun j _ => (hφ j).comp (hY n (f j))).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_prod_le _ fun j => hφ' j _)
  have hG : ∀ n, m ≤ nn n → ∫ ω, G n ω ∂(P n) = ∫ ω, ∏ j, φ j (Y n ω (e n j)) ∂(P n) := fun n hmn => by
    have hD : ((nn n).descFactorial m : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.2 hmn).ne'
    simp only [G]
    rw [integral_const_mul, integral_finsetSum _ fun f _ => hTi n f]
    have hc : ∑ f ∈ injF m, ∫ ω, ∏ j, φ j (Y n ω (f j)) ∂(P n) =
        ∑ _f ∈ injF (α := ι n) m, ∫ ω, ∏ j, φ j (Y n ω (e n j)) ∂(P n) :=
      sum_congr rfl fun f hf => exch_integral (hY n) (hex n) φ hφ (Finset.mem_filter.1 hf).2 (he n)
    rw [hc]
    rw [sum_const, nsmul_eq_mul, card_injF, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
  -- the gap between `G` and `Π a`
  have hgap : ∀ n, m ≤ nn n → ∀ ω, |G n ω - ∏ j, a n ω j| ≤
      2 * M' ^ m * (1 - ((nn n).descFactorial m : ℝ) / (nn n : ℝ) ^ m) := fun n hmn ω =>
    avg_inj_close hmn (Y n ω) φ hM'0 hφ'
  have hrat := tendsto_descFactorial_ratio m (n := nn) hn
  have hgap0 : Tendsto (fun n => 2 * M' ^ m * (1 - ((nn n).descFactorial m : ℝ) / (nn n : ℝ) ^ m))
      atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).sub hrat
    simpa using this.const_mul (2 * M' ^ m)
  -- conclusion
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (by simpa using hgap0.add hL1)
  filter_upwards [hn.eventually_ge_atTop (m : ℝ)] with n hmn'
  have hmn : m ≤ nn n := by exact_mod_cast hmn'
  haveI := hP n
  rw [← hG n hmn, Real.norm_eq_abs]
  have iG : Integrable (G n) (P n) := (integrable_finsetSum _ fun f _ => hTi n f).const_mul _
  have iA : Integrable (fun ω => ∏ j, a n ω j) (P n) :=
    (integrable_const (M' ^ m)).mono' (Finset.measurable_prod _ fun j _ => ham n j).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_prod_le _ (hab n ω))
  have e1 : ∫ ω, G n ω ∂(P n) - ∏ j, b j =
      ∫ ω, (G n ω - ∏ j, a n ω j) ∂(P n) + ∫ ω, Z n ω ∂(P n) := by
    rw [integral_sub iG iA, integral_sub iA (integrable_const _)]
    simp
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_integral_le_integral_abs))
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |G n ω - ∏ j, a n ω j| ∂(P n) ≤
        ∫ _ω, 2 * M' ^ m * (1 - ((nn n).descFactorial m : ℝ) / (nn n : ℝ) ^ m) ∂(P n) :=
        integral_mono (iG.sub iA).abs (integrable_const _) (hgap n hmn)
    _ = _ := by simp

end Chaos

end FrozenCGMT.W2

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Consts)

section SeqChaos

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

lemma measurable_rowv (n : ℕ) (i : ι n) : Measurable fun ω => rowv F n ω i :=
  ((rowL (Sum.inl i)).continuous.comp ((F n).continuous_X.comp
    (continuous_fst.prodMk ((continuous_thS 1).comp continuous_snd)))).measurable

lemma measurable_rowvR (n : ℕ) (j : κ n) : Measurable fun ω => rowvR F n ω j :=
  ((rowL (Sum.inr j)).continuous.comp ((F n).continuous_X.comp
    (continuous_fst.prodMk ((continuous_thS 1).comp continuous_snd)))).measurable

/-- **`cor:chaos` along the sequence, `L`-rows**, conditional on the exchangeability of the rows
`(ℓ_i(x₁))_i` (the permutation symmetry of the problem, not formalised): for fixed `m`, injective `e_n`, and
bounded measurable `φ_j` that are continuous `Law(ℓ*)`-a.e.,
`E Π_j φ_j(ℓ_{e_n j}(x₁)) → Π_j E φ_j(ℓ*)`. -/
theorem seq_chaos (S : SeqHyp F PL PR) (hex : ∀ n, W2.Exch (Pn PL PR n) (rowv F n))
    {m : ℕ} (φ : Fin m → EuclideanSpace ℝ K → ℝ) (hφ : ∀ j, Measurable (φ j)) {M : ℝ}
    (hM : ∀ j x, |φ j x| ≤ M) (hc : ∀ j, ∀ᵐ x ∂(rowLaw FL (F 0).C₀.QR PL), ContinuousAt (φ j) x)
    (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => ∫ ω, ∏ j, φ j (rowv F n ω (e n j)) ∂(Pn PL PR n)) atTop
      (𝓝 (∏ j, ∫ x, φ j x ∂(rowLaw FL (F 0).C₀.QR PL))) :=
  W2.chaos (fun n => inferInstance) (rowv F) (fun n i => measurable_rowv n i) hex S.hn φ hφ hM
    (fun j => (seq_rowlaw_weak' S).2.2.1 (φ j) M (hφ j) (hM j) (hc j)) e he

/-- `p = n/α → ∞`. -/
lemma SeqHyp.hp (S : SeqHyp F PL PR) : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) atTop atTop := by
  refine (S.hn.atTop_div_const (Q 0).hα).congr fun n => ?_
  rw [(Q n).hnp, ← (S.hQ n).hα]
  field_simp [(Q n).hα.ne']

/-- **`cor:chaos` along the sequence, `R`-rows** (conditional on exchangeability of the `ρ_j(x₁)`). -/
theorem seq_chaosR (S : SeqHyp F PL PR) (hex : ∀ n, W2.Exch (Pn PL PR n) (rowvR F n))
    {m : ℕ} (φ : Fin m → EuclideanSpace ℝ K → ℝ) (hφ : ∀ j, Measurable (φ j)) {M : ℝ}
    (hM : ∀ j x, |φ j x| ≤ M)
    (hc : ∀ j, ∀ᵐ x ∂(rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR), ContinuousAt (φ j) x)
    (e : ∀ n, Fin m → κ n) (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => ∫ ω, ∏ j, φ j (rowvR F n ω (e n j)) ∂(Pn PL PR n)) atTop
      (𝓝 (∏ j, ∫ x, φ j x ∂(rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR))) :=
  W2.chaos (fun n => inferInstance) (rowvR F) (fun n j => measurable_rowvR n j) hex S.hp φ hφ hM
    (fun j => (seq_rowlawR_weak' S).2.2.1 (φ j) M (hφ j) (hM j) (hc j)) e he

end SeqChaos

end FrozenCGMT.Bridge
