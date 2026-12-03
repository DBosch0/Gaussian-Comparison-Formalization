/-
**`prop:mp`: the Marchenko–Pastur identities**, for every quadratic problem with centred row inputs (`mp_identities`)
and for the ridge action (`ridge_mp`). For every `s ∈ [0,1]` and `n/p = α ≥ 1`,

  `α⁻¹∫[H_s(√λ)⁻¹]_LL dμ + (1 − α⁻¹) A_{L,s}⁻¹ = χ⁰_L`,   `∫[H_s(√λ)⁻¹]_RR dμ = χ⁰_R`,

and the same averages of `H_s(√λ)⁻¹ B_s H_s(√λ)⁻¹` (with `A_{L,s}⁻¹B_{s,L}A_{L,s}⁻¹` for the uncoupled rows) are `Q_L`, `Q_R`.
Here `μ` is the Marchenko–Pastur law (`IsMP`, which exists and is unique: `mp_law`).

Both sides are the limit of the same annealed order parameter: `thm:main` (`annealed_tendsto`), and `prop:svd` with the
Marchenko–Pastur theorem (`stat_tendsto`).
-/
import FrozenCGMT.Ridge.Gram
import FrozenCGMT.Ridge.Action

open MeasureTheory RealInnerProductSpace Matrix Finset FrozenCGMT.Bridge FrozenCGMT.Gauss WithLp Filter Topology
  ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Ridge

open FrozenCGMT.Est (bd χL χR)

/-! ### Expectations of linear statistics -/

section Stat

variable {α : ℝ} (hα : 1 ≤ α) {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n) (hNM : ∀ n, (N n : ℝ) = α * M n)
  (hlim : Tendsto N atTop atTop) {K : Type*} [Fintype K] [DecidableEq K] [∀ n, Nonempty (Fin (M n))]

include hα hN hNM hlim

/-- **The mean of a linear statistic converges** to its value at the Marchenko–Pastur law. -/
theorem stat_tendsto {μ : ProbabilityMeasure ℝ≥0} (hμ : IsMP α (μ : Measure ℝ≥0)) (f : ℝ≥0 →ᵇ ℝ) (r c : ℝ)
    (Y : ∀ n, (Fin (NC (Fin (N n)) (Fin (M n)) K + 1) → ℝ) → ℝ) (hYc : ∀ n, Continuous (Y n))
    (hY : ∀ n g, Y n g = r * ∫ l, f l ∂(esd (Xg g) : Measure ℝ≥0) + c) :
    Tendsto (fun n => ∫ g, Y n g ∂(gaussPi (NC (Fin (N n)) (Fin (M n)) K + 1))) atTop
      (𝓝 (r * ∫ l, f l ∂(μ : Measure ℝ≥0) + c)) := by
  have hb : ∀ ν : ProbabilityMeasure ℝ≥0, |∫ l, f l ∂(ν : Measure ℝ≥0)| ≤ ‖f‖ := fun ν => by
    have h := norm_integral_le_of_norm_le_const (μ := (ν : Measure ℝ≥0))
      (Eventually.of_forall fun l => f.norm_coe_le_norm l)
    simpa using h
  have hd : ∀ n g, |Y n g - (r * ∫ l, f l ∂(μ : Measure ℝ≥0) + c)| =
      |r| * |∫ l, f l ∂(esd (Xg g) : Measure ℝ≥0) - ∫ l, f l ∂(μ : Measure ℝ≥0)| := fun n g => by
    rw [hY, ← abs_mul]; congr 1; ring
  have hC : 0 ≤ |r| * (2 * ‖f‖) := by positivity
  have hbad : ∀ n g, |Y n g - (r * ∫ l, f l ∂(μ : Measure ℝ≥0) + c)| ≤
      |r| * (2 * ‖f‖) * (1 + (1 * 0 + 0 / 1)) := fun n g => by
    rw [hd]
    have h1 := hb (esd (Xg g))
    have h2 := hb μ
    have h3 := abs_sub (∫ l, f l ∂(esd (Xg g) : Measure ℝ≥0)) (∫ l, f l ∂(μ : Measure ℝ≥0))
    have := mul_le_mul_of_nonneg_left (h3.trans (add_le_add h1 h2)) (abs_nonneg r)
    linarith
  have hYi : ∀ n, Integrable (Y n) (gaussPi (NC (Fin (N n)) (Fin (M n)) K + 1)) := fun n =>
    Integrable.of_bound (hYc n).aestronglyMeasurable (|r| * ‖f‖ + |c|) (Eventually.of_forall fun g => by
      rw [hY, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _))
  rw [Metric.tendsto_nhds]
  intro ε hε
  set τ := ε / (2 * (|r| + 1))
  have hτ : 0 < τ := by positivity
  set ε' := ε / (4 * (|r| * (2 * ‖f‖) + 1))
  have hε' : 0 < ε' := by positivity
  have hmp := marchenko_pastur hα hN hNM hlim hμ f hτ
  filter_upwards [hmp.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε'))] with n hn
  set E : Set (Fin (N n) × Fin (M n) → ℝ) :=
    {G | τ ≤ |∫ l, f l ∂(esd (Xc G) : Measure ℝ≥0) - ∫ l, f l ∂(μ : Measure ℝ≥0)|}
  set P := gaussPi (NC (Fin (N n)) (Fin (M n)) K + 1)
  have hPE : P (Gc ⁻¹' E) ≤ ENNReal.ofReal ε' := (mp_preimage_le mp_Gc E).trans hn
  have hPB : P.real (toMeasurable P (Gc ⁻¹' E)) ≤ ε' := by
    refine ENNReal.toReal_le_of_le_ofReal hε'.le ?_
    rw [measure_toMeasurable]; exact hPE
  have hgood : ∀ g ∉ toMeasurable P (Gc ⁻¹' E),
      |Y n g - (r * ∫ l, f l ∂(μ : Measure ℝ≥0) + c)| ≤ |r| * τ := fun g hg => by
    rw [hd]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    by_contra h
    exact hg (subset_toMeasurable _ _ (not_le.1 h).le)
  have h := anneal_bound (P := P) (h4 := fun _ => 0) (by positivity) hC one_pos le_rfl (hYi n)
    (integrable_const 0) (fun _ => le_rfl) (measurableSet_toMeasurable _ _) hgood (hbad n)
  rw [Real.dist_eq]
  simp only [integral_zero, mul_zero, add_zero, zero_div, mul_one] at h
  refine lt_of_le_of_lt h ?_
  have t1 : |r| * τ ≤ ε / 2 := by
    calc |r| * τ ≤ (|r| + 1) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.le
      _ = ε / 2 := by simp only [τ]; field_simp
  have t2 : |r| * (2 * ‖f‖) * P.real (toMeasurable P (Gc ⁻¹' E)) ≤ ε / 4 := by
    calc |r| * (2 * ‖f‖) * P.real (toMeasurable P (Gc ⁻¹' E)) ≤ (|r| * (2 * ‖f‖) + 1) * ε' :=
          mul_le_mul (by linarith) hPB measureReal_nonneg (by positivity)
      _ = ε / 4 := by simp only [ε']; field_simp
  linarith

end Stat

/-! ### Sizes -/

section Sizes

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (Q : Est.Consts ι κ)

/-- The scalars of `Q` at the sizes `(n(m+1), p(m+1))`. -/
noncomputable def finQ (m : ℕ) :
    Est.Consts (Fin (Fintype.card ι * (m + 1))) (Fin (Fintype.card κ * (m + 1))) where
  μ := Q.μ
  c₃ := Q.c₃
  c₄ := Q.c₄
  π₀ := Q.π₀
  φ₁ := Q.φ₁
  φ₂ := Q.φ₂
  α := Q.α
  hμ := Q.hμ
  hc₃ := Q.hc₃
  hc₄ := Q.hc₄
  hπ₀ := Q.hπ₀
  hφ₁ := Q.hφ₁
  hφ₂ := Q.hφ₂
  hα := Q.hα
  hnp := by
    simp only [Fintype.card_fin, Nat.cast_mul]
    rw [Q.hnp]; ring
  hn := by
    simp only [Fintype.card_fin, Nat.cast_mul]
    have h1 : (1:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    nlinarith [Q.hn]

lemma finQ_same (m : ℕ) : SameScalars (finQ Q m) Q := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

include Q in
lemma finN_pos (m : ℕ) : 1 ≤ Fintype.card ι * (m + 1) := by
  have h : 1 ≤ Fintype.card ι := by exact_mod_cast Q.hn
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))

lemma finN_eq (m : ℕ) :
    ((Fintype.card ι * (m + 1) : ℕ) : ℝ) = Q.α * ((Fintype.card κ * (m + 1) : ℕ) : ℝ) := by
  have h : (Fintype.card (Fin (Fintype.card ι * (m + 1))) : ℝ) =
      Q.α * Fintype.card (Fin (Fintype.card κ * (m + 1))) := (finQ Q m).hnp
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact h

include Q in
lemma finN_tendsto : Tendsto (fun m => Fintype.card ι * (m + 1)) atTop atTop := by
  have h : 1 ≤ Fintype.card ι := by exact_mod_cast Q.hn
  exact tendsto_atTop_mono (fun m => by
    show m ≤ _
    nlinarith) tendsto_id

/-- **The Marchenko–Pastur law of the ratio `α = n/p ≥ 1` exists and is unique.** -/
theorem mp_law (hα : 1 ≤ Q.α) : ∃! μ : ProbabilityMeasure ℝ≥0, IsMP Q.α (μ : Measure ℝ≥0) := by
  obtain ⟨μ, hμ⟩ := mp_exists hα (finN_pos Q) (finN_eq Q) (finN_tendsto Q)
  exact ⟨μ, hμ, fun ν hν => Subtype.ext (IsMP.unique (μ := (ν : Measure ℝ≥0)) (ν := (μ : Measure ℝ≥0)) Q.hα hν hμ)⟩

end Sizes

/-! ### `prop:mp` -/

section Ident

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  [Nonempty K] {ΞL ΞR : Type*} [NormedAddCommGroup ΞL] [NormedSpace ℝ ΞL] [NormedAddCommGroup ΞR]
  [NormedSpace ℝ ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL]
  [OpensMeasurableSpace ΞR] [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Est.Consts ι κ} {FL : QuadSide ΞL K} {FR : QuadSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR}
  (S : PopSol Q FL.toSide FR.toSide PL PR) (H : PopHyp Q FL.toSide FR.toSide PL PR)

/-- `H_s(√λ)⁻¹`, with `H_s(σ) = (A_{L,s}, √s σ; √s σ, A_{R,s})`. -/
noncomputable def Hinv (s : ℝ) (l : ℝ≥0) : Matrix (K ⊕ K) (K ⊕ K) ℝ := blk (ALs S s) (ARs S s) (√s * √(l : ℝ))

/-- `H_s(√λ)⁻¹ B_s H_s(√λ)⁻¹`. -/
noncomputable def HBH (s : ℝ) (l : ℝ≥0) : Matrix (K ⊕ K) (K ⊕ K) ℝ :=
  Hinv S s l * fromBlocks (BLs S s) 0 0 (BRs S s) * Hinv S s l

include H

lemma BDs (s : ℝ) : BD Q.μ FL.J (ALs S s) (ARs S s) := bd_path S H (sq_nonneg _)

/-- **`H_s(√λ)⁻¹` is the inverse of the `2k × 2k` block.** -/
theorem Hinv_spec (s : ℝ) (l : ℝ≥0) : Hs (ALs S s) (ARs S s) (√s * √(l : ℝ)) * Hinv S s l = 1 :=
  (BDs S H s).Hs_blk _

lemma continuous_Hinv (s : ℝ) : Continuous (Hinv S s) :=
  (BDs S H s).continuous_blk.comp (continuous_const.mul (Real.continuous_sqrt.comp NNReal.continuous_coe))

/-- The entries of `H_s(√λ)⁻¹` as bounded continuous functions. -/
noncomputable def fH (s : ℝ) (x y : K ⊕ K) : ℝ≥0 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun l => Hinv S s l x y)
    ((continuous_apply y).comp ((continuous_apply x).comp (continuous_Hinv S H s))) (2 / Q.μ)
    fun l => (BDs S H s).abs_blk_le _ x y

/-- The entries of `H_s(√λ)⁻¹ B_s H_s(√λ)⁻¹` as bounded continuous functions. -/
noncomputable def fB (s : ℝ) (x y : K ⊕ K) : ℝ≥0 →ᵇ ℝ :=
  ∑ v, (∑ u, fH S H s x u * BoundedContinuousFunction.const ℝ≥0
    ((fromBlocks (BLs S s) 0 0 (BRs S s) : Matrix (K ⊕ K) (K ⊕ K) ℝ) u v)) * fH S H s v y

lemma fH_apply (s : ℝ) (x y : K ⊕ K) (l : ℝ≥0) : fH S H s x y l = Hinv S s l x y := rfl

lemma fB_apply (s : ℝ) (x y : K ⊕ K) (l : ℝ≥0) : fB S H s x y l = HBH S s l x y := by
  simp [fB, HBH, Matrix.mul_apply, fH_apply, FunLike.coe_sum]

section Stats

variable [Nonempty κ] {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (ε : ι ≃ κ ⊕ ρ)

include ε

omit H in
lemma L_split (x y : ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * (x + Fintype.card ρ * y) =
      Q.α⁻¹ * ((Fintype.card κ : ℝ)⁻¹ * x) + (1 - Q.α⁻¹) * y := by
  have hp : (0:ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hc : (Fintype.card ι : ℝ) = Fintype.card κ + Fintype.card ρ := by
    rw [Fintype.card_congr ε, Fintype.card_sum, Nat.cast_add]
  have hα := Q.hα
  have hr : (Fintype.card ρ : ℝ) = (Q.α - 1) * Fintype.card κ := by linarith [Q.hnp]
  rw [Q.hnp, hr]
  field_simp

lemma stat_R (s : ℝ) (a b : K) (g : Fin (NC ι κ K + 1) → ℝ) :
    χR (Gi S s g) a b = 1 * ∫ l, fH S H s (Sum.inr a) (Sum.inr b) l ∂(esd (Xg g) : Measure ℝ≥0) + 0 := by
  rw [chiR_inv ε (BDs S H s).Hs_blk (BDs S H s).AL_inv (Gi_mul S H s g), integral_esd, one_mul, add_zero]
  simp only [fH_apply, Hinv, Real.coe_toNNReal _ (eig_nonneg _ _)]

lemma stat_L (s : ℝ) (a b : K) (g : Fin (NC ι κ K + 1) → ℝ) :
    χL (Gi S s g) a b = Q.α⁻¹ * ∫ l, fH S H s (Sum.inl a) (Sum.inl b) l ∂(esd (Xg g) : Measure ℝ≥0) +
      (1 - Q.α⁻¹) * (ALs S s)⁻¹ a b := by
  rw [chiL_inv ε (BDs S H s).Hs_blk (BDs S H s).AL_inv (Gi_mul S H s g), integral_esd, L_split (Q := Q) ε]
  simp only [fH_apply, Hinv, Real.coe_toNNReal _ (eig_nonneg _ _)]

lemma stat_BR (s : ℝ) (a b : K) (g : Fin (NC ι κ K + 1) → ℝ) :
    χR (GBG S s g) a b = 1 * ∫ l, fB S H s (Sum.inr a) (Sum.inr b) l ∂(esd (Xg g) : Measure ℝ≥0) + 0 := by
  rw [GBG, chiR_gram ε (BDs S H s).Hs_blk (BDs S H s).AL_inv (Gi_mul S H s g), integral_esd, one_mul, add_zero]
  simp only [fB_apply, HBH, Hinv, Real.coe_toNNReal _ (eig_nonneg _ _)]

lemma stat_BL (s : ℝ) (a b : K) (g : Fin (NC ι κ K + 1) → ℝ) :
    χL (GBG S s g) a b = Q.α⁻¹ * ∫ l, fB S H s (Sum.inl a) (Sum.inl b) l ∂(esd (Xg g) : Measure ℝ≥0) +
      (1 - Q.α⁻¹) * ((ALs S s)⁻¹ * BLs S s * (ALs S s)⁻¹ : Matrix K K ℝ) a b := by
  rw [GBG, chiL_gram ε (BDs S H s).Hs_blk (BDs S H s).AL_inv (Gi_mul S H s g), integral_esd, L_split (Q := Q) ε]
  simp only [fB_apply, HBH, Hinv, Real.coe_toNNReal _ (eig_nonneg _ _)]

end Stats

lemma continuous_chi (s : ℝ) (a b : K) :
    (Continuous fun g : Fin (NC ι κ K + 1) → ℝ => χL (Gi S s g) a b) ∧
    (Continuous fun g : Fin (NC ι κ K + 1) → ℝ => χR (Gi S s g) a b) ∧
    (Continuous fun g : Fin (NC ι κ K + 1) → ℝ => χL (GBG S s g) a b) ∧
    (Continuous fun g : Fin (NC ι κ K + 1) → ℝ => χR (GBG S s g) a b) := by
  have h1 := continuous_Gi S H s
  have h2 : Continuous (GBG (ι := ι) (κ := κ) S s) := (h1.matrix_mul continuous_const).matrix_mul h1
  have he : ∀ {A : (Fin (NC ι κ K + 1) → ℝ) → Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ}, Continuous A →
      ∀ p q, Continuous fun g => A g p q := fun hA p q =>
    (continuous_apply q).comp ((continuous_apply p).comp hA)
  exact ⟨continuous_const.mul (continuous_finsetSum _ fun i _ => he h1 _ _),
    continuous_const.mul (continuous_finsetSum _ fun i _ => he h1 _ _),
    continuous_const.mul (continuous_finsetSum _ fun i _ => he h2 _ _),
    continuous_const.mul (continuous_finsetSum _ fun i _ => he h2 _ _)⟩

/-- The means of the responses do not depend on the row inputs. -/
lemma resp_mean (s : ℝ) (a b : K) :
    (∫ w, cm S H (2, a, b) s w ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) =
      ∫ g, χL (Gi S s g) a b ∂(gaussPi (NC ι κ K + 1))) ∧
    (∫ w, cm S H (3, a, b) s w ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) =
      ∫ g, χR (Gi S s g) a b ∂(gaussPi (NC ι κ K + 1))) := by
  have := H.probL; have := H.probR
  have e1 : ∀ w : (ι → ΞL) × (κ → ΞR), cm S H (2, a, b) s w =
      ∫ g, χL (Gi S s g) a b ∂(gaussPi (NC ι κ K + 1)) := fun w => by
    simp only [← Gm_eq S H w.1 w.2]; rfl
  have e2 : ∀ w : (ι → ΞL) × (κ → ΞR), cm S H (3, a, b) s w =
      ∫ g, χR (Gi S s g) a b ∂(gaussPi (NC ι κ K + 1)) := fun w => by
    simp only [← Gm_eq S H w.1 w.2]; rfl
  simp only [e1, e2, integral_const, probReal_univ, one_smul]
  exact ⟨trivial, trivial⟩

/-- **`prop:mp`, responses** (`α ≥ 1`, every `s ∈ [0,1]`; the row inputs need not be centred). -/
theorem mp_responses (hα : 1 ≤ Q.α) (hL4 : Integrable (fun ξ : ΞL => ‖ξ‖ ^ 4) PL)
    (hR4 : Integrable (fun ς : ΞR => ‖ς‖ ^ 4) PR) {μ : ProbabilityMeasure ℝ≥0} (hμ : IsMP Q.α (μ : Measure ℝ≥0))
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (a b : K) :
    Q.α⁻¹ * ∫ l, Hinv S s l (Sum.inl a) (Sum.inl b) ∂(μ : Measure ℝ≥0) + (1 - Q.α⁻¹) * (ALs S s)⁻¹ a b =
        S.χL a b ∧
      ∫ l, Hinv S s l (Sum.inr a) (Sum.inr b) ∂(μ : Measure ℝ≥0) = S.χR a b := by
  have hM := M_pos hα (finN_pos Q) (finN_eq Q)
  have hne1 : ∀ m, Nonempty (Fin (Fintype.card κ * (m + 1))) := fun m => ⟨⟨0, hM m⟩⟩
  have hne2 : ∀ m, Nonempty (Fin (Fintype.card ι * (m + 1))) := fun m => ⟨⟨0, finN_pos Q m⟩⟩
  have hcard : Tendsto (fun m => (Fintype.card (Fin (Fintype.card ι * (m + 1))) : ℝ)) atTop atTop := by
    simp only [Fintype.card_fin]; exact tendsto_natCast_atTop_atTop.comp (finN_tendsto Q)
  have hA := fun i => annealed_tendsto S H (FL.integrable_grad 4 hL4) (FR.integrable_grad 4 hR4) (finQ Q)
    (finQ_same Q) hcard i hs
  let Sm := fun m => S.transfer (finQ Q m) (finQ_same Q m)
  let Hm' := fun m => H.transfer (finQ_same Q m)
  constructor
  · have h1 := hA (2, a, b)
    simp only [(resp_mean _ _ s a b).1] at h1
    have h2 := stat_tendsto hα (finN_pos Q) (finN_eq Q) (finN_tendsto Q) (K := K) hμ
      (fH S H s (Sum.inl a) (Sum.inl b)) Q.α⁻¹ ((1 - Q.α⁻¹) * (ALs S s)⁻¹ a b)
      (fun m g => χL (Gi (Sm m) s g) a b) (fun m => (continuous_chi (Sm m) (Hm' m) s a b).1)
      (fun m g => by
        obtain ⟨ε⟩ := split_rows hα (finN_eq Q) m
        exact stat_L (Sm m) (Hm' m) ε s a b g)
    exact tendsto_nhds_unique h2 h1
  · have h1 := hA (3, a, b)
    simp only [(resp_mean _ _ s a b).2] at h1
    have h2 := stat_tendsto hα (finN_pos Q) (finN_eq Q) (finN_tendsto Q) (K := K) hμ
      (fH S H s (Sum.inr a) (Sum.inr b)) 1 0
      (fun m g => χR (Gi (Sm m) s g) a b) (fun m => (continuous_chi (Sm m) (Hm' m) s a b).2.1)
      (fun m g => by
        obtain ⟨ε⟩ := split_rows hα (finN_eq Q) m
        exact stat_R (Sm m) (Hm' m) ε s a b g)
    rw [one_mul, add_zero] at h2
    exact tendsto_nhds_unique h2 h1

/-- **`prop:mp`, Gram matrices** (`α ≥ 1`, every `s ∈ [0,1]`, centred row inputs). -/
theorem mp_grams (hα : 1 ≤ Q.α) (hL4 : Integrable (fun ξ : ΞL => ‖ξ‖ ^ 4) PL)
    (hR4 : Integrable (fun ς : ΞR => ‖ς‖ ^ 4) PR) (hmL : ∀ a, ∫ ξ, FL.b ξ a ∂PL = 0)
    (hmR : ∀ a, ∫ ς, FR.b ς a ∂PR = 0) {μ : ProbabilityMeasure ℝ≥0} (hμ : IsMP Q.α (μ : Measure ℝ≥0))
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (a b : K) :
    Q.α⁻¹ * ∫ l, HBH S s l (Sum.inl a) (Sum.inl b) ∂(μ : Measure ℝ≥0) +
        (1 - Q.α⁻¹) * ((ALs S s)⁻¹ * BLs S s * (ALs S s)⁻¹ : Matrix K K ℝ) a b = S.QL a b ∧
      ∫ l, HBH S s l (Sum.inr a) (Sum.inr b) ∂(μ : Measure ℝ≥0) = S.QR a b := by
  have hM := M_pos hα (finN_pos Q) (finN_eq Q)
  have hne1 : ∀ m, Nonempty (Fin (Fintype.card κ * (m + 1))) := fun m => ⟨⟨0, hM m⟩⟩
  have hne2 : ∀ m, Nonempty (Fin (Fintype.card ι * (m + 1))) := fun m => ⟨⟨0, finN_pos Q m⟩⟩
  have hcard : Tendsto (fun m => (Fintype.card (Fin (Fintype.card ι * (m + 1))) : ℝ)) atTop atTop := by
    simp only [Fintype.card_fin]; exact tendsto_natCast_atTop_atTop.comp (finN_tendsto Q)
  have hA := fun i => annealed_tendsto S H (FL.integrable_grad 4 hL4) (FR.integrable_grad 4 hR4) (finQ Q)
    (finQ_same Q) hcard i hs
  let Sm := fun m => S.transfer (finQ Q m) (finQ_same Q m)
  let Hm' := fun m => H.transfer (finQ_same Q m)
  constructor
  · have h1 := hA (0, a, b)
    simp only [gram_L _ _ hmL hmR s a b] at h1
    have h2 := stat_tendsto hα (finN_pos Q) (finN_eq Q) (finN_tendsto Q) (K := K) hμ
      (fB S H s (Sum.inl a) (Sum.inl b)) Q.α⁻¹
      ((1 - Q.α⁻¹) * ((ALs S s)⁻¹ * BLs S s * (ALs S s)⁻¹ : Matrix K K ℝ) a b)
      (fun m g => χL (GBG (Sm m) s g) a b) (fun m => (continuous_chi (Sm m) (Hm' m) s a b).2.2.1)
      (fun m g => by
        obtain ⟨ε⟩ := split_rows hα (finN_eq Q) m
        exact stat_BL (Sm m) (Hm' m) ε s a b g)
    simp only [fB_apply] at h2
    exact tendsto_nhds_unique h2 h1
  · have h1 := hA (1, a, b)
    simp only [gram_R _ _ hmL hmR s a b] at h1
    have h2 := stat_tendsto hα (finN_pos Q) (finN_eq Q) (finN_tendsto Q) (K := K) hμ
      (fB S H s (Sum.inr a) (Sum.inr b)) 1 0
      (fun m g => χR (GBG (Sm m) s g) a b) (fun m => (continuous_chi (Sm m) (Hm' m) s a b).2.2.2)
      (fun m g => by
        obtain ⟨ε⟩ := split_rows hα (finN_eq Q) m
        exact stat_BR (Sm m) (Hm' m) ε s a b g)
    rw [one_mul, add_zero] at h2
    simp only [fB_apply] at h2
    exact tendsto_nhds_unique h2 h1

end Ident

/-! ### Ridge -/

section Ridge

variable {Kg : ℕ} [Nonempty (Fin Kg ⊕ Fin Kg)] (P : Par) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {Q : Est.Consts ι κ} (hQ1 : Q.μ = P.c) (hQ : RowData.QOk Q)
  {PL PR : Measure (ℝ × EuclideanSpace ℝ (Fin Kg))} [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
  (h4L : Integrable (fun ξ : ℝ × EuclideanSpace ℝ (Fin Kg) => ‖ξ‖ ^ 4) PL)
  (h4R : Integrable (fun ς : ℝ × EuclideanSpace ℝ (Fin Kg) => ‖ς‖ ^ 4) PR)
  (S : PopSol Q (ridgeL (Kg := Kg) P).toSide (ridgeR P).toSide PL PR)

lemma centred {F : QuadSide (ℝ × EuclideanSpace ℝ (Fin Kg)) (Fin Kg ⊕ Fin Kg)}
    {P' : Measure (ℝ × EuclideanSpace ℝ (Fin Kg))} [IsProbabilityMeasure P']
    (h4 : Integrable (fun ξ : ℝ × EuclideanSpace ℝ (Fin Kg) => ‖ξ‖ ^ 4) P') (h0 : ∫ ξ, ξ ∂P' = 0)
    (a : Fin Kg ⊕ Fin Kg) : ∫ ξ, F.b ξ a ∂P' = 0 := by
  have hi : Integrable (fun ξ : ℝ × EuclideanSpace ℝ (Fin Kg) => ξ) P' := by
    refine ((integrable_const (1:ℝ)).add h4).mono' aestronglyMeasurable_id (Eventually.of_forall fun ξ => ?_)
    show ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 4
    nlinarith [sq_nonneg (‖ξ‖ - 1), sq_nonneg (‖ξ‖ ^ 2 - 1)]
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) a).comp F.b).integral_comp_comm hi
  rw [h0, map_zero] at h
  exact h

include hQ1 hQ h4L h4R in
/-- **`prop:mp` for the ridge action** (`α ≥ 1`, centred row inputs with fourth moments; Gaussian in the paper):
all four identities, for every `s ∈ [0,1]`. -/
theorem ridge_mp (hα : 1 ≤ Q.α) (hmL : ∫ ξ, ξ ∂PL = 0) (hmR : ∫ ς, ς ∂PR = 0)
    {μ : ProbabilityMeasure ℝ≥0} (hμ : IsMP Q.α (μ : Measure ℝ≥0)) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (a b : Fin Kg ⊕ Fin Kg) :
    (Q.α⁻¹ * ∫ l, Hinv S s l (Sum.inl a) (Sum.inl b) ∂(μ : Measure ℝ≥0) + (1 - Q.α⁻¹) * (ALs S s)⁻¹ a b =
        S.χL a b ∧
      ∫ l, Hinv S s l (Sum.inr a) (Sum.inr b) ∂(μ : Measure ℝ≥0) = S.χR a b) ∧
    (Q.α⁻¹ * ∫ l, HBH S s l (Sum.inl a) (Sum.inl b) ∂(μ : Measure ℝ≥0) + (1 - Q.α⁻¹) *
        ((ALs S s)⁻¹ * BLs S s * (ALs S s)⁻¹ : Matrix (Fin Kg ⊕ Fin Kg) (Fin Kg ⊕ Fin Kg) ℝ) a b = S.QL a b ∧
      ∫ l, HBH S s l (Sum.inr a) (Sum.inr b) ∂(μ : Measure ℝ≥0) = S.QR a b) :=
  ⟨mp_responses S (ridge_popHyp P hQ1 hQ h4L h4R) hα h4L h4R hμ hs a b,
    mp_grams S (ridge_popHyp P hQ1 hQ h4L h4R) hα h4L h4R (centred h4L hmL) (centred h4R hmR) hμ hs a b⟩

end Ridge

end FrozenCGMT.Ridge
