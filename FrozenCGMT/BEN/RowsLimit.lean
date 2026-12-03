/-
**Moore–Osgood for averages over rows, and the tensor product of `L²` functions.**

* `rows_limit`: let `x_j ∈ V` be random vectors and `x^K_j` approximations with `avg ‖x^K_j − x_j‖² ≤ c_K → 0` and
  `avg ‖x_j‖² ≤ m` on events of probability `→ 1`. If `Θ : V → A` satisfies
  `‖Θ(x) − Θ(y)‖ ≤ C(1 + ‖x‖ + ‖y‖)‖x − y‖` and `avg Θ(x^K_j) → L_K` in probability for every `K`, then `L_K` converges
  to some `L_∞` and `avg Θ(x_j) → L_∞` in probability.
* `lip_of_hess`: `C²` functionals with bounded Hessian satisfy the condition on `Θ` (`lip_bilin`: also `x ↦ B(x, x)`).
* `tens f g = f ⊗ g ∈ L²(μ ⊗ μ)`, a bounded bilinear map.
-/
import FrozenCGMT.LongTime.Limit

open MeasureTheory Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.BENRow

/-- The average. -/
noncomputable def avg {τ A : Type*} [Fintype τ] [AddCommGroup A] [Module ℝ A] (f : τ → A) : A :=
  (Fintype.card τ : ℝ)⁻¹ • ∑ j, f j

section Limit

variable {V A : Type*} [NormedAddCommGroup V] [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- `‖Θ(x) − Θ(y)‖ ≤ C(1 + ‖x‖ + ‖y‖)‖x − y‖`. -/
def PLip (Θ : V → A) (C : ℝ) : Prop := ∀ x y, ‖Θ x - Θ y‖ ≤ C * (1 + ‖x‖ + ‖y‖) * ‖x - y‖

/-- The average of a pseudo-Lipschitz functional. -/
lemma avg_dist {τ : Type*} [Fintype τ] [Nonempty τ] {Θ : V → A} {C c m : ℝ} (hC : 0 ≤ C) (hΘ : PLip Θ C)
    (x y : τ → V) (h1 : avg (fun j => ‖x j - y j‖ ^ 2) ≤ c) (h2 : avg (fun j => ‖y j‖ ^ 2) ≤ m) :
    ‖avg (fun j => Θ (x j)) - avg (fun j => Θ (y j))‖ ≤ C * (Real.sqrt (3 + 12 * m + 3 * c) * Real.sqrt c) := by
  set k : ℝ := ((Fintype.card τ : ℕ) : ℝ) with hkdef
  have hk : 0 < k := by simp only [k]; exact_mod_cast Fintype.card_pos
  have hk' : 0 ≤ k⁻¹ := (inv_pos.2 hk).le
  simp only [avg, smul_eq_mul] at h1 h2 ⊢
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg hk']
  set u : τ → ℝ := fun j => 1 + ‖x j‖ + ‖y j‖
  set d : τ → ℝ := fun j => ‖x j - y j‖
  have hu0 : ∀ j, 0 ≤ u j := fun j => by positivity
  have hD : 0 ≤ ∑ j, d j ^ 2 := by positivity
  have hU : k⁻¹ * ∑ j, u j ^ 2 ≤ 3 + 12 * m + 3 * c := by
    have hj : ∀ j, u j ^ 2 ≤ 3 + 12 * ‖y j‖ ^ 2 + 3 * d j ^ 2 := fun j => by
      have hx : ‖x j‖ ≤ d j + ‖y j‖ := norm_le_norm_sub_add _ _
      have h0 := norm_nonneg (x j)
      have h0' := norm_nonneg (y j)
      have h3 : u j ≤ 1 + 2 * ‖y j‖ + d j := by simp only [u]; linarith
      have h4 := pow_le_pow_left₀ (hu0 j) h3 2
      nlinarith [sq_nonneg (1 - 2 * ‖y j‖), sq_nonneg (1 - d j), sq_nonneg (2 * ‖y j‖ - d j)]
    have hs := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset τ)) => hj j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    have hc : ∑ _j : τ, (3:ℝ) = 3 * k := by simp [k, mul_comm]
    rw [hc] at hs
    have := mul_le_mul_of_nonneg_left hs hk'
    have e : k⁻¹ * (3 * k + 12 * ∑ j, ‖y j‖ ^ 2 + 3 * ∑ j, d j ^ 2) =
        3 + 12 * (k⁻¹ * ∑ j, ‖y j‖ ^ 2) + 3 * (k⁻¹ * ∑ j, d j ^ 2) := by field_simp
    rw [e] at this
    linarith
  have h1' : k⁻¹ * ∑ j, d j ^ 2 ≤ c := h1
  have hcs : k⁻¹ * ∑ j, u j * d j ≤ Real.sqrt (3 + 12 * m + 3 * c) * Real.sqrt c := by
    have hu2 : 0 ≤ k⁻¹ * ∑ j, u j ^ 2 := by positivity
    rw [← Real.sqrt_mul (hu2.trans hU)]
    refine Real.le_sqrt_of_sq_le ?_
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u d
    calc (k⁻¹ * ∑ j, u j * d j) ^ 2 = k⁻¹ ^ 2 * (∑ j, u j * d j) ^ 2 := mul_pow _ _ _
      _ ≤ k⁻¹ ^ 2 * ((∑ j, u j ^ 2) * ∑ j, d j ^ 2) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = (k⁻¹ * ∑ j, u j ^ 2) * (k⁻¹ * ∑ j, d j ^ 2) := by ring
      _ ≤ _ := mul_le_mul hU h1' (by positivity) (hu2.trans hU)
  have hsum : ‖∑ j, (Θ (x j) - Θ (y j))‖ ≤ C * ∑ j, u j * d j := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (hΘ _ _).trans (le_of_eq (by simp only [u, d]; ring))
  calc k⁻¹ * ‖∑ j, (Θ (x j) - Θ (y j))‖ ≤ k⁻¹ * (C * ∑ j, u j * d j) := mul_le_mul_of_nonneg_left hsum hk'
    _ = C * (k⁻¹ * ∑ j, u j * d j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcs hC

/-- **Moore–Osgood for averages over rows.** -/
theorem rows_limit [CompleteSpace A] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] {τ : ℕ → Type*} [∀ n, Fintype (τ n)] [∀ n, Nonempty (τ n)]
    (x : ∀ n, Ω n → τ n → V) (xK : ℕ → ∀ n, Ω n → τ n → V) {Θ : V → A} {C m : ℝ} (hC : 0 ≤ C) (hΘ : PLip Θ C)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) (G : ∀ n, Set (Ω n))
    (hG : Tendsto (fun n => (P n).real (G n)ᶜ) atTop (𝓝 0))
    (hd : ∀ K n, ∀ ω ∈ G n, avg (fun j => ‖xK K n ω j - x n ω j‖ ^ 2) ≤ c K)
    (hm : ∀ n, ∀ ω ∈ G n, avg (fun j => ‖x n ω j‖ ^ 2) ≤ m) (L : ℕ → A)
    (hY : ∀ K, ∀ ε > 0, Tendsto (fun n => (P n).real {ω | ε < dist (avg fun j => Θ (xK K n ω j)) (L K)})
      atTop (𝓝 0)) :
    ∃ Linf : A, Tendsto L atTop (𝓝 Linf) ∧
      (∀ K, dist (L K) Linf ≤ C * (Real.sqrt (3 + 12 * m + 3 * c K) * Real.sqrt (c K))) ∧
      ∀ ε > 0, Tendsto (fun n => (P n).real {ω | ε < dist (avg fun j => Θ (x n ω j)) Linf}) atTop (𝓝 0) := by
  refine LongTime.moore_osgood_filter P atTop (fun K n ω => avg fun j => Θ (xK K n ω j))
    (fun n ω => avg fun j => Θ (x n ω j)) L
    (fun K => C * (Real.sqrt (3 + 12 * m + 3 * c K) * Real.sqrt (c K))) ?_ (fun K => ?_) hY
  · have h1 : Tendsto (fun K => Real.sqrt (3 + 12 * m + 3 * c K)) atTop (𝓝 (Real.sqrt (3 + 12 * m + 3 * 0))) :=
      (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (hc.const_mul 3))
    have h2 : Tendsto (fun K => Real.sqrt (c K)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto _).comp hc
    have := (h1.mul h2).const_mul C
    simpa using this
  · refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_) hG
    intro ω hω hG'
    refine hω ?_
    rw [dist_eq_norm]
    exact avg_dist hC hΘ _ _ (hd K n ω hG') (hm n ω hG')

end Limit

/-! ### Functionals -/

/-- `x ↦ B(x, x)`. -/
lemma lip_bilin {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (B : V →L[ℝ] V →L[ℝ] A) : PLip (fun x => B x x) ‖B‖ := by
  intro x y
  have e : B x x - B y y = B (x - y) x + B y (x - y) := by
    simp only [map_sub, sub_apply]; abel
  have h1 := B.le_opNorm₂ (x - y) x
  have h2 := B.le_opNorm₂ y (x - y)
  show ‖B x x - B y y‖ ≤ _
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have : 0 ≤ ‖B‖ * ‖x - y‖ := by positivity
  nlinarith

/-- **`C²` functionals with bounded Hessian** (here: differentiable with a Lipschitz derivative). -/
lemma lip_of_hess {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Θ : V → ℝ} (hd : Differentiable ℝ Θ)
    {h : ℝ} (hh : 0 ≤ h) (hL : ∀ x y, ‖fderiv ℝ Θ x - fderiv ℝ Θ y‖ ≤ h * ‖x - y‖) :
    PLip Θ (‖fderiv ℝ Θ 0‖ + h) := by
  intro x y
  have hb : ∀ z ∈ segment ℝ y x, ‖fderiv ℝ Θ z‖ ≤ ‖fderiv ℝ Θ 0‖ + h * (‖x‖ + ‖y‖) := by
    intro z hz
    have h1 := hL z 0
    rw [sub_zero] at h1
    have h2 : ‖z‖ ≤ ‖x‖ + ‖y‖ := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have a1 : a ≤ 1 := by linarith
      have b1 : b ≤ 1 := by linarith
      nlinarith [norm_nonneg x, norm_nonneg y, mul_le_mul_of_nonneg_right a1 (norm_nonneg y),
        mul_le_mul_of_nonneg_right b1 (norm_nonneg x)]
    have h3 : ‖fderiv ℝ Θ z‖ ≤ ‖fderiv ℝ Θ z - fderiv ℝ Θ 0‖ + ‖fderiv ℝ Θ 0‖ := norm_le_norm_sub_add _ _
    have h4 := mul_le_mul_of_nonneg_left h2 hh
    linarith
  have hmv := (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Θ)
    (fun z _ => hd z) hb (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  refine hmv.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have n0 := norm_nonneg (fderiv ℝ Θ 0)
  have nx := norm_nonneg x
  have ny := norm_nonneg y
  nlinarith [mul_nonneg n0 nx, mul_nonneg n0 ny]

lemma PLip.continuous {V A : Type*} [NormedAddCommGroup V] [NormedAddCommGroup A] {Θ : V → A} {C : ℝ}
    (h : ∀ x y, ‖Θ x - Θ y‖ ≤ C * (1 + ‖x‖ + ‖y‖) * ‖x - y‖) : Continuous Θ := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun x : V => C * (1 + ‖x‖ + ‖y‖) * ‖x - y‖ := by fun_prop
  have h0 : Tendsto (fun x : V => C * (1 + ‖x‖ + ‖y‖) * ‖x - y‖) (𝓝 y) (𝓝 0) := by
    have := hc.tendsto y
    simpa using this
  exact squeeze_zero (fun _ => norm_nonneg _) (fun x => h x y) h0

/-! ### Tensor products of `L²` functions -/

section Tens

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]

variable {μ} in
lemma memLp_tens {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun p : α × α => f p.1 * g p.2) 2 (μ.prod μ) := by
  refine (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd)).2 ?_
  refine (hf.integrable_sq.mul_prod hg.integrable_sq).congr (Eventually.of_forall fun p => ?_)
  show f p.1 ^ 2 * g p.2 ^ 2 = (f p.1 * g p.2) ^ 2
  ring

/-- `‖f‖² = ∫ f²` in `L²`. -/
lemma norm_sq_Lp {β : Type*} [MeasurableSpace β] {ν : Measure β} (f : Lp ℝ 2 ν) : ‖f‖ ^ 2 = ∫ t, f t ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [sq]

lemma norm_sq_toLp {β : Type*} [MeasurableSpace β] {ν : Measure β} {f : β → ℝ} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, f t ^ 2 ∂ν := by
  rw [norm_sq_Lp]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht]

/-- **`f ⊗ g`** as a bounded bilinear map `L²(μ) × L²(μ) → L²(μ ⊗ μ)`. -/
noncomputable def tens : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.prod μ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun f g => (memLp_tens (Lp.memLp f) (Lp.memLp g)).toLp _)
      (fun f f' g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add f f')] with p hp
        show _ = f p.1 * g p.2 + f' p.1 * g p.2
        rw [hp]; simp [add_mul])
      (fun c f g => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c f)] with p hp
        show _ = c • (f p.1 * g p.2)
        rw [hp]; simp [mul_assoc])
      (fun f g g' => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add g g')] with p hp
        show _ = f p.1 * g p.2 + f p.1 * g' p.2
        rw [hp]; simp [mul_add])
      (fun c f g => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c g)] with p hp
        show _ = c • (f p.1 * g p.2)
        rw [hp]; simp only [Pi.smul_apply, smul_eq_mul]; ring)) 1
    (fun f g => by
      rw [one_mul]
      refine le_of_eq ((pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_)
      rw [LinearMap.mk₂_apply, norm_sq_toLp, mul_pow, norm_sq_Lp, norm_sq_Lp,
        ← integral_prod_mul (fun t => f t ^ 2) (fun t => g t ^ 2)]
      exact integral_congr_ae (Eventually.of_forall fun p => mul_pow _ _ _))

/-- The values of `f ⊗ g`. -/
lemma coeFn_tens (f g : Lp ℝ 2 μ) : tens μ f g =ᵐ[μ.prod μ] fun p => f p.1 * g p.2 :=
  MemLp.coeFn_toLp (memLp_tens (Lp.memLp f) (Lp.memLp g))

end Tens

end FrozenCGMT.BENRow
