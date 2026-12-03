/-
**Limits of readouts of the Galerkin rows.**

`RowConv P y ν`: the empirical averages of the rows `y_j` converge in probability to `∫ f dν` for every continuous `f` of
quadratic growth. Given `RowConv` for every `K`, linear readouts `R_K` of the rows and random vectors `x_j ∈ V` with
`avg ‖R_K y^K_j − x_j‖² ≤ c_K → 0` on good events (`readout_limit`):
* `avg Θ(x_j)` converges in probability to `lim_K ∫ Θ(R_K y) dν_K` for every pseudo-Lipschitz `Θ : V → ℝ`;
* `avg B(x_j, x_j)` converges to `lim_K Σ_ab (∫ y_a y_b dν_K) B(R_K e_a, R_K e_b)` for every bounded bilinear `B`.
-/
import FrozenCGMT.BEN.Common
import FrozenCGMT.BEN.RowsLimit

open MeasureTheory Filter Topology FrozenCGMT.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.BENRow

/-- The rows at Galerkin dimension `K + 1`. -/
abbrev EKg (K : ℕ) := EuclideanSpace ℝ (Fin (K + 1) ⊕ Fin (K + 1))

section Conv

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) {τ : ℕ → Type*} [∀ n, Fintype (τ n)]

/-- Convergence in probability of the averages of continuous functions of quadratic growth. -/
def RowConv {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (y : ∀ n, Ω n → τ n → E) (ν : Measure E) : Prop :=
  ∀ (f : E → ℝ) (C : ℝ), Continuous f → 0 ≤ C → (∀ y, |f y| ≤ C * (1 + ‖y‖ ^ 2)) → ∀ t > 0,
    Tendsto (fun n => (P n).real {ω | t ≤ |avg (fun j => f (y n ω j)) - ∫ y, f y ∂ν|}) atTop (𝓝 0)

/-- `Σ_ab (∫ y_a y_b dν) B(R e_a, R e_b)`. -/
noncomputable def bilLim {K : ℕ} {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup A]
    [NormedSpace ℝ A] (B : V →L[ℝ] V →L[ℝ] A) (R : EKg K →ₗ[ℝ] V) (m : Matrix (Fin (K + 1) ⊕ Fin (K + 1))
      (Fin (K + 1) ⊕ Fin (K + 1)) ℝ) : A :=
  ∑ a, ∑ b, m a b • B (R (EuclideanSpace.single a 1)) (R (EuclideanSpace.single b 1))

lemma bilin_expand {K : ℕ} {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup A]
    [NormedSpace ℝ A] (B : V →L[ℝ] V →L[ℝ] A) (R : EKg K →ₗ[ℝ] V) (y : EKg K) :
    B (R y) (R y) = bilLim B R (Matrix.of fun a b => y a * y b) := by
  have hy : R y = ∑ a, y a • R (EuclideanSpace.single a 1) := by
    conv_lhs => rw [basis_expand y]
    simp only [map_sum, map_smul]
  rw [hy]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, _root_.smul_apply, bilLim, Matrix.of_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]

lemma avg_bilLim {K : ℕ} {V A σ : Type*} [Fintype σ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A] (B : V →L[ℝ] V →L[ℝ] A) (R : EKg K →ₗ[ℝ] V) (y : σ → EKg K) :
    avg (fun j => B (R (y j)) (R (y j))) = bilLim B R (Matrix.of fun a b => avg fun j => y j a * y j b) := by
  simp only [bilin_expand, avg, bilLim, Matrix.of_apply, smul_eq_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]

variable [∀ n, IsProbabilityMeasure (P n)] [∀ n, Nonempty (τ n)]

/-- **Readout limits.** -/
theorem readout_limit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (y : ∀ K n, Ω n → τ n → EKg K) (ν : ∀ K, Measure (EKg K)) (hν : ∀ K, RowConv P (y K) (ν K))
    (R : ∀ K, EKg K →ₗ[ℝ] V) (x : ∀ n, Ω n → τ n → V) (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) {m : ℝ}
    (G : ∀ n, Set (Ω n)) (hG : Tendsto (fun n => (P n).real (G n)ᶜ) atTop (𝓝 0))
    (hd : ∀ K n, ∀ ω ∈ G n, avg (fun j => ‖R K (y K n ω j) - x n ω j‖ ^ 2) ≤ c K)
    (hm : ∀ n, ∀ ω ∈ G n, avg (fun j => ‖x n ω j‖ ^ 2) ≤ m) :
    (∀ (Θ : V → ℝ) (C : ℝ), 0 ≤ C → PLip Θ C → ∃ ℓ : ℝ, Tendsto (fun K => ∫ y, Θ (R K y) ∂(ν K)) atTop (𝓝 ℓ) ∧
      ∀ ε > 0, Tendsto (fun n => (P n).real {ω | ε < dist (avg fun j => Θ (x n ω j)) ℓ}) atTop (𝓝 0)) ∧
    (∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] (B : V →L[ℝ] V →L[ℝ] A),
      ∃ ℓ : A, Tendsto (fun K => bilLim B (R K) (Matrix.of fun a b => ∫ y, y a * y b ∂(ν K))) atTop (𝓝 ℓ) ∧
      (∀ K, dist (bilLim B (R K) (Matrix.of fun a b => ∫ y, y a * y b ∂(ν K))) ℓ ≤
        ‖B‖ * (Real.sqrt (3 + 12 * m + 3 * c K) * Real.sqrt (c K))) ∧
      ∀ ε > 0, Tendsto (fun n => (P n).real {ω | ε < dist (avg fun j => B (x n ω j) (x n ω j)) ℓ})
        atTop (𝓝 0)) := by
  constructor
  · intro Θ C hC hΘ
    obtain ⟨ℓ, h1, -, h2⟩ := rows_limit P x (fun K n ω j => R K (y K n ω j)) hC hΘ c hc G hG hd hm
      (fun K => ∫ y, Θ (R K y) ∂(ν K)) (fun K ε hε => by
        have hRc : Continuous (R K) := (R K).continuous_of_finiteDimensional
        set RL := LinearMap.toContinuousLinearMap (R K)
        have hb : ∀ y : EKg K, |Θ (R K y)| ≤ (|Θ 0| + 2 * C * (1 + ‖RL‖ ^ 2)) * (1 + ‖y‖ ^ 2) := by
          intro y
          have h1 := hΘ (R K y) 0
          rw [sub_zero, norm_zero, add_zero, Real.norm_eq_abs] at h1
          have h2 : |Θ (R K y)| ≤ |Θ (R K y) - Θ 0| + |Θ 0| := by
            have := abs_add_le (Θ (R K y) - Θ 0) (Θ 0); simpa using this
          have h3 : ‖R K y‖ ≤ ‖RL‖ * ‖y‖ := RL.le_opNorm y
          set a := ‖R K y‖
          have ha : 0 ≤ a := norm_nonneg _
          have h4 : (1 + a) * a ≤ 2 * (1 + a ^ 2) := by nlinarith [sq_nonneg (a - 1)]
          have h5 : a ^ 2 ≤ ‖RL‖ ^ 2 * ‖y‖ ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ ha h3 2
          have h6 : 1 + a ^ 2 ≤ (1 + ‖RL‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
            nlinarith [sq_nonneg ‖RL‖, sq_nonneg ‖y‖]
          have h7 : C * (1 + a) * a ≤ 2 * C * ((1 + ‖RL‖ ^ 2) * (1 + ‖y‖ ^ 2)) := by
            rw [mul_assoc]
            refine (mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h6 zero_le_two)) hC).trans
              (le_of_eq (by ring))
          have h8 : |Θ 0| ≤ |Θ 0| * (1 + ‖y‖ ^ 2) :=
            le_mul_of_one_le_right (abs_nonneg _) (by nlinarith [sq_nonneg ‖y‖])
          calc |Θ (R K y)| ≤ C * (1 + a) * a + |Θ 0| := by linarith
            _ ≤ 2 * C * ((1 + ‖RL‖ ^ 2) * (1 + ‖y‖ ^ 2)) + |Θ 0| * (1 + ‖y‖ ^ 2) := add_le_add h7 h8
            _ = _ := by ring
        have h := hν K (fun y => Θ (R K y)) _ ((PLip.continuous hΘ).comp hRc) (by positivity) hb ε hε
        refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono fun ω hω => ?_) h
        have hω' : ε < dist (avg fun j => Θ (R K (y K n ω j))) (∫ y, Θ (R K y) ∂(ν K)) := hω
        rw [Real.dist_eq] at hω'
        exact hω'.le)
    exact ⟨ℓ, h1, h2⟩
  · intro A _ _ _ B
    refine rows_limit P x (fun K n ω j => R K (y K n ω j)) (norm_nonneg B) (lip_bilin B) c hc G hG hd hm
      (fun K => bilLim B (R K) (Matrix.of fun a b => ∫ y, y a * y b ∂(ν K))) (fun K ε hε => ?_)
    set bb : Fin (K + 1) ⊕ Fin (K + 1) → Fin (K + 1) ⊕ Fin (K + 1) → A := fun a b =>
      B (R K (EuclideanSpace.single a 1)) (R K (EuclideanSpace.single b 1))
    set β := ∑ a, ∑ b, ‖bb a b‖
    have hβ : 0 ≤ β := by positivity
    set t := ε / (β + 1)
    have ht : 0 < t := by positivity
    have hf : ∀ ab : (Fin (K + 1) ⊕ Fin (K + 1)) × (Fin (K + 1) ⊕ Fin (K + 1)),
        Tendsto (fun n => (P n).real {ω | t ≤ |avg (fun j => y K n ω j ab.1 * y K n ω j ab.2) -
          ∫ y, y ab.1 * y ab.2 ∂(ν K)|}) atTop (𝓝 0) := fun ab => by
      have hca : ∀ a : Fin (K + 1) ⊕ Fin (K + 1), Continuous fun y : EKg K => y a := fun a =>
        (EuclideanSpace.proj (𝕜 := ℝ) a).continuous
      refine hν K (fun y => y ab.1 * y ab.2) 1 ((hca _).mul (hca _)) zero_le_one (fun y => ?_) t ht
      have h1 : |y ab.1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y ab.1
      have h2 : |y ab.2| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y ab.2
      rw [abs_mul]
      nlinarith [mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)]
    have hsum := tendsto_finsetSum Finset.univ fun ab _ => hf ab
    rw [Finset.sum_const_zero] at hsum
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hsum
    refine (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le (μ := P n) _)
    intro ω hω
    by_contra hc'
    simp only [Set.mem_iUnion, not_exists] at hc'
    have hlt : ∀ a b, |avg (fun j => y K n ω j a * y K n ω j b) - ∫ y, y a * y b ∂(ν K)| < t := fun a b =>
      not_le.1 (hc' (a, b))
    refine absurd (show ε < dist (avg fun j => B (R K (y K n ω j)) (R K (y K n ω j))) _ from hω) (not_lt.2 ?_)
    rw [avg_bilLim, dist_eq_norm]
    simp only [bilLim, Matrix.of_apply]
    rw [← Finset.sum_sub_distrib]
    have e1 : ∀ a, (∑ b, (avg fun j => y K n ω j a * y K n ω j b) • bb a b) -
        ∑ b, (∫ y, y a * y b ∂(ν K)) • bb a b =
        ∑ b, ((avg fun j => y K n ω j a * y K n ω j b) - ∫ y, y a * y b ∂(ν K)) • bb a b := fun a => by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => (sub_smul _ _ _).symm
    have hb2 : ‖∑ a, ((∑ b, (avg fun j => y K n ω j a * y K n ω j b) • bb a b) -
        ∑ b, (∫ y, y a * y b ∂(ν K)) • bb a b)‖ ≤ t * β := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [e1]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hlt a b).le (norm_nonneg _)
    refine hb2.trans ?_
    have : t * (β + 1) = ε := by simp only [t]; field_simp
    nlinarith

end Conv

end FrozenCGMT.BENRow
