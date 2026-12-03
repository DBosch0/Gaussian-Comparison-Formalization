/-
**`prop:ben-bd`: block-definiteness of the Galerkin BEN action in the Legendre basis** (on `[0, 1]`).

With the orthonormal basis `φ_l = √(2l+1) Lp_l` of the polynomials of degree `< K`:
* `orthonormal`: `∫ φ_l φ_m = δ_lm`; `int_sq_comb`: `∫ (Σ c_l φ_l)² = Σ c_l²`.
* `psi_block`: for a continuous weight `m₀ ≤ m(t) ≤ m₁` (`m = ψ*''(V(t))`, `m₀ = 1/A`, `m₁ = κ*`),
  `m₀|c|² ≤ ∫ m (Σ c_l φ_l)² ≤ m₁|c|²` — the `v₂`-block is `⪰ A⁻¹`, the `v₁`-block `⪯ −A⁻¹`.
* `W_block`: for `w = ∫₀ᵗ w'` with `w'` of degree `< K` and `W_l = ⟨w, φ_l⟩` (the coefficients of `P w`),
  `λ∫w² + w(1)² ≥ λ|W|²` (Bessel) — the `W`-block is `⪰ λ`.
* `G_inj`: `W = 0` forces `w' = 0`, so `a ↦ W` (the matrix `G`) is invertible and `W` is a coordinate system.
-/
import FrozenCGMT.Legendre.Approx

open Polynomial intervalIntegral MeasureTheory

set_option linter.unusedVariables false

namespace FrozenCGMT.Legendre

/-- The orthonormal basis `φ_l = √(2l+1) Lp_l`. -/
noncomputable def phi (l : ℕ) : ℝ[X] := C √(2 * l + 1) * Lp l

lemma orthonormal (l m : ℕ) : ∫ x in (0:ℝ)..1, (phi l).eval x * (phi m).eval x = if l = m then 1 else 0 := by
  have e : ∀ x, (phi l).eval x * (phi m).eval x = (√(2 * l + 1) * √(2 * m + 1)) * ((Lp l).eval x * (Lp m).eval x) :=
    fun x => by simp only [phi, eval_mul, eval_C]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul]
  split_ifs with h
  · subst h
    rw [norm_sq, Real.mul_self_sqrt (by positivity)]; field_simp
  · rw [orth_ne h, mul_zero]

lemma int_sq_comb (K : ℕ) (c : ℕ → ℝ) :
    ∫ x in (0:ℝ)..1, (∑ l ∈ Finset.range K, c l * (phi l).eval x) ^ 2 = ∑ l ∈ Finset.range K, c l ^ 2 := by
  have e : ∀ x, (∑ l ∈ Finset.range K, c l * (phi l).eval x) ^ 2 =
      ∑ l ∈ Finset.range K, ∑ m ∈ Finset.range K, c l * c m * ((phi l).eval x * (phi m).eval x) := fun x => by
    rw [sq, Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum (f := fun l x => ∑ m ∈ Finset.range K,
      c l * c m * ((phi l).eval x * (phi m).eval x)) fun l _ => (continuous_finsetSum _ fun m _ =>
    continuous_const.mul ((phi l).continuous.mul (phi m).continuous)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [intervalIntegral.integral_finsetSum (f := fun m x => c l * c m * ((phi l).eval x * (phi m).eval x))
    fun m _ => ((iiP (phi l) (phi m)).const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul, orthonormal]
  rw [Finset.sum_eq_single l (fun m _ hm => by rw [if_neg (Ne.symm hm), mul_zero]) (fun h => absurd hl h)]
  simp [sq]

/-- **The `ψ*`-blocks.** -/
theorem psi_block (K : ℕ) (c : ℕ → ℝ) {m : ℝ → ℝ} (hm : ContinuousOn m (Set.Icc 0 1)) {m₀ m₁ : ℝ}
    (h0 : ∀ t ∈ Set.Icc (0:ℝ) 1, m₀ ≤ m t) (h1 : ∀ t ∈ Set.Icc (0:ℝ) 1, m t ≤ m₁) :
    m₀ * ∑ l ∈ Finset.range K, c l ^ 2 ≤
        ∫ x in (0:ℝ)..1, m x * (∑ l ∈ Finset.range K, c l * (phi l).eval x) ^ 2 ∧
      ∫ x in (0:ℝ)..1, m x * (∑ l ∈ Finset.range K, c l * (phi l).eval x) ^ 2 ≤
        m₁ * ∑ l ∈ Finset.range K, c l ^ 2 := by
  set V : ℝ → ℝ := fun x => ∑ l ∈ Finset.range K, c l * (phi l).eval x
  have hV : Continuous V := continuous_finsetSum _ fun l _ => continuous_const.mul (phi l).continuous
  have hint : IntervalIntegrable (fun x => m x * V x ^ 2) volume 0 1 :=
    (hm.mul (hV.pow 2).continuousOn).intervalIntegrable_of_Icc zero_le_one
  rw [← int_sq_comb K c]
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one (((hV.pow 2).intervalIntegrable _ _).const_mul _) hint
      fun x hx => mul_le_mul_of_nonneg_right (h0 x hx) (sq_nonneg _)
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one hint (((hV.pow 2).intervalIntegrable _ _).const_mul _)
      fun x hx => mul_le_mul_of_nonneg_right (h1 x hx) (sq_nonneg _)

/-- **The `W`-block** (Bessel): `λ∫w² + w(1)² ≥ λ Σ_{l<K} ⟨w, φ_l⟩²`. -/
theorem W_block (w : ℝ[X]) (K : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    lam * ∑ l ∈ Finset.range K, (∫ x in (0:ℝ)..1, w.eval x * (phi l).eval x) ^ 2 ≤
      lam * (∫ x in (0:ℝ)..1, w.eval x * w.eval x) + w.eval 1 ^ 2 := by
  have hb := bessel (g := fun x => w.eval x) w.continuous.continuousOn K
  have e : ∀ l, (∫ x in (0:ℝ)..1, w.eval x * (phi l).eval x) ^ 2 = (2 * l + 1) * mom (fun x => w.eval x) l ^ 2 :=
    fun l => by
      have : ∫ x in (0:ℝ)..1, w.eval x * (phi l).eval x = √(2 * l + 1) * mom (fun x => w.eval x) l := by
        simp only [mom, ip, phi, eval_mul, eval_C]
        rw [← intervalIntegral.integral_const_mul]; exact integral_congr fun x _ => by ring
      rw [this, mul_pow, Real.sq_sqrt (by positivity)]
  simp_rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hb hlam, sq_nonneg (w.eval 1)]

/-- **`G` is invertible**: if `w = ∫₀ᵗ w'` (`w(0) = 0`, `deg w' < K`) has `⟨w, Lp_l⟩ = 0` for all `l < K`,
then `w = 0`. -/
theorem G_inj {w : ℝ[X]} {K : ℕ} (hdeg : w.natDegree ≤ K) (h0 : w.eval 0 = 0)
    (horth : ∀ l < K, ∫ x in (0:ℝ)..1, w.eval x * (Lp l).eval x = 0) : w = 0 := by
  obtain ⟨a, ha⟩ := span_Lp (K + 1) w (Or.inl (by omega))
  -- all coefficients below `K` vanish
  have hcoef : ∀ l < K, a l = 0 := by
    intro l hl
    have h := horth l hl
    rw [ha] at h
    simp only [eval_finsetSum, eval_mul, eval_C, Finset.sum_mul] at h
    rw [intervalIntegral.integral_finsetSum fun k _ => ((iiP (Lp k) (Lp l)).const_mul (a k)).congr
      (fun x _ => by ring)] at h
    have h' : ∑ k ∈ Finset.range (K + 1), a k * ∫ x in (0:ℝ)..1, (Lp k).eval x * (Lp l).eval x = 0 := by
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul] at h; exact h
    rw [Finset.sum_eq_single l (fun k _ hk => by rw [orth_ne hk, mul_zero])
      (fun h => absurd (Finset.mem_range.2 (by omega)) h), norm_sq] at h'
    have : (1 : ℝ) / (2 * l + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.1 h').resolve_right this
  have hw : w = C (a K) * Lp K := by
    rw [ha, Finset.sum_range_succ, Finset.sum_eq_zero fun l hl => by rw [hcoef l (Finset.mem_range.1 hl), C_0,
      zero_mul], zero_add]
  rw [hw, eval_mul, eval_C, eval_zero_Lp, mul_one] at h0
  rw [hw, h0, C_0, zero_mul]

end FrozenCGMT.Legendre
