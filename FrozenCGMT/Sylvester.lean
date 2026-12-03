/-
Paper I, `lem:stein` (uniqueness of the Sylvester form).

If `Â ≻ 0`, the Sylvester equation `Â Y + Y Â = M` has at most one solution. Hence
`Y = -(√α/2) χ⁰_R`, which solves it with `M = sym E[ρ* gᵀ]`, is *the* solution `Sylv(Â, M)`,
and `S_L = α^{-1/2} Sylv(Â, sym E[ρ* gᵀ])`.

Proof (no square roots or diagonalisation needed): if `Â Y + Y Â = 0` then
`tr(Yᵀ Â Y) = -tr(Yᵀ Y Â) = -tr(Y Â Yᵀ)`; both traces are sums of values of the positive-definite
quadratic form `Â` (on the columns, resp. the rows, of `Y`), so both vanish and `Y = 0`.
-/
import Mathlib

open Matrix

namespace FrozenCGMT

variable {k : Type*} [Fintype k]

/-- `tr(Yᵀ A Y) = ∑_j (col_j Y) ⬝ A (col_j Y)`. -/
lemma trace_transpose_mul_mul (A Y : Matrix k k ℝ) :
    trace (Yᵀ * A * Y) = ∑ j, (fun i => Y i j) ⬝ᵥ (A *ᵥ fun i => Y i j) := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- `tr(Y A Yᵀ) = ∑_i (row_i Y) ⬝ A (row_i Y)`. -/
lemma trace_mul_mul_transpose (A Y : Matrix k k ℝ) :
    trace (Y * A * Yᵀ) = ∑ i, Y i ⬝ᵥ (A *ᵥ Y i) := by
  have : trace (Y * A * Yᵀ) = trace ((Yᵀ)ᵀ * A * Yᵀ) := by rw [transpose_transpose]
  rw [this, trace_transpose_mul_mul]
  rfl

/-- **Uniqueness for the Sylvester equation** with a positive-definite coefficient. -/
theorem sylvester_unique {A Y₁ Y₂ M : Matrix k k ℝ} (hA : A.PosDef)
    (h₁ : A * Y₁ + Y₁ * A = M) (h₂ : A * Y₂ + Y₂ * A = M) : Y₁ = Y₂ := by
  set Y := Y₁ - Y₂
  have hY : A * Y + Y * A = 0 := by
    simp only [Y, Matrix.mul_sub, Matrix.sub_mul]
    rw [show A * Y₁ - A * Y₂ + (Y₁ * A - Y₂ * A) = (A * Y₁ + Y₁ * A) - (A * Y₂ + Y₂ * A) by abel,
      h₁, h₂, sub_self]
  have hquad : ∀ v : k → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v) := fun v => by
    by_cases hv : v = 0
    · simp [hv]
    · have := hA.dotProduct_mulVec_pos hv
      simp only [star_trivial] at this
      exact this.le
  -- tr(YᵀAY) = -tr(YᵀYA) = -tr(Y A Yᵀ)
  have hAY : A * Y = -(Y * A) := eq_neg_of_add_eq_zero_left hY
  have htr : trace (Yᵀ * A * Y) = -trace (Y * A * Yᵀ) := by
    rw [Matrix.mul_assoc, hAY, Matrix.mul_neg, trace_neg, ← Matrix.mul_assoc,
      trace_mul_cycle, trace_mul_cycle]
  rw [trace_transpose_mul_mul, trace_mul_mul_transpose A Y] at htr
  have hc := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hquad (fun i => Y i j)
  have hr := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hquad (Y i)
  have hzero : ∑ j, (fun i => Y i j) ⬝ᵥ (A *ᵥ fun i => Y i j) = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => hquad _] at hzero
  have hcol : ∀ j, (fun i => Y i j) = 0 := by
    intro j
    by_contra hne
    have := hA.dotProduct_mulVec_pos hne
    simp only [star_trivial] at this
    linarith [hzero j (Finset.mem_univ j)]
  have : Y = 0 := by
    ext i j
    exact congrFun (hcol j) i
  exact sub_eq_zero.mp this

/-- The Sylvester linear operator `Y ↦ A Y + Y A`. -/
def sylvesterLin (A : Matrix k k ℝ) : Matrix k k ℝ →ₗ[ℝ] Matrix k k ℝ where
  toFun Y := A * Y + Y * A
  map_add' Y₁ Y₂ := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c Y := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add]

/-- **Existence and uniqueness for the Sylvester equation** with `A ≻ 0` (`lem:stein`). -/
theorem sylvester_existsUnique {A : Matrix k k ℝ} (hA : A.PosDef) (M : Matrix k k ℝ) :
    ∃! Y : Matrix k k ℝ, A * Y + Y * A = M := by
  have hinj : Function.Injective (sylvesterLin A) := fun Y₁ Y₂ h =>
    sylvester_unique hA h rfl
  have hsurj : Function.Surjective (sylvesterLin A) :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨Y, hY⟩ := hsurj M
  exact ⟨Y, hY, fun Y' hY' => sylvester_unique hA hY' hY⟩

/-- **`Sylv(A, M)`**: the unique solution `Y` of `A Y + Y A = M` for `A ≻ 0`. -/
noncomputable def Sylv (A M : Matrix k k ℝ) (hA : A.PosDef) : Matrix k k ℝ :=
  (sylvester_existsUnique hA M).choose

theorem sylvester_spec {A : Matrix k k ℝ} (hA : A.PosDef) (M : Matrix k k ℝ) :
    A * Sylv A M hA + Sylv A M hA * A = M :=
  (sylvester_existsUnique hA M).choose_spec.1

theorem sylvester_eq {A Y M : Matrix k k ℝ} (hA : A.PosDef) (h : A * Y + Y * A = M) :
    Y = Sylv A M hA :=
  (sylvester_existsUnique hA M).choose_spec.2 Y h

/-- Symmetrisation `sym M = ½ (M + Mᵀ)`. -/
noncomputable def symMat (M : Matrix k k ℝ) : Matrix k k ℝ := (1 / 2 : ℝ) • (M + Mᵀ)

/-- **`lem:stein`, Sylvester formula for `S_L`**: if `E[ρ* gᵀ] = -√α χ⁰_R Â` with `χ⁰_R` symmetric,
`Â ≻ 0`, `α > 0`, and `S_L = -½ χ⁰_R`, then `S_L = α^{-1/2} Sylv(Â, sym E[ρ* gᵀ])`. -/
theorem sylvester_SL {Ahat chiR SL Emat : Matrix k k ℝ} {α : ℝ} (hα : 0 < α)
    (hA : Ahat.PosDef) (hchiR : chiRᵀ = chiR)
    (hE : Emat = -(Real.sqrt α) • (chiR * Ahat))
    (hSL : SL = -(1 / 2 : ℝ) • chiR) :
    SL = (Real.sqrt α)⁻¹ • Sylv Ahat (symMat Emat) hA := by
  have hAt : Ahatᵀ = Ahat := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1
  have hsol : Ahat * (Real.sqrt α • SL) + (Real.sqrt α • SL) * Ahat = symMat Emat := by
    rw [hSL, hE, symMat]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.transpose_smul, Matrix.transpose_mul, hAt, hchiR, smul_eq_mul]
    ring
  have heq := sylvester_eq hA hsol
  rw [← heq, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hα).ne', one_smul]

/-- **`lem:stein`, Sylvester formula for `S_R`**: if `E[ℓ* hᵀ] = -χ⁰_L B̂` with `χ⁰_L` symmetric,
`B̂ ≻ 0`, `α > 0`, and `S_R = -(α/2) χ⁰_L`, then `S_R = α Sylv(B̂, sym E[ℓ* hᵀ])`. -/
theorem sylvester_SR {Bhat chiL SR Emat : Matrix k k ℝ} {α : ℝ} (hα : 0 < α)
    (hB : Bhat.PosDef) (hchiL : chiLᵀ = chiL)
    (hE : Emat = -(chiL * Bhat))
    (hSR : SR = -(α / 2) • chiL) :
    SR = α • Sylv Bhat (symMat Emat) hB := by
  have hBt : Bhatᵀ = Bhat := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB.1
  have hsol : Bhat * (α⁻¹ • SR) + (α⁻¹ • SR) * Bhat = symMat Emat := by
    rw [hSR, hE, symMat]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_neg, Matrix.transpose_mul,
      hBt, hchiL, smul_eq_mul]
    field_simp [hα.ne']
    ring
  have heq := sylvester_eq hB hsol
  rw [← heq, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]

end FrozenCGMT
