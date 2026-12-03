/-
Paper I, Section 9 (`sec:gordon`): `lem:psiold` (gradient of the classical Gordon auxiliary
potential `Ψ_old`) and `lem:reduction` (reduction of `∇Ω_aux(x) = 0` to the finite-dimensional
collective fixed point `θ = Θ_n(θ)`).

* `hasFDerivAt_matSqrtSym`: Fréchet derivative of `Γ ↦ Γ^{1/2}` on symmetric matrices at `Γ ≻ 0`
  is `E ↦ Sylv(Γ^{1/2}, E)` (via the inverse function theorem on `A ↦ A²`).
* `trace_mul_sylv`: `tr(M * Sylv(A, E)) = tr(Sylv(A, sym M) * E)` for `A ≻ 0` and symmetric `E`.
* `hasFDerivAt_psiOld_L`, `hasFDerivAt_psiOld_R`, `hasFDerivAt_psiOld` (`lem:psiold`):
  where `Γ_L(L) ≻ 0, Γ_R(R) ≻ 0`,
  `∇_L Ψ_old = h Γ_R^{1/2} + 2 L S̃_L(θ(L, R))` and
  `∇_R Ψ_old = √α g Γ_L^{1/2} + 2 R S̃_R(θ(L, R))`.
* `hasFDerivAt_rowObjL`, `hasFDerivAt_rowObjR`: gradients of the `θ`-row problems `ω^L_θ, ω^R_θ`.
* `gordon_reduction` (`lem:reduction`): for `θ(L, R) ∈ U`, `∇Ω_aux(L, R) = 0` iff
  `θ(L, R) = Θ_n(θ(L, R))` and `(L, R) = x(θ(L, R))`; conversely every fixed point `θ ∈ U` of
  `Θ_n` yields a stationary point `x(θ)` with `θ(x(θ)) = θ`.
-/
import FrozenCGMT.Sylvester

open Matrix Finset Filter Topology Metric
open scoped MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

/-! ### Symmetric matrices, positive-definite square root, and its Fréchet derivative -/

section MatSqrt

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The real subspace of symmetric `K × K` matrices (viewed in `K → K → ℝ` so its normed-space
topology matches the product topology definitionally). -/
def SymMat (K : Type*) [Fintype K] [DecidableEq K] : Submodule ℝ (K → K → ℝ) where
  carrier := { M | (Matrix.of M)ᵀ = Matrix.of M }
  add_mem' {A B} hA hB := by
    show (Matrix.of A + Matrix.of B)ᵀ = Matrix.of A + Matrix.of B
    change (Matrix.of A)ᵀ = Matrix.of A at hA
    change (Matrix.of B)ᵀ = Matrix.of B at hB
    rw [transpose_add, hA, hB]
  zero_mem' := by
    show (Matrix.of (0 : K → K → ℝ))ᵀ = Matrix.of 0
    simp
  smul_mem' c {A} hA := by
    show (c • Matrix.of A)ᵀ = c • Matrix.of A
    change (Matrix.of A)ᵀ = Matrix.of A at hA
    rw [transpose_smul, hA]

/-- The matrix square root `CFC.sqrt A` of a positive-definite real matrix is positive definite. -/
lemma posDef_sqrt {A : Matrix K K ℝ} (hA : A.PosDef) : (CFC.sqrt A).PosDef := by
  set B := CFC.sqrt A
  have hBpsd : B.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hBB : B * B = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hBpsd.isHermitian, fun {v} hv => ?_⟩
  have hnn : 0 ≤ star v ⬝ᵥ B *ᵥ v := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hBpsd).2 v
  refine lt_of_le_of_ne hnn ?_
  intro h0
  set C := CFC.sqrt B
  have hCpsd : C.PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have hCC : C * C = B := CFC.sqrt_mul_sqrt_self B hBpsd.nonneg
  have hCt : Cᵀ = C := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hCpsd.1
  have hCv0 : (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = 0 := by
    have e : (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = star v ⬝ᵥ B *ᵥ v := by
      calc (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = (C *ᵥ v) ᵥ* C ⬝ᵥ v := dotProduct_mulVec _ _ _
        _ = (Cᵀ *ᵥ (C *ᵥ v)) ⬝ᵥ v := by rw [← mulVec_transpose]
        _ = (C *ᵥ (C *ᵥ v)) ⬝ᵥ v := by rw [hCt]
        _ = ((C * C) *ᵥ v) ⬝ᵥ v := by rw [mulVec_mulVec]
        _ = (B *ᵥ v) ⬝ᵥ v := by rw [hCC]
        _ = star v ⬝ᵥ B *ᵥ v := by rw [star_trivial, dotProduct_comm]
    rw [e, ← h0]
  have hCv : C *ᵥ v = 0 := by
    ext k
    have hsum : ∑ i, (C *ᵥ v) i * (C *ᵥ v) i = 0 := hCv0
    have hsq : ∀ i ∈ (Finset.univ : Finset K), 0 ≤ (C *ᵥ v) i * (C *ᵥ v) i := fun i _ =>
      mul_self_nonneg _
    have hk := (Finset.sum_eq_zero_iff_of_nonneg hsq).1 hsum k (Finset.mem_univ k)
    exact mul_self_eq_zero.1 hk
  have hBv : B *ᵥ v = 0 := by
    rw [← hCC, ← mulVec_mulVec, hCv, mulVec_zero]
  have hAv : star v ⬝ᵥ A *ᵥ v = 0 := by
    rw [← hBB, ← mulVec_mulVec, hBv, mulVec_zero, dotProduct_zero]
  exact ((Matrix.posDef_iff_dotProduct_mulVec.1 hA).2 hv).ne' hAv

/-- `CFC.sqrt A` is symmetric for any matrix `A`. -/
lemma transpose_sqrt (A : Matrix K K ℝ) : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  have h := (CFC.sqrt_nonneg A).posSemidef.1
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Symmetry of `Sylv A M hA` when `M` is symmetric. -/
lemma transpose_sylv {A M : Matrix K K ℝ} (hA : A.PosDef) (hM : Mᵀ = M) :
    (Sylv A M hA)ᵀ = Sylv A M hA := by
  have hAt : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1
  have h1 : A * (Sylv A M hA)ᵀ + (Sylv A M hA)ᵀ * A = M := by
    have hspec := congrArg Matrix.transpose (sylvester_spec hA M)
    simp only [transpose_add, transpose_mul, hAt, hM] at hspec
    rw [add_comm] at hspec
    exact hspec
  exact sylvester_unique hA h1 (sylvester_spec hA M)

/-- The Sylvester operator `Y ↦ A Y + Y A` as a continuous linear equivalence on `SymMat K`. -/
noncomputable def sylvSymEquiv (A : Matrix K K ℝ) (hA : A.PosDef) : SymMat K ≃L[ℝ] SymMat K := by
  have hAt : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1
  let f : SymMat K →ₗ[ℝ] SymMat K :=
    { toFun := fun Y => ⟨Matrix.of.symm (A * Matrix.of Y.1 + Matrix.of Y.1 * A), by
        show (A * Matrix.of Y.1 + Matrix.of Y.1 * A)ᵀ = A * Matrix.of Y.1 + Matrix.of Y.1 * A
        have hY : (Matrix.of Y.1)ᵀ = Matrix.of Y.1 := Y.2
        rw [transpose_add, transpose_mul, transpose_mul, hAt, hY, add_comm]⟩
      map_add' := fun X Y => by
        apply Subtype.ext
        change A * (Matrix.of X.1 + Matrix.of Y.1) + (Matrix.of X.1 + Matrix.of Y.1) * A =
          (A * Matrix.of X.1 + Matrix.of X.1 * A) + (A * Matrix.of Y.1 + Matrix.of Y.1 * A)
        rw [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X => by
        apply Subtype.ext
        change A * (c • Matrix.of X.1) + (c • Matrix.of X.1) * A =
          c • (A * Matrix.of X.1 + Matrix.of X.1 * A)
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_add] }
  let g : SymMat K →ₗ[ℝ] SymMat K :=
    { toFun := fun M => ⟨Matrix.of.symm (Sylv A (Matrix.of M.1) hA), transpose_sylv hA M.2⟩
      map_add' := fun M₁ M₂ => by
        apply Subtype.ext
        change Sylv A (Matrix.of M₁.1 + Matrix.of M₂.1) hA =
          Sylv A (Matrix.of M₁.1) hA + Sylv A (Matrix.of M₂.1) hA
        refine (sylvester_eq hA ?_).symm
        rw [Matrix.mul_add, Matrix.add_mul,
          show A * Sylv A (Matrix.of M₁.1) hA + A * Sylv A (Matrix.of M₂.1) hA +
            (Sylv A (Matrix.of M₁.1) hA * A + Sylv A (Matrix.of M₂.1) hA * A) =
            (A * Sylv A (Matrix.of M₁.1) hA + Sylv A (Matrix.of M₁.1) hA * A) +
            (A * Sylv A (Matrix.of M₂.1) hA + Sylv A (Matrix.of M₂.1) hA * A) by abel,
          sylvester_spec, sylvester_spec]
      map_smul' := fun c M => by
        apply Subtype.ext
        change Sylv A (c • Matrix.of M.1) hA = c • Sylv A (Matrix.of M.1) hA
        refine (sylvester_eq hA ?_).symm
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, sylvester_spec] }
  let e : SymMat K ≃ₗ[ℝ] SymMat K :=
    LinearEquiv.ofLinearMap f g
      (by ext M : 1; apply Subtype.ext; exact sylvester_spec hA (Matrix.of M.1))
      (by ext Y : 1; apply Subtype.ext; exact (sylvester_eq hA rfl).symm)
  exact e.toContinuousLinearEquiv

@[simp]
lemma sylvSymEquiv_apply {A : Matrix K K ℝ} (hA : A.PosDef) (Y : SymMat K) :
    Matrix.of (sylvSymEquiv A hA Y).1 = A * Matrix.of Y.1 + Matrix.of Y.1 * A := rfl

@[simp]
lemma sylvSymEquiv_symm_apply {A : Matrix K K ℝ} (hA : A.PosDef) (M : SymMat K) :
    Matrix.of ((sylvSymEquiv A hA).symm M).1 = Sylv A (Matrix.of M.1) hA := rfl

/-- The set of positive-definite matrices is open in `SymMat K`. -/
lemma isOpen_posDef_sym : IsOpen { M : SymMat K | (Matrix.of M.1).PosDef } := by
  rw [Metric.isOpen_iff]
  intro M hM
  by_cases hK : Nonempty K
  · let S : Set (K → ℝ) := Metric.sphere (0 : K → ℝ) 1
    have hSc : IsCompact S := isCompact_sphere 0 1
    have hSne : S.Nonempty := by
      obtain ⟨k₀⟩ := hK
      refine ⟨Pi.single k₀ (1 : ℝ), ?_⟩
      simp [S, Pi.norm_single]
    let q : (K → ℝ) → ℝ := fun v => v ⬝ᵥ Matrix.of M.1 *ᵥ v
    have hqc : Continuous q := by
      simp only [q, dotProduct, mulVec]
      fun_prop
    obtain ⟨v₀, hv₀S, hv₀min⟩ := hSc.exists_isMinOn hSne hqc.continuousOn
    have hv₀ne : v₀ ≠ 0 := by
      intro h0
      simp [S, h0] at hv₀S
    have hcpos : 0 < q v₀ := by
      have := (Matrix.posDef_iff_dotProduct_mulVec.1 hM).2 hv₀ne
      simpa [q, star_trivial] using this
    let nK : ℝ := (Fintype.card K : ℝ)
    have hnK : 0 < nK := Nat.cast_pos.2 Fintype.card_pos
    refine ⟨q v₀ / (2 * nK ^ 2), by positivity, fun N hN => ?_⟩
    show (Matrix.of N.1).PosDef
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hNt : (Matrix.of N.1).IsHermitian := by
      have hN' : (Matrix.of N.1)ᵀ = Matrix.of N.1 := N.2
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hN'
    refine ⟨hNt, fun {v} hv => ?_⟩
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    let u : K → ℝ := ‖v‖⁻¹ • v
    have huS : u ∈ S := by
      simp [S, u, norm_smul, inv_mul_cancel₀ hvpos.ne']
    have hqu : q v₀ ≤ q u := hv₀min huS
    have hdiff : |u ⬝ᵥ (Matrix.of N.1 - Matrix.of M.1) *ᵥ u| ≤ nK ^ 2 * dist N M := by
      have hNM : ∀ i j, |(Matrix.of N.1 - Matrix.of M.1) i j| ≤ dist N M := fun i j => by
        have h1 : ‖(N.1 - M.1) i j‖ ≤ ‖N.1 - M.1‖ :=
          (norm_le_pi_norm ((N.1 - M.1) i) j).trans (norm_le_pi_norm (N.1 - M.1) i)
        simpa [Real.norm_eq_abs, Subtype.dist_eq, dist_eq_norm] using h1
      have hu1 : ∀ i, |u i| ≤ 1 := fun i => by
        have h1 : ‖u i‖ ≤ ‖u‖ := norm_le_pi_norm u i
        have hu' : ‖u‖ = 1 := by simpa [S, Metric.mem_sphere] using huS
        simpa [Real.norm_eq_abs, hu'] using h1
      calc |u ⬝ᵥ (Matrix.of N.1 - Matrix.of M.1) *ᵥ u|
          = |∑ i, u i * ∑ j, (Matrix.of N.1 - Matrix.of M.1) i j * u j| := by
            simp [dotProduct, mulVec]
        _ ≤ ∑ i, |u i * ∑ j, (Matrix.of N.1 - Matrix.of M.1) i j * u j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : K, ∑ _j : K, dist N M := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            calc |u i| * |∑ j, (Matrix.of N.1 - Matrix.of M.1) i j * u j|
                ≤ 1 * ∑ j, |(Matrix.of N.1 - Matrix.of M.1) i j * u j| :=
                  mul_le_mul (hu1 i) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
              _ = ∑ j, |(Matrix.of N.1 - Matrix.of M.1) i j| * |u j| := by simp [abs_mul]
              _ ≤ ∑ _j : K, dist N M := Finset.sum_le_sum fun j _ => by
                  calc |(Matrix.of N.1 - Matrix.of M.1) i j| * |u j| ≤ dist N M * 1 :=
                        mul_le_mul (hNM i j) (hu1 j) (abs_nonneg _) dist_nonneg
                    _ = dist N M := mul_one _
        _ = nK ^ 2 * dist N M := by simp [nK, sq]; ring
    have hdist : dist N M < q v₀ / (2 * nK ^ 2) := by
      simpa [Metric.mem_ball] using hN
    have hdiff_lt : |u ⬝ᵥ (Matrix.of N.1 - Matrix.of M.1) *ᵥ u| < q v₀ / 2 := by
      calc |u ⬝ᵥ (Matrix.of N.1 - Matrix.of M.1) *ᵥ u| ≤ nK ^ 2 * dist N M := hdiff
        _ < nK ^ 2 * (q v₀ / (2 * nK ^ 2)) :=
          mul_lt_mul_of_pos_left hdist (by positivity)
        _ = q v₀ / 2 := by field_simp
    have huN : 0 < u ⬝ᵥ Matrix.of N.1 *ᵥ u := by
      have e : u ⬝ᵥ Matrix.of N.1 *ᵥ u = q u + u ⬝ᵥ (Matrix.of N.1 - Matrix.of M.1) *ᵥ u := by
        rw [Matrix.sub_mulVec, dotProduct_sub]; dsimp [q]; ring
      linarith [(abs_le.1 hdiff_lt.le).1]
    have hv_eq : star v ⬝ᵥ Matrix.of N.1 *ᵥ v = ‖v‖ ^ 2 * (u ⬝ᵥ Matrix.of N.1 *ᵥ u) := by
      have hv' : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hvpos.ne']
      conv_lhs => rw [hv']
      simp [star_trivial, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, sq]
      ring
    rw [hv_eq]
    positivity
  · refine ⟨1, one_pos, fun N _ => ?_⟩
    show (Matrix.of N.1).PosDef
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hNt : (Matrix.of N.1).IsHermitian := by
      have hN' : (Matrix.of N.1)ᵀ = Matrix.of N.1 := N.2
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hN'
    refine ⟨hNt, fun {v} hv => ?_⟩
    exfalso; apply hv; ext k; exact (hK ⟨k⟩).elim

/-- The squaring map `A ↦ A * A` on `SymMat K`. -/
def sqSym (A : SymMat K) : SymMat K :=
  ⟨Matrix.of.symm (Matrix.of A.1 * Matrix.of A.1), by
    show (Matrix.of A.1 * Matrix.of A.1)ᵀ = Matrix.of A.1 * Matrix.of A.1
    have hA : (Matrix.of A.1)ᵀ = Matrix.of A.1 := A.2
    rw [transpose_mul, hA]⟩

/-- `sqSym` has strict Fréchet derivative `Y ↦ A Y + Y A` at `A`. -/
lemma hasStrictFDerivAt_sqSym (A : SymMat K) (hA : (Matrix.of A.1).PosDef) :
    HasStrictFDerivAt sqSym (sylvSymEquiv (Matrix.of A.1) hA : SymMat K →L[ℝ] SymMat K) A := by
  let mulB : SymMat K →L[ℝ] SymMat K →L[ℝ] (K → K → ℝ) :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ (fun X Y : SymMat K => Matrix.of.symm (Matrix.of X.1 * Matrix.of Y.1))
        (fun X₁ X₂ Y => Matrix.add_mul (Matrix.of X₁.1) (Matrix.of X₂.1) (Matrix.of Y.1))
        (fun c X Y => Matrix.smul_mul c (Matrix.of X.1) (Matrix.of Y.1))
        (fun X Y₁ Y₂ => Matrix.mul_add (Matrix.of X.1) (Matrix.of Y₁.1) (Matrix.of Y₂.1))
        (fun c X Y => Matrix.mul_smul (Matrix.of X.1) c (Matrix.of Y.1)))
      (Fintype.card K : ℝ)
      (fun X Y => by
        show ‖Matrix.of.symm (Matrix.of X.1 * Matrix.of Y.1)‖ ≤ (Fintype.card K : ℝ) * ‖X‖ * ‖Y‖
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        calc ‖(Matrix.of X.1 * Matrix.of Y.1) i j‖
            = |∑ k, X.1 i k * Y.1 k j| := by simp [Matrix.mul_apply, Real.norm_eq_abs]
          _ ≤ ∑ k, |X.1 i k * Y.1 k j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : K, ‖X‖ * ‖Y‖ := Finset.sum_le_sum fun k _ => by
              rw [abs_mul]
              have hX : |X.1 i k| ≤ ‖X‖ :=
                (norm_le_pi_norm (X.1 i) k).trans (norm_le_pi_norm X.1 i)
              have hY : |Y.1 k j| ≤ ‖Y‖ :=
                (norm_le_pi_norm (Y.1 k) j).trans (norm_le_pi_norm Y.1 k)
              exact mul_le_mul hX hY (abs_nonneg _) (norm_nonneg _)
          _ = (Fintype.card K : ℝ) * ‖X‖ * ‖Y‖ := by simp [mul_assoc])
  have hdiag : HasStrictFDerivAt (fun X : SymMat K => (X, X))
      ((ContinuousLinearMap.id ℝ (SymMat K)).prod (ContinuousLinearMap.id ℝ (SymMat K))) A :=
    (hasStrictFDerivAt_id A).prodMk (hasStrictFDerivAt_id A)
  have hbb := HasStrictFDerivAt.comp (g := fun p : SymMat K × SymMat K => mulB p.1 p.2)
    (f := fun X : SymMat K => (X, X)) A (mulB.isBoundedBilinearMap.hasStrictFDerivAt (A, A)) hdiag
  have hfun : (fun X : SymMat K => (mulB (X, X).1) (X, X).2) = (fun X : SymMat K => (sqSym X).1) :=
    rfl
  have hder : (mulB.isBoundedBilinearMap.deriv (A, A)).comp
      ((ContinuousLinearMap.id ℝ (SymMat K)).prod (ContinuousLinearMap.id ℝ (SymMat K))) =
      (SymMat K).subtypeL.comp (sylvSymEquiv (Matrix.of A.1) hA : SymMat K →L[ℝ] SymMat K) := by
    ext Y i j
    simp [mulB]
    rfl
  rw [hfun, hder] at hbb
  rw [hasStrictFDerivAt_iff_isLittleO] at hbb ⊢
  exact hbb

/-- `matSqrtSym M := ⟨CFC.sqrt (Matrix.of M.1), ...⟩` as a map `SymMat K → SymMat K`. -/
noncomputable def matSqrtSym (M : SymMat K) : SymMat K :=
  ⟨Matrix.of.symm (CFC.sqrt (Matrix.of M.1)),
    show (CFC.sqrt (Matrix.of M.1))ᵀ = CFC.sqrt (Matrix.of M.1) from transpose_sqrt _⟩

/-- **Fréchet derivative of `Γ ↦ Γ^{1/2}` on symmetric matrices at `Γ ≻ 0`**:
`D(Γ^{1/2})[E] = Sylv(Γ^{1/2}, E)`. -/
theorem hasFDerivAt_matSqrtSym (Γ : SymMat K) (hΓ : (Matrix.of Γ.1).PosDef) :
    HasFDerivAt matSqrtSym
      ((sylvSymEquiv (CFC.sqrt (Matrix.of Γ.1)) (posDef_sqrt hΓ)).symm :
        SymMat K →L[ℝ] SymMat K) Γ := by
  set A : SymMat K := matSqrtSym Γ
  have hA : (Matrix.of A.1).PosDef := posDef_sqrt hΓ
  have hsqA : sqSym A = Γ := by
    apply Subtype.ext
    change Matrix.of.symm (CFC.sqrt (Matrix.of Γ.1) * CFC.sqrt (Matrix.of Γ.1)) = Γ.1
    rw [CFC.sqrt_mul_sqrt_self (Matrix.of Γ.1) hΓ.posSemidef.nonneg]
    rfl
  have hsq : HasStrictFDerivAt sqSym
      (sylvSymEquiv (Matrix.of A.1) hA : SymMat K →L[ℝ] SymMat K) A :=
    hasStrictFDerivAt_sqSym A hA
  let g := hsq.localInverse sqSym (sylvSymEquiv (Matrix.of A.1) hA) A
  have hg_deriv : HasStrictFDerivAt g
      ((sylvSymEquiv (Matrix.of A.1) hA).symm : SymMat K →L[ℝ] SymMat K) Γ := by
    simpa [hsqA] using hsq.to_localInverse
  have hg_right : ∀ᶠ M in 𝓝 Γ, sqSym (g M) = M := by
    simpa [hsqA] using hsq.eventually_right_inverse
  have hg_cont : ContinuousAt g Γ := hg_deriv.continuousAt
  have hg_val : g Γ = A := by
    simpa [hsqA] using hsq.localInverse_apply_image
  have hg_pd : ∀ᶠ M in 𝓝 Γ, (Matrix.of (g M).1).PosDef := by
    have hopen : { X : SymMat K | (Matrix.of X.1).PosDef } ∈ 𝓝 A := isOpen_posDef_sym.mem_nhds hA
    rw [← hg_val] at hopen
    exact hg_cont.preimage_mem_nhds hopen
  have heq : g =ᶠ[𝓝 Γ] matSqrtSym := by
    filter_upwards [hg_right, hg_pd] with M hMsq hMpd
    apply Subtype.ext
    have hsq' : Matrix.of (g M).1 * Matrix.of (g M).1 = Matrix.of M.1 := by
      have h1 := congrArg (fun X : SymMat K => Matrix.of X.1) hMsq
      exact h1
    have hMnn : (0 : Matrix K K ℝ) ≤ Matrix.of M.1 := by
      rw [← hsq']
      have hgt : (Matrix.of (g M).1)ᵀ = Matrix.of (g M).1 := (g M).2
      have : (Matrix.of (g M).1)ᴴ * Matrix.of (g M).1 = Matrix.of (g M).1 * Matrix.of (g M).1 := by
        simp [Matrix.conjTranspose_eq_transpose_of_trivial, hgt]
      rw [← this]
      exact (posSemidef_conjTranspose_mul_self (Matrix.of (g M).1)).nonneg
    have hgnn : (0 : Matrix K K ℝ) ≤ Matrix.of (g M).1 := hMpd.posSemidef.nonneg
    have hroot : Matrix.of (g M).1 = CFC.sqrt (Matrix.of M.1) :=
      ((CFC.sqrt_eq_iff (Matrix.of M.1) (Matrix.of (g M).1) hMnn hgnn).2 hsq').symm
    exact congrArg Matrix.of.symm hroot
  exact hg_deriv.hasFDerivAt.congr_of_eventuallyEq heq.symm

/-- Self-adjointness of `Sylv(A, ·)` under the Frobenius trace pairing:
`tr(M * Sylv(A, E)) = tr(Sylv(A, sym M) * E)` for `A ≻ 0` and symmetric `E`. -/
lemma trace_mul_sylv {A M E : Matrix K K ℝ} (hA : A.PosDef) (hE : Eᵀ = E) :
    trace (M * Sylv A E hA) = trace (Sylv A (symMat M) hA * E) := by
  set X := Sylv A (symMat M) hA
  set Y := Sylv A E hA
  have hYt : Yᵀ = Y := transpose_sylv hA hE
  have htrMt : trace (Mᵀ * Y) = trace (M * Y) := by
    calc trace (Mᵀ * Y) = trace ((Mᵀ * Y)ᵀ) := (trace_transpose _).symm
      _ = trace (Yᵀ * M) := by rw [transpose_mul, transpose_transpose]
      _ = trace (Y * M) := by rw [hYt]
      _ = trace (M * Y) := trace_mul_comm Y M
  have hsym : trace (M * Y) = trace (symMat M * Y) := by
    simp only [symMat, Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, htrMt, smul_eq_mul]
    ring
  rw [hsym, ← sylvester_spec hA (symMat M)]
  change trace ((A * X + X * A) * Y) = trace (X * E)
  rw [Matrix.add_mul, trace_add, Matrix.mul_assoc, Matrix.mul_assoc,
    trace_mul_comm A (X * Y), Matrix.mul_assoc X Y A,
    ← trace_add, ← Matrix.mul_add, add_comm (Y * A) (A * Y), sylvester_spec hA E]

end MatSqrt

/-! ### Classical Gordon auxiliary potential `Ψ_old` and `lem:psiold` -/

section PsiOld

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

/-- Empirical covariance `Γ_L(L) = n⁻¹ Lᵀ L`. -/
noncomputable def ΓL (L : ι → K → ℝ) : Matrix K K ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • ((Matrix.of L)ᵀ * Matrix.of L)

/-- Empirical covariance `Γ_R(R) = p⁻¹ Rᵀ R`. -/
noncomputable def ΓR (R : κ → K → ℝ) : Matrix K K ℝ :=
  (Fintype.card κ : ℝ)⁻¹ • ((Matrix.of R)ᵀ * Matrix.of R)

/-- Cross-correlation `M_g(R) = p⁻¹ gᵀ R`. -/
noncomputable def Mg (g : Matrix κ K ℝ) (R : κ → K → ℝ) : Matrix K K ℝ :=
  (Fintype.card κ : ℝ)⁻¹ • (gᵀ * Matrix.of R)

/-- Cross-correlation `M_h(L) = n⁻¹ hᵀ L`. -/
noncomputable def Mh (h : Matrix ι K ℝ) (L : ι → K → ℝ) : Matrix K K ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • (hᵀ * Matrix.of L)

lemma transpose_ΓL (L : ι → K → ℝ) : (ΓL L)ᵀ = ΓL L := by
  simp [ΓL, transpose_smul, transpose_mul]

lemma transpose_ΓR (R : κ → K → ℝ) : (ΓR R)ᵀ = ΓR R := by
  simp [ΓR, transpose_smul, transpose_mul]

/-- The collective variables `θ = (Γ_L, Γ_R, M_g, M_h)`. -/
structure Collective (K : Type*) where
  ΓL : Matrix K K ℝ
  ΓR : Matrix K K ℝ
  Mg : Matrix K K ℝ
  Mh : Matrix K K ℝ

/-- Collective variables `θ(L, R) = (Γ_L(L), Γ_R(R), M_g(R), M_h(L))`. -/
noncomputable def theta (g : Matrix κ K ℝ) (h : Matrix ι K ℝ)
    (L : ι → K → ℝ) (R : κ → K → ℝ) : Collective K where
  ΓL := ΓL L
  ΓR := ΓR R
  Mg := Mg g R
  Mh := Mh h L

/-- `S̃_L(θ) = α^{-1/2} Sylv(Γ_L^{1/2}, sym M_g)`. -/
noncomputable def tildeSL (α : ℝ) (θ : Collective K) (hL : θ.ΓL.PosDef) : Matrix K K ℝ :=
  (Real.sqrt α)⁻¹ • Sylv (CFC.sqrt θ.ΓL) (symMat θ.Mg) (posDef_sqrt hL)

/-- `S̃_R(θ) = α Sylv(Γ_R^{1/2}, sym M_h)`. -/
noncomputable def tildeSR (α : ℝ) (θ : Collective K) (hR : θ.ΓR.PosDef) : Matrix K K ℝ :=
  α • Sylv (CFC.sqrt θ.ΓR) (symMat θ.Mh) (posDef_sqrt hR)

lemma transpose_tildeSL (α : ℝ) (θ : Collective K) (hL : θ.ΓL.PosDef) :
    (tildeSL α θ hL)ᵀ = tildeSL α θ hL := by
  have hsym : (symMat θ.Mg)ᵀ = symMat θ.Mg := by
    simp only [symMat, transpose_smul, transpose_add, transpose_transpose, add_comm]
  simp only [tildeSL, transpose_smul, transpose_sylv (posDef_sqrt hL) hsym]

lemma transpose_tildeSR (α : ℝ) (θ : Collective K) (hR : θ.ΓR.PosDef) :
    (tildeSR α θ hR)ᵀ = tildeSR α θ hR := by
  have hsym : (symMat θ.Mh)ᵀ = symMat θ.Mh := by
    simp only [symMat, transpose_smul, transpose_add, transpose_transpose, add_comm]
  simp only [tildeSR, transpose_smul, transpose_sylv (posDef_sqrt hR) hsym]

/-- The classical matrix Gordon auxiliary potential
`Ψ_old(L, R) = √α tr(gᵀ R Γ_L(L)^{1/2}) + tr(hᵀ L Γ_R(R)^{1/2})`. -/
noncomputable def psiOld (α : ℝ) (g : Matrix κ K ℝ) (h : Matrix ι K ℝ)
    (L : ι → K → ℝ) (R : κ → K → ℝ) : ℝ :=
  Real.sqrt α * trace (gᵀ * Matrix.of R * CFC.sqrt (ΓL L)) +
    trace (hᵀ * Matrix.of L * CFC.sqrt (ΓR R))

/-- The `L`-gradient `∇_L Ψ_old(L, R) = h Γ_R^{1/2} + 2 L S̃_L(θ(L, R))`. -/
noncomputable def gradL_psiOld (α : ℝ) (g : Matrix κ K ℝ) (h : Matrix ι K ℝ)
    (L : ι → K → ℝ) (R : κ → K → ℝ) (hL : (ΓL L).PosDef) : Matrix ι K ℝ :=
  h * CFC.sqrt (ΓR R) + (2 : ℝ) • (Matrix.of L * tildeSL α (theta g h L R) hL)

/-- The `R`-gradient `∇_R Ψ_old(L, R) = √α g Γ_L^{1/2} + 2 R S̃_R(θ(L, R))`. -/
noncomputable def gradR_psiOld (α : ℝ) (g : Matrix κ K ℝ) (h : Matrix ι K ℝ)
    (L : ι → K → ℝ) (R : κ → K → ℝ) (hR : (ΓR R).PosDef) : Matrix κ K ℝ :=
  Real.sqrt α • (g * CFC.sqrt (ΓL L)) + (2 : ℝ) • (Matrix.of R * tildeSR α (theta g h L R) hR)

/-- Continuous linear map `D ↦ trace (Aᵀ * Matrix.of D)` on `m → K → ℝ`. -/
noncomputable def frobCLM {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m K ℝ) : (m → K → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun D => trace (Aᵀ * Matrix.of D)
      map_add' := fun D₁ D₂ => by
        show trace (Aᵀ * (Matrix.of D₁ + Matrix.of D₂)) = _
        rw [Matrix.mul_add, trace_add]
      map_smul' := fun c D => by
        show trace (Aᵀ * (c • Matrix.of D)) = _
        rw [Matrix.mul_smul, trace_smul, RingHom.id_apply] }

@[simp]
lemma frobCLM_apply {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m K ℝ) (D : m → K → ℝ) : frobCLM A D = trace (Aᵀ * Matrix.of D) := rfl

/-- Fréchet derivative of `Y ↦ c • (Yᵀ * Y)` as a map `(m → K → ℝ) → SymMat K`. -/
private lemma hasFDerivAt_gram {m : Type*} [Fintype m] [DecidableEq m]
    (c : ℝ) (X : m → K → ℝ) :
    HasFDerivAt (fun Y : m → K → ℝ => (⟨Matrix.of.symm (c • ((Matrix.of Y)ᵀ * Matrix.of Y)), by
        show (c • ((Matrix.of Y)ᵀ * Matrix.of Y))ᵀ = c • ((Matrix.of Y)ᵀ * Matrix.of Y)
        simp only [transpose_smul, transpose_mul, transpose_transpose]⟩ : SymMat K))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun D => ⟨Matrix.of.symm (c • ((Matrix.of D)ᵀ * Matrix.of X + (Matrix.of X)ᵀ * Matrix.of D)), by
            show (c • ((Matrix.of D)ᵀ * Matrix.of X + (Matrix.of X)ᵀ * Matrix.of D))ᵀ = _
            simp only [transpose_smul, transpose_add, transpose_mul, transpose_transpose, add_comm,
              Equiv.apply_symm_apply]⟩
           map_add' := fun D₁ D₂ => by
            apply Subtype.ext
            change c • ((Matrix.of D₁ + Matrix.of D₂)ᵀ * Matrix.of X +
                (Matrix.of X)ᵀ * (Matrix.of D₁ + Matrix.of D₂)) =
              c • ((Matrix.of D₁)ᵀ * Matrix.of X + (Matrix.of X)ᵀ * Matrix.of D₁) +
              c • ((Matrix.of D₂)ᵀ * Matrix.of X + (Matrix.of X)ᵀ * Matrix.of D₂)
            rw [transpose_add, Matrix.add_mul, Matrix.mul_add, ← smul_add]
            congr 1; abel
           map_smul' := fun r D => by
            apply Subtype.ext
            change c • ((r • Matrix.of D)ᵀ * Matrix.of X + (Matrix.of X)ᵀ * (r • Matrix.of D)) =
              r • (c • ((Matrix.of D)ᵀ * Matrix.of X + (Matrix.of X)ᵀ * Matrix.of D))
            rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm] } :
          (m → K → ℝ) →ₗ[ℝ] SymMat K))
      X := by
  let B : (m → K → ℝ) →L[ℝ] (m → K → ℝ) →L[ℝ] (K → K → ℝ) :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ (fun U V : m → K → ℝ => Matrix.of.symm (c • ((Matrix.of U)ᵀ * Matrix.of V)))
        (fun U₁ U₂ V => by
          show c • ((Matrix.of U₁ + Matrix.of U₂)ᵀ * Matrix.of V) =
            c • ((Matrix.of U₁)ᵀ * Matrix.of V) + c • ((Matrix.of U₂)ᵀ * Matrix.of V)
          rw [transpose_add, Matrix.add_mul, smul_add])
        (fun r U V => by
          show c • ((r • Matrix.of U)ᵀ * Matrix.of V) = r • (c • ((Matrix.of U)ᵀ * Matrix.of V))
          rw [transpose_smul, Matrix.smul_mul, smul_comm])
        (fun U V₁ V₂ => by
          show c • ((Matrix.of U)ᵀ * (Matrix.of V₁ + Matrix.of V₂)) =
            c • ((Matrix.of U)ᵀ * Matrix.of V₁) + c • ((Matrix.of U)ᵀ * Matrix.of V₂)
          rw [Matrix.mul_add, smul_add])
        (fun r U V => by
          show c • ((Matrix.of U)ᵀ * (r • Matrix.of V)) = r • (c • ((Matrix.of U)ᵀ * Matrix.of V))
          rw [Matrix.mul_smul, smul_comm]))
      (|c| * (Fintype.card m : ℝ))
      (fun U V => by
        show ‖Matrix.of.symm (c • ((Matrix.of U)ᵀ * Matrix.of V))‖ ≤
          |c| * (Fintype.card m : ℝ) * ‖U‖ * ‖V‖
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        calc ‖(c • ((Matrix.of U)ᵀ * Matrix.of V)) i j‖
            = |c| * |∑ k, U k i * V k j| := by
              simp [Matrix.mul_apply, Real.norm_eq_abs]
          _ ≤ |c| * ∑ k, |U k i * V k j| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
          _ ≤ |c| * ∑ _k : m, ‖U‖ * ‖V‖ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (abs_nonneg _)
              rw [abs_mul]
              have hU : |U k i| ≤ ‖U‖ := (norm_le_pi_norm (U k) i).trans (norm_le_pi_norm U k)
              have hV : |V k j| ≤ ‖V‖ := (norm_le_pi_norm (V k) j).trans (norm_le_pi_norm V k)
              exact mul_le_mul hU hV (abs_nonneg _) (norm_nonneg _)
          _ = |c| * (Fintype.card m : ℝ) * ‖U‖ * ‖V‖ := by simp [mul_assoc])
  have hdiag : HasFDerivAt (fun Y : m → K → ℝ => (Y, Y))
      ((ContinuousLinearMap.id ℝ (m → K → ℝ)).prod (ContinuousLinearMap.id ℝ (m → K → ℝ))) X :=
    (hasFDerivAt_id X).prodMk (hasFDerivAt_id X)
  have hB := HasFDerivAt.comp (g := fun p : (m → K → ℝ) × (m → K → ℝ) => B p.1 p.2)
    (f := fun Y : m → K → ℝ => (Y, Y)) X (B.isBoundedBilinearMap.hasFDerivAt (X, X)) hdiag
  let Lsub : (m → K → ℝ) →L[ℝ] SymMat K := LinearMap.toContinuousLinearMap
    { toFun := fun D => ⟨Matrix.of.symm (c • ((Matrix.of D)ᵀ * Matrix.of X + (Matrix.of X)ᵀ * Matrix.of D)), by
        show (c • ((Matrix.of D)ᵀ * Matrix.of X + (Matrix.of X)ᵀ * Matrix.of D))ᵀ = _
        simp only [transpose_smul, transpose_add, transpose_mul, transpose_transpose, add_comm,
          Equiv.apply_symm_apply]⟩
      map_add' := fun D₁ D₂ => by
        apply Subtype.ext
        change c • ((Matrix.of D₁ + Matrix.of D₂)ᵀ * Matrix.of X +
            (Matrix.of X)ᵀ * (Matrix.of D₁ + Matrix.of D₂)) =
          c • ((Matrix.of D₁)ᵀ * Matrix.of X + (Matrix.of X)ᵀ * Matrix.of D₁) +
          c • ((Matrix.of D₂)ᵀ * Matrix.of X + (Matrix.of X)ᵀ * Matrix.of D₂)
        rw [transpose_add, Matrix.add_mul, Matrix.mul_add, ← smul_add]
        congr 1; abel
      map_smul' := fun r D => by
        apply Subtype.ext
        change c • ((r • Matrix.of D)ᵀ * Matrix.of X + (Matrix.of X)ᵀ * (r • Matrix.of D)) =
          r • (c • ((Matrix.of D)ᵀ * Matrix.of X + (Matrix.of X)ᵀ * Matrix.of D))
        rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm] }
  have hfun : ((fun p : (m → K → ℝ) × (m → K → ℝ) => B p.1 p.2) ∘ fun Y : m → K → ℝ => (Y, Y)) =
      (fun Y : m → K → ℝ => Matrix.of.symm (c • ((Matrix.of Y)ᵀ * Matrix.of Y))) := rfl
  have hder : (B.isBoundedBilinearMap.deriv (X, X)).comp
      ((ContinuousLinearMap.id ℝ (m → K → ℝ)).prod (ContinuousLinearMap.id ℝ (m → K → ℝ))) =
      (SymMat K).subtypeL.comp Lsub := by
    ext D i j
    simp [B, Lsub, smul_add, add_comm]
  rw [hfun, hder] at hB
  rw [hasFDerivAt_iff_isLittleO] at hB ⊢
  exact hB

/-- **`lem:psiold` (`L`-gradient)**: where `Γ_L(L) ≻ 0`,
`D_L Ψ_old(L, R)[dL] = tr((h Γ_R^{1/2} + 2 L S̃_L(θ(L, R)))ᵀ dL)`. -/
theorem hasFDerivAt_psiOld_L {α : ℝ} (hα : α = (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ))
    (hn : 0 < (Fintype.card ι : ℝ)) (hp : 0 < (Fintype.card κ : ℝ))
    (g : Matrix κ K ℝ) (h : Matrix ι K ℝ) (L : ι → K → ℝ) (R : κ → K → ℝ)
    (hL : (ΓL L).PosDef) :
    HasFDerivAt (fun L' => psiOld α g h L' R)
      (frobCLM (gradL_psiOld α g h L R hL)) L := by
  have hαpos : 0 < α := by rw [hα]; positivity
  let φ₁ : SymMat K →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun B => Real.sqrt α * trace (gᵀ * Matrix.of R * Matrix.of B.1)
      map_add' := fun B₁ B₂ => by
        change Real.sqrt α * trace (gᵀ * Matrix.of R * (Matrix.of B₁.1 + Matrix.of B₂.1)) = _
        rw [Matrix.mul_add, trace_add, mul_add]
      map_smul' := fun c B => by
        change Real.sqrt α * trace (gᵀ * Matrix.of R * (c • Matrix.of B.1)) = _
        rw [Matrix.mul_smul, trace_smul, smul_eq_mul, RingHom.id_apply]; ring }
  have h1_gram := hasFDerivAt_gram (Fintype.card ι : ℝ)⁻¹ L
  have h1_sqrt := hasFDerivAt_matSqrtSym ⟨Matrix.of.symm (ΓL L), transpose_ΓL L⟩ hL
  have h1 := φ₁.hasFDerivAt.comp _ (h1_sqrt.comp L h1_gram)
  let φ₂ : (ι → K → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun L' => trace (hᵀ * Matrix.of L' * CFC.sqrt (ΓR R))
      map_add' := fun L₁ L₂ => by
        show trace (hᵀ * (Matrix.of L₁ + Matrix.of L₂) * CFC.sqrt (ΓR R)) = _
        rw [Matrix.mul_add, Matrix.add_mul, trace_add]
      map_smul' := fun c L' => by
        show trace (hᵀ * (c • Matrix.of L') * CFC.sqrt (ΓR R)) = _
        rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, RingHom.id_apply] }
  have hsum : HasFDerivAt (fun L' => psiOld α g h L' R) _ L := h1.add (φ₂.hasFDerivAt (x := L))
  have hder : fderiv ℝ (fun L' => psiOld α g h L' R) L = frobCLM (gradL_psiOld α g h L R hL) := by
    rw [hsum.fderiv]
    ext dL
    simp only [frobCLM_apply, add_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearEquiv.coe_coe, sylvSymEquiv_symm_apply, Equiv.apply_symm_apply, φ₁, φ₂]
    set A := CFC.sqrt (ΓL L)
    have hA : A.PosDef := posDef_sqrt hL
    set E := (Fintype.card ι : ℝ)⁻¹ • ((Matrix.of dL)ᵀ * Matrix.of L + (Matrix.of L)ᵀ * Matrix.of dL)
    have hEt : Eᵀ = E := by
      simp only [E, transpose_smul, transpose_add, transpose_mul, transpose_transpose, add_comm]
    have htr1 : Real.sqrt α * trace (gᵀ * Matrix.of R * Sylv A E hA) =
        trace (((2 : ℝ) • (Matrix.of L * tildeSL α (theta g h L R) hL))ᵀ * Matrix.of dL) := by
      rw [trace_mul_sylv hA hEt]
      have hM_eq : gᵀ * Matrix.of R = (Fintype.card κ : ℝ) • Mg g R := by
        simp [Mg, smul_smul, mul_inv_cancel₀ hp.ne']
      have hsym_eq : symMat (gᵀ * Matrix.of R) = (Fintype.card κ : ℝ) • symMat (Mg g R) := by
        rw [hM_eq]; unfold symMat; rw [transpose_smul, ← smul_add, smul_comm]
      have hsylv_eq : Sylv A (symMat (gᵀ * Matrix.of R)) hA =
          (Fintype.card κ : ℝ) • Sylv A (symMat (Mg g R)) hA := by
        refine (sylvester_eq hA ?_).symm
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, sylvester_spec, hsym_eq]
      rw [hsylv_eq]
      set S := tildeSL α (theta g h L R) hL
      have hSt : Sᵀ = S := transpose_tildeSL α (theta g h L R) hL
      have hcoeff : Real.sqrt α * ((Fintype.card κ : ℝ) * (Fintype.card ι : ℝ)⁻¹) =
          (Real.sqrt α)⁻¹ := by
        have hkp : (Fintype.card κ : ℝ) * (Fintype.card ι : ℝ)⁻¹ = α⁻¹ := by
          rw [hα]; field_simp
        rw [hkp]
        have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hαpos.le
        field_simp [hαpos.ne', (Real.sqrt_pos.2 hαpos).ne']
        linarith
      have htrE : trace (S * ((Matrix.of dL)ᵀ * Matrix.of L + (Matrix.of L)ᵀ * Matrix.of dL)) =
          2 * trace ((Matrix.of L * S)ᵀ * Matrix.of dL) := by
        rw [Matrix.mul_add, trace_add]
        have t1 : trace (S * ((Matrix.of dL)ᵀ * Matrix.of L)) =
            trace ((Matrix.of L * S)ᵀ * Matrix.of dL) := by
          calc trace (S * ((Matrix.of dL)ᵀ * Matrix.of L))
              = trace ((S * ((Matrix.of dL)ᵀ * Matrix.of L))ᵀ) := (trace_transpose _).symm
            _ = trace ((Matrix.of L)ᵀ * Matrix.of dL * Sᵀ) := by simp [transpose_mul, Matrix.mul_assoc]
            _ = trace (Sᵀ * ((Matrix.of L)ᵀ * Matrix.of dL)) := trace_mul_comm _ _
            _ = trace ((Matrix.of L * S)ᵀ * Matrix.of dL) := by rw [transpose_mul, Matrix.mul_assoc]
        have t2 : trace (S * ((Matrix.of L)ᵀ * Matrix.of dL)) =
            trace ((Matrix.of L * S)ᵀ * Matrix.of dL) := by
          rw [transpose_mul, hSt, Matrix.mul_assoc]
        rw [t1, t2]; ring
      simp only [E, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, transpose_smul]
      calc Real.sqrt α * ((Fintype.card ι : ℝ)⁻¹ * ((Fintype.card κ : ℝ) *
            trace (Sylv A (symMat (Mg g R)) hA *
              ((Matrix.of dL)ᵀ * Matrix.of L + (Matrix.of L)ᵀ * Matrix.of dL))))
          = (Real.sqrt α * ((Fintype.card κ : ℝ) * (Fintype.card ι : ℝ)⁻¹)) *
            trace (Sylv A (symMat (Mg g R)) hA *
              ((Matrix.of dL)ᵀ * Matrix.of L + (Matrix.of L)ᵀ * Matrix.of dL)) := by ring
        _ = (Real.sqrt α)⁻¹ * trace (Sylv A (symMat (Mg g R)) hA *
              ((Matrix.of dL)ᵀ * Matrix.of L + (Matrix.of L)ᵀ * Matrix.of dL)) := by
            rw [hcoeff]
        _ = trace (S * ((Matrix.of dL)ᵀ * Matrix.of L + (Matrix.of L)ᵀ * Matrix.of dL)) := by
            simp only [S, tildeSL, theta, Matrix.smul_mul, trace_smul, smul_eq_mul]; rfl
        _ = 2 * trace ((Matrix.of L * S)ᵀ * Matrix.of dL) := htrE
    have htr2 : trace (hᵀ * Matrix.of dL * CFC.sqrt (ΓR R)) =
        trace ((h * CFC.sqrt (ΓR R))ᵀ * Matrix.of dL) := by
      have hRt : (CFC.sqrt (ΓR R))ᵀ = CFC.sqrt (ΓR R) := transpose_sqrt (ΓR R)
      rw [transpose_mul, hRt, Matrix.mul_assoc (CFC.sqrt (ΓR R)),
        trace_mul_comm (CFC.sqrt (ΓR R)) (hᵀ * Matrix.of dL)]
    simp only [gradL_psiOld, transpose_add, Matrix.add_mul, trace_add]
    rw [htr1, htr2, add_comm]
  exact hder ▸ hsum.differentiableAt.hasFDerivAt

/-- **`lem:psiold` (`R`-gradient)**: where `Γ_R(R) ≻ 0`,
`D_R Ψ_old(L, R)[dR] = tr((√α g Γ_L^{1/2} + 2 R S̃_R(θ(L, R)))ᵀ dR)`. -/
theorem hasFDerivAt_psiOld_R {α : ℝ} (hα : α = (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ))
    (hn : 0 < (Fintype.card ι : ℝ)) (hp : 0 < (Fintype.card κ : ℝ))
    (g : Matrix κ K ℝ) (h : Matrix ι K ℝ) (L : ι → K → ℝ) (R : κ → K → ℝ)
    (hR : (ΓR R).PosDef) :
    HasFDerivAt (fun R' => psiOld α g h L R')
      (frobCLM (gradR_psiOld α g h L R hR)) R := by
  let φ₁ : (κ → K → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun R' => Real.sqrt α * trace (gᵀ * Matrix.of R' * CFC.sqrt (ΓL L))
      map_add' := fun R₁ R₂ => by
        show Real.sqrt α * trace (gᵀ * (Matrix.of R₁ + Matrix.of R₂) * CFC.sqrt (ΓL L)) = _
        rw [Matrix.mul_add, Matrix.add_mul, trace_add, mul_add]
      map_smul' := fun c R' => by
        show Real.sqrt α * trace (gᵀ * (c • Matrix.of R') * CFC.sqrt (ΓL L)) = _
        rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, RingHom.id_apply]; ring }
  let φ₂ : SymMat K →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun B => trace (hᵀ * Matrix.of L * Matrix.of B.1)
      map_add' := fun B₁ B₂ => by
        change trace (hᵀ * Matrix.of L * (Matrix.of B₁.1 + Matrix.of B₂.1)) = _
        rw [Matrix.mul_add, trace_add]
      map_smul' := fun c B => by
        change trace (hᵀ * Matrix.of L * (c • Matrix.of B.1)) = _
        rw [Matrix.mul_smul, trace_smul, RingHom.id_apply] }
  have h2_gram := hasFDerivAt_gram (Fintype.card κ : ℝ)⁻¹ R
  have h2_sqrt := hasFDerivAt_matSqrtSym ⟨Matrix.of.symm (ΓR R), transpose_ΓR R⟩ hR
  have h2 := φ₂.hasFDerivAt.comp _ (h2_sqrt.comp R h2_gram)
  have hsum : HasFDerivAt (fun R' => psiOld α g h L R') _ R := (φ₁.hasFDerivAt (x := R)).add h2
  have hder : fderiv ℝ (fun R' => psiOld α g h L R') R = frobCLM (gradR_psiOld α g h L R hR) := by
    rw [hsum.fderiv]
    ext dR
    simp only [frobCLM_apply, add_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearEquiv.coe_coe, sylvSymEquiv_symm_apply, Equiv.apply_symm_apply, φ₁, φ₂]
    set A := CFC.sqrt (ΓR R)
    have hA : A.PosDef := posDef_sqrt hR
    set E := (Fintype.card κ : ℝ)⁻¹ • ((Matrix.of dR)ᵀ * Matrix.of R + (Matrix.of R)ᵀ * Matrix.of dR)
    have hEt : Eᵀ = E := by
      simp only [E, transpose_smul, transpose_add, transpose_mul, transpose_transpose, add_comm]
    have htr1 : Real.sqrt α * trace (gᵀ * Matrix.of dR * CFC.sqrt (ΓL L)) =
        trace ((Real.sqrt α • (g * CFC.sqrt (ΓL L)))ᵀ * Matrix.of dR) := by
      have hLt : (CFC.sqrt (ΓL L))ᵀ = CFC.sqrt (ΓL L) := transpose_sqrt (ΓL L)
      rw [transpose_smul, transpose_mul, hLt, Matrix.smul_mul, trace_smul, smul_eq_mul,
        Matrix.mul_assoc (CFC.sqrt (ΓL L)), trace_mul_comm (CFC.sqrt (ΓL L)) (gᵀ * Matrix.of dR)]
    have htr2 : trace (hᵀ * Matrix.of L * Sylv A E hA) =
        trace (((2 : ℝ) • (Matrix.of R * tildeSR α (theta g h L R) hR))ᵀ * Matrix.of dR) := by
      rw [trace_mul_sylv hA hEt]
      have hM_eq : hᵀ * Matrix.of L = (Fintype.card ι : ℝ) • Mh h L := by
        simp [Mh, smul_smul, mul_inv_cancel₀ hn.ne']
      have hsym_eq : symMat (hᵀ * Matrix.of L) = (Fintype.card ι : ℝ) • symMat (Mh h L) := by
        rw [hM_eq]; unfold symMat; rw [transpose_smul, ← smul_add, smul_comm]
      have hsylv_eq : Sylv A (symMat (hᵀ * Matrix.of L)) hA =
          (Fintype.card ι : ℝ) • Sylv A (symMat (Mh h L)) hA := by
        refine (sylvester_eq hA ?_).symm
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, sylvester_spec, hsym_eq]
      rw [hsylv_eq]
      set S := tildeSR α (theta g h L R) hR
      have hSt : Sᵀ = S := transpose_tildeSR α (theta g h L R) hR
      have htrE : trace (S * ((Matrix.of dR)ᵀ * Matrix.of R + (Matrix.of R)ᵀ * Matrix.of dR)) =
          2 * trace ((Matrix.of R * S)ᵀ * Matrix.of dR) := by
        rw [Matrix.mul_add, trace_add]
        have t1 : trace (S * ((Matrix.of dR)ᵀ * Matrix.of R)) =
            trace ((Matrix.of R * S)ᵀ * Matrix.of dR) := by
          calc trace (S * ((Matrix.of dR)ᵀ * Matrix.of R))
              = trace ((S * ((Matrix.of dR)ᵀ * Matrix.of R))ᵀ) := (trace_transpose _).symm
            _ = trace ((Matrix.of R)ᵀ * Matrix.of dR * Sᵀ) := by simp [transpose_mul, Matrix.mul_assoc]
            _ = trace (Sᵀ * ((Matrix.of R)ᵀ * Matrix.of dR)) := trace_mul_comm _ _
            _ = trace ((Matrix.of R * S)ᵀ * Matrix.of dR) := by rw [transpose_mul, Matrix.mul_assoc]
        have t2 : trace (S * ((Matrix.of R)ᵀ * Matrix.of dR)) =
            trace ((Matrix.of R * S)ᵀ * Matrix.of dR) := by
          rw [transpose_mul, hSt, Matrix.mul_assoc]
        rw [t1, t2]; ring
      simp only [E, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, transpose_smul]
      calc (Fintype.card κ : ℝ)⁻¹ * ((Fintype.card ι : ℝ) *
            trace (Sylv A (symMat (Mh h L)) hA *
              ((Matrix.of dR)ᵀ * Matrix.of R + (Matrix.of R)ᵀ * Matrix.of dR)))
          = α * trace (Sylv A (symMat (Mh h L)) hA *
              ((Matrix.of dR)ᵀ * Matrix.of R + (Matrix.of R)ᵀ * Matrix.of dR)) := by
            rw [hα, div_eq_mul_inv]; ring
        _ = trace (S * ((Matrix.of dR)ᵀ * Matrix.of R + (Matrix.of R)ᵀ * Matrix.of dR)) := by
            simp only [S, tildeSR, theta, Matrix.smul_mul, trace_smul, smul_eq_mul]; rfl
        _ = 2 * trace ((Matrix.of R * S)ᵀ * Matrix.of dR) := htrE
    simp only [gradR_psiOld, transpose_add, Matrix.add_mul, trace_add]
    rw [htr1, htr2]
  exact hder ▸ hsum.differentiableAt.hasFDerivAt

/-- **`lem:psiold` (joint Fréchet derivative in `(L, R)`)**: where `Γ_L(L) ≻ 0` and `Γ_R(R) ≻ 0`,
`D Ψ_old(L, R)[dL, dR] = tr((∇_L Ψ_old)ᵀ dL) + tr((∇_R Ψ_old)ᵀ dR)`. -/
theorem hasFDerivAt_psiOld {α : ℝ} (hα : α = (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ))
    (hn : 0 < (Fintype.card ι : ℝ)) (hp : 0 < (Fintype.card κ : ℝ))
    (g : Matrix κ K ℝ) (h : Matrix ι K ℝ) (L : ι → K → ℝ) (R : κ → K → ℝ)
    (hL : (ΓL L).PosDef) (hR : (ΓR R).PosDef) :
    HasFDerivAt (fun x : (ι → K → ℝ) × (κ → K → ℝ) => psiOld α g h x.1 x.2)
      ((frobCLM (gradL_psiOld α g h L R hL)).comp (ContinuousLinearMap.fst ℝ _ _) +
       (frobCLM (gradR_psiOld α g h L R hR)).comp (ContinuousLinearMap.snd ℝ _ _))
      (L, R) := by
  let trB : (K → K → ℝ) →L[ℝ] (K → K → ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ (fun A B : K → K → ℝ => trace (Matrix.of A * Matrix.of B))
        (fun A₁ A₂ B => by
          show trace ((Matrix.of A₁ + Matrix.of A₂) * Matrix.of B) = _
          rw [Matrix.add_mul, trace_add])
        (fun c A B => by
          show trace ((c • Matrix.of A) * Matrix.of B) = _
          rw [Matrix.smul_mul, trace_smul])
        (fun A B₁ B₂ => by
          show trace (Matrix.of A * (Matrix.of B₁ + Matrix.of B₂)) = _
          rw [Matrix.mul_add, trace_add])
        (fun c A B => by
          show trace (Matrix.of A * (c • Matrix.of B)) = _
          rw [Matrix.mul_smul, trace_smul]))
      ((Fintype.card K : ℝ) ^ 2)
      (fun A B => by
        show ‖trace (Matrix.of A * Matrix.of B)‖ ≤ (Fintype.card K : ℝ) ^ 2 * ‖A‖ * ‖B‖
        calc ‖trace (Matrix.of A * Matrix.of B)‖ = |∑ i, ∑ j, A i j * B j i| := by
              simp [trace, diag_apply, Matrix.mul_apply, Real.norm_eq_abs]
          _ ≤ ∑ i, ∑ j, |A i j * B j i| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _i : K, ∑ _j : K, ‖A‖ * ‖B‖ :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                rw [abs_mul]
                exact mul_le_mul
                  ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i))
                  ((norm_le_pi_norm (B j) i).trans (norm_le_pi_norm B j))
                  (abs_nonneg _) (norm_nonneg _)
          _ = (Fintype.card K : ℝ) ^ 2 * ‖A‖ * ‖B‖ := by simp [sq]; ring)
  let gRCLM : (κ → K → ℝ) →L[ℝ] (K → K → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun R' => Matrix.of.symm (gᵀ * Matrix.of R')
      map_add' := fun R₁ R₂ => by
        show Matrix.of.symm (gᵀ * (Matrix.of R₁ + Matrix.of R₂)) = _
        rw [Matrix.mul_add]; rfl
      map_smul' := fun c R' => by
        show Matrix.of.symm (gᵀ * (c • Matrix.of R')) = _
        rw [Matrix.mul_smul]; rfl }
  let hLCLM : (ι → K → ℝ) →L[ℝ] (K → K → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun L' => Matrix.of.symm (hᵀ * Matrix.of L')
      map_add' := fun L₁ L₂ => by
        show Matrix.of.symm (hᵀ * (Matrix.of L₁ + Matrix.of L₂)) = _
        rw [Matrix.mul_add]; rfl
      map_smul' := fun c L' => by
        show Matrix.of.symm (hᵀ * (c • Matrix.of L')) = _
        rw [Matrix.mul_smul]; rfl }
  have hsL : DifferentiableAt ℝ (fun L' : ι → K → ℝ => Matrix.of.symm (CFC.sqrt (ΓL L'))) L := by
    have h1 := (hasFDerivAt_matSqrtSym ⟨Matrix.of.symm (ΓL L), transpose_ΓL L⟩ hL).comp L
      (hasFDerivAt_gram (Fintype.card ι : ℝ)⁻¹ L)
    exact ((SymMat K).subtypeL.hasFDerivAt.comp L h1).differentiableAt
  have hsR : DifferentiableAt ℝ (fun R' : κ → K → ℝ => Matrix.of.symm (CFC.sqrt (ΓR R'))) R := by
    have h1 := (hasFDerivAt_matSqrtSym ⟨Matrix.of.symm (ΓR R), transpose_ΓR R⟩ hR).comp R
      (hasFDerivAt_gram (Fintype.card κ : ℝ)⁻¹ R)
    exact ((SymMat K).subtypeL.hasFDerivAt.comp R h1).differentiableAt
  have ht1 : DifferentiableAt ℝ (fun x : (ι → K → ℝ) × (κ → K → ℝ) =>
      Real.sqrt α * trace (gᵀ * Matrix.of x.2 * CFC.sqrt (ΓL x.1))) (L, R) := by
    have hfst : DifferentiableAt ℝ (fun x : (ι → K → ℝ) × (κ → K → ℝ) =>
        Matrix.of.symm (CFC.sqrt (ΓL x.1))) (L, R) :=
      DifferentiableAt.comp (L, R) (g := fun L' : ι → K → ℝ => Matrix.of.symm (CFC.sqrt (ΓL L')))
        (f := Prod.fst) hsL (differentiableAt_fst (𝕜 := ℝ))
    have hsnd : DifferentiableAt ℝ (fun x : (ι → K → ℝ) × (κ → K → ℝ) => gRCLM x.2) (L, R) :=
      gRCLM.differentiableAt.comp (L, R) (differentiableAt_snd (𝕜 := ℝ))
    have hp1 := hsnd.prodMk hfst
    exact ((trB.isBoundedBilinearMap.hasFDerivAt _).differentiableAt.comp (L, R) hp1).const_mul
      (Real.sqrt α)
  have ht2 : DifferentiableAt ℝ (fun x : (ι → K → ℝ) × (κ → K → ℝ) =>
      trace (hᵀ * Matrix.of x.1 * CFC.sqrt (ΓR x.2))) (L, R) := by
    have hfst : DifferentiableAt ℝ (fun x : (ι → K → ℝ) × (κ → K → ℝ) => hLCLM x.1) (L, R) :=
      hLCLM.differentiableAt.comp (L, R) (differentiableAt_fst (𝕜 := ℝ))
    have hsnd : DifferentiableAt ℝ (fun x : (ι → K → ℝ) × (κ → K → ℝ) =>
        Matrix.of.symm (CFC.sqrt (ΓR x.2))) (L, R) :=
      DifferentiableAt.comp (L, R) (g := fun R' : κ → K → ℝ => Matrix.of.symm (CFC.sqrt (ΓR R')))
        (f := Prod.snd) hsR (differentiableAt_snd (𝕜 := ℝ))
    have hp2 := hfst.prodMk hsnd
    exact (trB.isBoundedBilinearMap.hasFDerivAt _).differentiableAt.comp (L, R) hp2
  have hdiff : DifferentiableAt ℝ (fun x : (ι → K → ℝ) × (κ → K → ℝ) => psiOld α g h x.1 x.2)
      (L, R) := ht1.add ht2
  have hF := hdiff.hasFDerivAt
  have hL_eq : (fderiv ℝ (fun x : (ι → K → ℝ) × (κ → K → ℝ) => psiOld α g h x.1 x.2) (L, R)).comp
      (ContinuousLinearMap.inl ℝ (ι → K → ℝ) (κ → K → ℝ)) =
      frobCLM (gradL_psiOld α g h L R hL) := by
    have hcomp := HasFDerivAt.comp (g := fun x : (ι → K → ℝ) × (κ → K → ℝ) => psiOld α g h x.1 x.2)
      (f := fun L' : ι → K → ℝ => (L', R)) L hF
      ((hasFDerivAt_id L).prodMk (hasFDerivAt_const R L))
    have hL' := hasFDerivAt_psiOld_L hα hn hp g h L R hL
    have heq := hcomp.unique hL'
    ext dL
    have := congrArg (fun T => T dL) heq
    simpa using this
  have hR_eq : (fderiv ℝ (fun x : (ι → K → ℝ) × (κ → K → ℝ) => psiOld α g h x.1 x.2) (L, R)).comp
      (ContinuousLinearMap.inr ℝ (ι → K → ℝ) (κ → K → ℝ)) =
      frobCLM (gradR_psiOld α g h L R hR) := by
    have hcomp := HasFDerivAt.comp (g := fun x : (ι → K → ℝ) × (κ → K → ℝ) => psiOld α g h x.1 x.2)
      (f := fun R' : κ → K → ℝ => (L, R')) R hF
      ((hasFDerivAt_const L R).prodMk (hasFDerivAt_id R))
    have hR' := hasFDerivAt_psiOld_R hα hn hp g h L R hR
    have heq := hcomp.unique hR'
    ext dR
    have := congrArg (fun T => T dR) heq
    simpa using this
  have hder : fderiv ℝ (fun x : (ι → K → ℝ) × (κ → K → ℝ) => psiOld α g h x.1 x.2) (L, R) =
      (frobCLM (gradL_psiOld α g h L R hL)).comp (ContinuousLinearMap.fst ℝ _ _) +
      (frobCLM (gradR_psiOld α g h L R hR)).comp (ContinuousLinearMap.snd ℝ _ _) := by
    apply ContinuousLinearMap.ext
    rintro ⟨dL, dR⟩
    have hsplit : (dL, dR) = ContinuousLinearMap.inl ℝ (ι → K → ℝ) (κ → K → ℝ) dL +
        ContinuousLinearMap.inr ℝ (ι → K → ℝ) (κ → K → ℝ) dR := by
      ext <;> simp
    conv_lhs => rw [hsplit]
    rw [map_add]
    have e1 := congrArg (fun T => T dL) hL_eq
    have e2 := congrArg (fun T => T dR) hR_eq
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at e1 e2 ⊢
    rw [e1, e2]
  rwa [hder] at hF

end PsiOld

/-! ### Row problems and `lem:reduction` -/

section Reduction

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

/-- The `θ`-row objective `ω^L_{θ, i}(ℓ) = f^L_i(ℓ) + ℓ ⬝ᵥ (Γ_R^{1/2} h_i) + ℓ ⬝ᵥ (S̃_L(θ) ℓ)`. -/
noncomputable def rowObjL (α : ℝ) (h : Matrix ι K ℝ) (fL : ι → (K → ℝ) → ℝ)
    (θ : Collective K) (hL : θ.ΓL.PosDef) (i : ι) (ℓ : K → ℝ) : ℝ :=
  fL i ℓ + ℓ ⬝ᵥ (CFC.sqrt θ.ΓR *ᵥ h i) + ℓ ⬝ᵥ (tildeSL α θ hL *ᵥ ℓ)

/-- The `θ`-row objective `ω^R_{θ, j}(ρ) = f^R_j(ρ) + √α ρ ⬝ᵥ (Γ_L^{1/2} g_j) + ρ ⬝ᵥ (S̃_R(θ) ρ)`. -/
noncomputable def rowObjR (α : ℝ) (g : Matrix κ K ℝ) (fR : κ → (K → ℝ) → ℝ)
    (θ : Collective K) (hR : θ.ΓR.PosDef) (j : κ) (ρ : K → ℝ) : ℝ :=
  fR j ρ + Real.sqrt α * (ρ ⬝ᵥ (CFC.sqrt θ.ΓL *ᵥ g j)) + ρ ⬝ᵥ (tildeSR α θ hR *ᵥ ρ)

/-- Gradient of `ω^L_{θ, i}`: `∇f^L_i(ℓ) + Γ_R^{1/2} h_i + 2 S̃_L(θ) ℓ`. -/
noncomputable def rowGradL (α : ℝ) (h : Matrix ι K ℝ) (gfL : ι → (K → ℝ) → (K → ℝ))
    (θ : Collective K) (hL : θ.ΓL.PosDef) (i : ι) (ℓ : K → ℝ) : K → ℝ :=
  gfL i ℓ + CFC.sqrt θ.ΓR *ᵥ h i + (2 : ℝ) • (tildeSL α θ hL *ᵥ ℓ)

/-- Gradient of `ω^R_{θ, j}`: `∇f^R_j(ρ) + √α Γ_L^{1/2} g_j + 2 S̃_R(θ) ρ`. -/
noncomputable def rowGradR (α : ℝ) (g : Matrix κ K ℝ) (gfR : κ → (K → ℝ) → (K → ℝ))
    (θ : Collective K) (hR : θ.ΓR.PosDef) (j : κ) (ρ : K → ℝ) : K → ℝ :=
  gfR j ρ + Real.sqrt α • (CFC.sqrt θ.ΓL *ᵥ g j) + (2 : ℝ) • (tildeSR α θ hR *ᵥ ρ)

/-- Continuous linear map `d ↦ v ⬝ᵥ d` on `K → ℝ`. -/
noncomputable def dotCLM (v : K → ℝ) : (K → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d => v ⬝ᵥ d
      map_add' := fun d₁ d₂ => dotProduct_add v d₁ d₂
      map_smul' := fun c d => by simp [dotProduct_smul] }

@[simp]
lemma dotCLM_apply (v d : K → ℝ) : dotCLM v d = v ⬝ᵥ d := rfl

private lemma hasFDerivAt_quad_sym {S : Matrix K K ℝ} (hS : Sᵀ = S) (x : K → ℝ) :
    HasFDerivAt (fun y : K → ℝ => y ⬝ᵥ (S *ᵥ y)) (dotCLM ((2 : ℝ) • (S *ᵥ x))) x := by
  let S' : K → K → ℝ := Matrix.of.symm S
  let B : (K → ℝ) →L[ℝ] (K → ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ (fun u v : K → ℝ => u ⬝ᵥ (S *ᵥ v))
        (fun u₁ u₂ v => add_dotProduct u₁ u₂ _)
        (fun c u v => smul_dotProduct c u _)
        (fun u v₁ v₂ => by rw [Matrix.mulVec_add, dotProduct_add])
        (fun c u v => by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]))
      ((Fintype.card K : ℝ) ^ 2 * ‖S'‖)
      (fun u v => by
        show ‖u ⬝ᵥ (S *ᵥ v)‖ ≤ (Fintype.card K : ℝ) ^ 2 * ‖S'‖ * ‖u‖ * ‖v‖
        calc ‖u ⬝ᵥ (S *ᵥ v)‖ = |∑ i, u i * ∑ j, S i j * v j| := by
              simp [dotProduct, mulVec, Real.norm_eq_abs]
          _ ≤ ∑ i, ∑ j, |u i * (S i j * v j)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
              rw [abs_mul]
              calc |u i| * |∑ j, S i j * v j|
                  ≤ |u i| * ∑ j, |S i j * v j| :=
                    mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
                _ = ∑ j, |u i * (S i j * v j)| := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => (abs_mul _ _).symm
          _ ≤ ∑ _i : K, ∑ _j : K, ‖S'‖ * ‖u‖ * ‖v‖ :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_mul]
                have hu : |u i| ≤ ‖u‖ := norm_le_pi_norm u i
                have hv : |v j| ≤ ‖v‖ := norm_le_pi_norm v j
                have hSm : |S i j| ≤ ‖S'‖ :=
                  (norm_le_pi_norm (S' i) j).trans (norm_le_pi_norm S' i)
                calc |u i| * (|S i j| * |v j|) = |S i j| * |u i| * |v j| := by ring
                  _ ≤ ‖S'‖ * ‖u‖ * ‖v‖ :=
                    mul_le_mul (mul_le_mul hSm hu (abs_nonneg _) (norm_nonneg _)) hv
                      (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = (Fintype.card K : ℝ) ^ 2 * ‖S'‖ * ‖u‖ * ‖v‖ := by simp [sq]; ring)
  have hdiag : HasFDerivAt (fun y : K → ℝ => (y, y))
      ((ContinuousLinearMap.id ℝ (K → ℝ)).prod (ContinuousLinearMap.id ℝ (K → ℝ))) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_id x)
  have hB := HasFDerivAt.comp (g := fun p : (K → ℝ) × (K → ℝ) => B p.1 p.2)
    (f := fun y : K → ℝ => (y, y)) x (B.isBoundedBilinearMap.hasFDerivAt (x, x)) hdiag
  have hfun : ((fun p : (K → ℝ) × (K → ℝ) => B p.1 p.2) ∘ fun y : K → ℝ => (y, y)) =
      (fun y : K → ℝ => y ⬝ᵥ (S *ᵥ y)) := rfl
  have hder : (B.isBoundedBilinearMap.deriv (x, x)).comp
      ((ContinuousLinearMap.id ℝ (K → ℝ)).prod (ContinuousLinearMap.id ℝ (K → ℝ))) =
      dotCLM ((2 : ℝ) • (S *ᵥ x)) := by
    ext d
    simp only [dotCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply, B,
      LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply, smul_dotProduct, smul_eq_mul]
    have hsym : d ⬝ᵥ S *ᵥ x = x ⬝ᵥ S *ᵥ d := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hS, dotProduct_comm]
    rw [dotProduct_comm (S *ᵥ x) d, hsym]
    ring
  rwa [hfun, hder] at hB

/-- `rowGradL` is the exact gradient of the `θ`-row objective `rowObjL`. -/
lemma hasFDerivAt_rowObjL (α : ℝ) (h : Matrix ι K ℝ) {fL : ι → (K → ℝ) → ℝ}
    {gfL : ι → (K → ℝ) → (K → ℝ)}
    (hfL : ∀ i ℓ, HasFDerivAt (fL i) (dotCLM (gfL i ℓ)) ℓ)
    (θ : Collective K) (hL : θ.ΓL.PosDef) (i : ι) (ℓ : K → ℝ) :
    HasFDerivAt (rowObjL α h fL θ hL i) (dotCLM (rowGradL α h gfL θ hL i ℓ)) ℓ := by
  have h1 := hfL i ℓ
  have h2 : HasFDerivAt (fun y : K → ℝ => y ⬝ᵥ (CFC.sqrt θ.ΓR *ᵥ h i))
      (dotCLM (CFC.sqrt θ.ΓR *ᵥ h i)) ℓ := by
    have := (dotCLM (CFC.sqrt θ.ΓR *ᵥ h i)).hasFDerivAt (x := ℓ)
    have heq : (fun y : K → ℝ => y ⬝ᵥ (CFC.sqrt θ.ΓR *ᵥ h i)) =
        (dotCLM (CFC.sqrt θ.ΓR *ᵥ h i)) := by
      ext y; exact dotProduct_comm _ _
    rwa [heq]
  have h3 := hasFDerivAt_quad_sym (transpose_tildeSL α θ hL) ℓ
  have htot := (h1.add h2).add h3
  have hd : dotCLM (rowGradL α h gfL θ hL i ℓ) =
      dotCLM (gfL i ℓ) + dotCLM (CFC.sqrt θ.ΓR *ᵥ h i) +
      dotCLM ((2 : ℝ) • (tildeSL α θ hL *ᵥ ℓ)) := by
    ext d; simp [rowGradL, add_dotProduct]
  rw [hd]
  exact htot

/-- `rowGradR` is the exact gradient of the `θ`-row objective `rowObjR`. -/
lemma hasFDerivAt_rowObjR (α : ℝ) (g : Matrix κ K ℝ) {fR : κ → (K → ℝ) → ℝ}
    {gfR : κ → (K → ℝ) → (K → ℝ)}
    (hfR : ∀ j ρ, HasFDerivAt (fR j) (dotCLM (gfR j ρ)) ρ)
    (θ : Collective K) (hR : θ.ΓR.PosDef) (j : κ) (ρ : K → ℝ) :
    HasFDerivAt (rowObjR α g fR θ hR j) (dotCLM (rowGradR α g gfR θ hR j ρ)) ρ := by
  have h1 := hfR j ρ
  have h2 : HasFDerivAt (fun y : K → ℝ => Real.sqrt α * (y ⬝ᵥ (CFC.sqrt θ.ΓL *ᵥ g j)))
      (dotCLM (Real.sqrt α • (CFC.sqrt θ.ΓL *ᵥ g j))) ρ := by
    have := (dotCLM (Real.sqrt α • (CFC.sqrt θ.ΓL *ᵥ g j))).hasFDerivAt (x := ρ)
    have heq : (fun y : K → ℝ => Real.sqrt α * (y ⬝ᵥ (CFC.sqrt θ.ΓL *ᵥ g j))) =
        (dotCLM (Real.sqrt α • (CFC.sqrt θ.ΓL *ᵥ g j))) := by
      ext y; simp [dotProduct_comm]
    rwa [heq]
  have h3 := hasFDerivAt_quad_sym (transpose_tildeSR α θ hR) ρ
  have htot := (h1.add h2).add h3
  have hd : dotCLM (rowGradR α g gfR θ hR j ρ) =
      dotCLM (gfR j ρ) + dotCLM (Real.sqrt α • (CFC.sqrt θ.ΓL *ᵥ g j)) +
      dotCLM ((2 : ℝ) • (tildeSR α θ hR *ᵥ ρ)) := by
    ext d; simp [rowGradR, add_dotProduct]
  rw [hd]
  exact htot

/-- The full classical Gordon auxiliary objective
`Ω_aux(L, R) = Ψ_old(L, R) + ∑ i, f^L_i(L_i) + ∑ j, f^R_j(R_j)`. -/
noncomputable def omegaAux (α : ℝ) (g : Matrix κ K ℝ) (h : Matrix ι K ℝ)
    (fL : ι → (K → ℝ) → ℝ) (fR : κ → (K → ℝ) → ℝ)
    (x : (ι → K → ℝ) × (κ → K → ℝ)) : ℝ :=
  psiOld α g h x.1 x.2 + ∑ i, fL i (x.1 i) + ∑ j, fR j (x.2 j)

private lemma trace_transpose_mul_of {m K : Type*} [Fintype m] [Fintype K]
    [DecidableEq m] [DecidableEq K] (A : Matrix m K ℝ) (B : m → K → ℝ) :
    trace (Aᵀ * Matrix.of B) = ∑ r : m, A r ⬝ᵥ B r := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, dotProduct, Matrix.of_apply]
  rw [Finset.sum_comm]

/-- Fréchet derivative of `Ω_aux` at `(L, R)` where `Γ_L(L), Γ_R(R) ≻ 0`. -/
theorem hasFDerivAt_omegaAux {α : ℝ} (hα : α = (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ))
    (hn : 0 < (Fintype.card ι : ℝ)) (hp : 0 < (Fintype.card κ : ℝ))
    (g : Matrix κ K ℝ) (h : Matrix ι K ℝ)
    {fL : ι → (K → ℝ) → ℝ} {gfL : ι → (K → ℝ) → (K → ℝ)}
    {fR : κ → (K → ℝ) → ℝ} {gfR : κ → (K → ℝ) → (K → ℝ)}
    (hfL : ∀ i ℓ, HasFDerivAt (fL i) (dotCLM (gfL i ℓ)) ℓ)
    (hfR : ∀ j ρ, HasFDerivAt (fR j) (dotCLM (gfR j ρ)) ρ)
    (L : ι → K → ℝ) (R : κ → K → ℝ) (hL : (ΓL L).PosDef) (hR : (ΓR R).PosDef) :
    HasFDerivAt (omegaAux α g h fL fR)
      ((frobCLM (Matrix.of fun i => rowGradL α h gfL (theta g h L R) hL i (L i))).comp
          (ContinuousLinearMap.fst ℝ _ _) +
       (frobCLM (Matrix.of fun j => rowGradR α g gfR (theta g h L R) hR j (R j))).comp
          (ContinuousLinearMap.snd ℝ _ _))
      (L, R) := by
  have hψ := hasFDerivAt_psiOld hα hn hp g h L R hL hR
  have hFL : HasFDerivAt (fun x : (ι → K → ℝ) × (κ → K → ℝ) => ∑ i, fL i (x.1 i))
      (∑ i : ι, (dotCLM (gfL i (L i))).comp
        ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (ι → K → ℝ) (κ → K → ℝ)))) (L, R) :=
    HasFDerivAt.fun_sum fun i _ =>
      (hfL i (L i)).comp (L, R)
        (((ContinuousLinearMap.proj (R := ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (ι → K → ℝ) (κ → K → ℝ))).hasFDerivAt)
  have hFR : HasFDerivAt (fun x : (ι → K → ℝ) × (κ → K → ℝ) => ∑ j, fR j (x.2 j))
      (∑ j : κ, (dotCLM (gfR j (R j))).comp
        ((ContinuousLinearMap.proj (R := ℝ) j).comp
          (ContinuousLinearMap.snd ℝ (ι → K → ℝ) (κ → K → ℝ)))) (L, R) :=
    HasFDerivAt.fun_sum fun j _ =>
      (hfR j (R j)).comp (L, R)
        (((ContinuousLinearMap.proj (R := ℝ) j).comp
          (ContinuousLinearMap.snd ℝ (ι → K → ℝ) (κ → K → ℝ))).hasFDerivAt)
  have htot := (hψ.add hFL).add hFR
  have hder :
      ((frobCLM (gradL_psiOld α g h L R hL)).comp (ContinuousLinearMap.fst ℝ _ _) +
        (frobCLM (gradR_psiOld α g h L R hR)).comp (ContinuousLinearMap.snd ℝ _ _)) +
      (∑ i : ι, (dotCLM (gfL i (L i))).comp
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _))) +
      (∑ j : κ, (dotCLM (gfR j (R j))).comp
        ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.snd ℝ _ _))) =
      (frobCLM (Matrix.of fun i => rowGradL α h gfL (theta g h L R) hL i (L i))).comp
          (ContinuousLinearMap.fst ℝ _ _) +
       (frobCLM (Matrix.of fun j => rowGradR α g gfR (theta g h L R) hR j (R j))).comp
          (ContinuousLinearMap.snd ℝ _ _) := by
    apply ContinuousLinearMap.ext
    rintro ⟨dL, dR⟩
    have hrowL : ∀ i, (gradL_psiOld α g h L R hL) i =
        CFC.sqrt (ΓR R) *ᵥ h i + (2 : ℝ) • (tildeSL α (theta g h L R) hL *ᵥ L i) := fun i => by
      ext k
      have hRt : (CFC.sqrt (ΓR R))ᵀ = CFC.sqrt (ΓR R) := transpose_sqrt (ΓR R)
      have hSt : (tildeSL α (theta g h L R) hL)ᵀ = tildeSL α (theta g h L R) hL :=
        transpose_tildeSL α (theta g h L R) hL
      simp only [gradL_psiOld, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.of_apply, Pi.add_apply, Pi.smul_apply, mulVec, dotProduct, smul_eq_mul,
        Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun l _ => ?_
        have : CFC.sqrt (ΓR R) k l = CFC.sqrt (ΓR R) l k := congrFun (congrFun hRt l) k
        rw [this, mul_comm]
      · refine Finset.sum_congr rfl fun l _ => ?_
        have : tildeSL α (theta g h L R) hL k l = tildeSL α (theta g h L R) hL l k :=
          congrFun (congrFun hSt l) k
        rw [this]; ring
    have hrowR : ∀ j, (gradR_psiOld α g h L R hR) j =
        Real.sqrt α • (CFC.sqrt (ΓL L) *ᵥ g j) +
        (2 : ℝ) • (tildeSR α (theta g h L R) hR *ᵥ R j) := fun j => by
      ext k
      have hLt : (CFC.sqrt (ΓL L))ᵀ = CFC.sqrt (ΓL L) := transpose_sqrt (ΓL L)
      have hSt : (tildeSR α (theta g h L R) hR)ᵀ = tildeSR α (theta g h L R) hR :=
        transpose_tildeSR α (theta g h L R) hR
      simp only [gradR_psiOld, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.of_apply, Pi.add_apply, Pi.smul_apply, mulVec, dotProduct, smul_eq_mul,
        Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun l _ => ?_
        have : CFC.sqrt (ΓL L) k l = CFC.sqrt (ΓL L) l k := congrFun (congrFun hLt l) k
        rw [this]; ring
      · refine Finset.sum_congr rfl fun l _ => ?_
        have : tildeSR α (theta g h L R) hR k l = tildeSR α (theta g h L R) hR l k :=
          congrFun (congrFun hSt l) k
        rw [this]; ring
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sum_apply,
      ContinuousLinearMap.proj_apply, frobCLM_apply, dotCLM_apply, rowGradL, rowGradR]
    rw [trace_transpose_mul_of, trace_transpose_mul_of, trace_transpose_mul_of,
      trace_transpose_mul_of]
    have eL : ∑ i : ι, (gfL i (L i) + CFC.sqrt (ΓR R) *ᵥ h i +
          (2 : ℝ) • (tildeSL α (theta g h L R) hL *ᵥ L i)) ⬝ᵥ dL i =
        ∑ i : ι, (gradL_psiOld α g h L R hL) i ⬝ᵥ dL i + ∑ i : ι, gfL i (L i) ⬝ᵥ dL i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrowL i]
      simp only [add_dotProduct]
      ring
    have eR : ∑ j : κ, (gfR j (R j) + Real.sqrt α • (CFC.sqrt (ΓL L) *ᵥ g j) +
          (2 : ℝ) • (tildeSR α (theta g h L R) hR *ᵥ R j)) ⬝ᵥ dR j =
        ∑ j : κ, (gradR_psiOld α g h L R hR) j ⬝ᵥ dR j + ∑ j : κ, gfR j (R j) ⬝ᵥ dR j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hrowR j]
      simp only [add_dotProduct]
      ring
    change _ = ∑ i, (gfL i (L i) + CFC.sqrt (ΓR R) *ᵥ h i +
        (2 : ℝ) • (tildeSL α (theta g h L R) hL *ᵥ L i)) ⬝ᵥ dL i +
      ∑ j, (gfR j (R j) + Real.sqrt α • (CFC.sqrt (ΓL L) *ᵥ g j) +
        (2 : ℝ) • (tildeSR α (theta g h L R) hR *ᵥ R j)) ⬝ᵥ dR j
    rw [eL, eR]
    ring
  rwa [hder] at htot

/-- Stationarity of `Ω_aux` is equivalent to row-by-row stationarity of the `θ(L, R)`-row problems. -/
theorem grad_omegaAux_eq_zero_iff {α : ℝ} (hα : α = (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ))
    (hn : 0 < (Fintype.card ι : ℝ)) (hp : 0 < (Fintype.card κ : ℝ))
    (g : Matrix κ K ℝ) (h : Matrix ι K ℝ)
    {fL : ι → (K → ℝ) → ℝ} {gfL : ι → (K → ℝ) → (K → ℝ)}
    {fR : κ → (K → ℝ) → ℝ} {gfR : κ → (K → ℝ) → (K → ℝ)}
    (hfL : ∀ i ℓ, HasFDerivAt (fL i) (dotCLM (gfL i ℓ)) ℓ)
    (hfR : ∀ j ρ, HasFDerivAt (fR j) (dotCLM (gfR j ρ)) ρ)
    (L : ι → K → ℝ) (R : κ → K → ℝ) (hL : (ΓL L).PosDef) (hR : (ΓR R).PosDef) :
    fderiv ℝ (omegaAux α g h fL fR) (L, R) = 0 ↔
      (∀ i, rowGradL α h gfL (theta g h L R) hL i (L i) = 0) ∧
      (∀ j, rowGradR α g gfR (theta g h L R) hR j (R j) = 0) := by
  have hF := hasFDerivAt_omegaAux hα hn hp g h hfL hfR L R hL hR
  rw [hF.fderiv]
  set gL : ι → K → ℝ := fun i => rowGradL α h gfL (theta g h L R) hL i (L i)
  set gR : κ → K → ℝ := fun j => rowGradR α g gfR (theta g h L R) hR j (R j)
  constructor
  · intro h0
    have hgL : ∀ i, gL i = 0 := fun i => by
      have hval := congrArg (fun T => T (gL, 0)) h0
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply,
        frobCLM_apply] at hval
      have h0R : trace ((Matrix.of gR)ᵀ * Matrix.of (0 : κ → K → ℝ)) = 0 := by
        show trace ((Matrix.of gR)ᵀ * (0 : Matrix κ K ℝ)) = 0
        rw [Matrix.mul_zero, trace_zero]
      rw [h0R, add_zero] at hval
      have hsum : ∑ r : ι, ∑ k : K, gL r k * gL r k = 0 := by
        rw [Finset.sum_comm]
        simpa [trace, diag_apply, Matrix.mul_apply, transpose_apply] using hval
      have hnn : ∀ r ∈ (Finset.univ : Finset ι), 0 ≤ ∑ k : K, gL r k * gL r k := fun r _ =>
        Finset.sum_nonneg fun k _ => mul_self_nonneg _
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum i (Finset.mem_univ i)
      ext k
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (gL i k)).1 hi k
        (Finset.mem_univ k)
      exact mul_self_eq_zero.1 hk
    have hgR : ∀ j, gR j = 0 := fun j => by
      have hval := congrArg (fun T => T (0, gR)) h0
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply,
        frobCLM_apply] at hval
      have h0L : trace ((Matrix.of gL)ᵀ * Matrix.of (0 : ι → K → ℝ)) = 0 := by
        show trace ((Matrix.of gL)ᵀ * (0 : Matrix ι K ℝ)) = 0
        rw [Matrix.mul_zero, trace_zero]
      rw [h0L, zero_add] at hval
      have hsum : ∑ r : κ, ∑ k : K, gR r k * gR r k = 0 := by
        rw [Finset.sum_comm]
        simpa [trace, diag_apply, Matrix.mul_apply, transpose_apply] using hval
      have hnn : ∀ r ∈ (Finset.univ : Finset κ), 0 ≤ ∑ k : K, gR r k * gR r k := fun r _ =>
        Finset.sum_nonneg fun k _ => mul_self_nonneg _
      have hj := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum j (Finset.mem_univ j)
      ext k
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (gR j k)).1 hj k
        (Finset.mem_univ k)
      exact mul_self_eq_zero.1 hk
    exact ⟨hgL, hgR⟩
  · rintro ⟨hgL, hgR⟩
    have eL : Matrix.of gL = 0 := by ext i k; exact congrFun (hgL i) k
    have eR : Matrix.of gR = 0 := by ext j k; exact congrFun (hgR j) k
    apply ContinuousLinearMap.ext
    rintro ⟨dL, dR⟩
    simp [eL, eR]

private lemma rowGradL_congr {α : ℝ} {h : Matrix ι K ℝ} {gfL : ι → (K → ℝ) → (K → ℝ)}
    {θ₁ θ₂ : Collective K} {h1 : θ₁.ΓL.PosDef} {h2 : θ₂.ΓL.PosDef} (heq : θ₁ = θ₂) :
    rowGradL α h gfL θ₁ h1 = rowGradL α h gfL θ₂ h2 := by
  subst heq; rfl

private lemma rowGradR_congr {α : ℝ} {g : Matrix κ K ℝ} {gfR : κ → (K → ℝ) → (K → ℝ)}
    {θ₁ θ₂ : Collective K} {h1 : θ₁.ΓR.PosDef} {h2 : θ₂.ΓR.PosDef} (heq : θ₁ = θ₂) :
    rowGradR α g gfR θ₁ h1 = rowGradR α g gfR θ₂ h2 := by
  subst heq; rfl

/-- **`lem:reduction` (Reduction to a finite-dimensional fixed point)**:
Suppose on a set `U` of collective variables (with `Γ_L, Γ_R ≻ 0`), each `θ`-row problem has a
unique stationary point `Lsol θ`, `Rsol θ`, and put `Θ_n(θ) := θ(Lsol θ, Rsol θ)`. Then:
1. For any `(L, R)` with `θ(L, R) ∈ U`, `∇Ω_aux(L, R) = 0` if and only if
   `θ(L, R) = Θ_n(θ(L, R))` and `(L, R) = (Lsol (θ(L, R)), Rsol (θ(L, R)))`.
2. Conversely, every fixed point `θ ∈ U` of `Θ_n` gives a stationary point `(Lsol θ, Rsol θ)`
   of `Ω_aux` with `θ(Lsol θ, Rsol θ) = θ`. -/
theorem gordon_reduction {α : ℝ} (hα : α = (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ))
    (hn : 0 < (Fintype.card ι : ℝ)) (hp : 0 < (Fintype.card κ : ℝ))
    (g : Matrix κ K ℝ) (h : Matrix ι K ℝ)
    {fL : ι → (K → ℝ) → ℝ} {gfL : ι → (K → ℝ) → (K → ℝ)}
    {fR : κ → (K → ℝ) → ℝ} {gfR : κ → (K → ℝ) → (K → ℝ)}
    (hfL : ∀ i ℓ, HasFDerivAt (fL i) (dotCLM (gfL i ℓ)) ℓ)
    (hfR : ∀ j ρ, HasFDerivAt (fR j) (dotCLM (gfR j ρ)) ρ)
    (U : Set (Collective K))
    (hUL : ∀ θ ∈ U, θ.ΓL.PosDef) (hUR : ∀ θ ∈ U, θ.ΓR.PosDef)
    (Lsol : Collective K → ι → K → ℝ) (Rsol : Collective K → κ → K → ℝ)
    (hLsol : ∀ θ (hθ : θ ∈ U) i, rowGradL α h gfL θ (hUL θ hθ) i (Lsol θ i) = 0)
    (hRsol : ∀ θ (hθ : θ ∈ U) j, rowGradR α g gfR θ (hUR θ hθ) j (Rsol θ j) = 0)
    (hLuniq : ∀ θ (hθ : θ ∈ U) i ℓ, rowGradL α h gfL θ (hUL θ hθ) i ℓ = 0 → ℓ = Lsol θ i)
    (hRuniq : ∀ θ (hθ : θ ∈ U) j ρ, rowGradR α g gfR θ (hUR θ hθ) j ρ = 0 → ρ = Rsol θ j) :
    let Θn : Collective K → Collective K := fun θ => theta g h (Lsol θ) (Rsol θ)
    (∀ (L : ι → K → ℝ) (R : κ → K → ℝ), theta g h L R ∈ U →
      (fderiv ℝ (omegaAux α g h fL fR) (L, R) = 0 ↔
        theta g h L R = Θn (theta g h L R) ∧ L = Lsol (theta g h L R) ∧ R = Rsol (theta g h L R))) ∧
    (∀ θ ∈ U, Θn θ = θ →
      theta g h (Lsol θ) (Rsol θ) = θ ∧
      fderiv ℝ (omegaAux α g h fL fR) (Lsol θ, Rsol θ) = 0) := by
  intro Θn
  refine ⟨fun L R hθ => ?_, fun θ hθ hfix => ?_⟩
  · have hL : (ΓL L).PosDef := hUL _ hθ
    have hR : (ΓR R).PosDef := hUR _ hθ
    rw [grad_omegaAux_eq_zero_iff hα hn hp g h hfL hfR L R hL hR]
    constructor
    · rintro ⟨hgL, hgR⟩
      have eL : L = Lsol (theta g h L R) := by
        ext i k; exact congrFun (hLuniq _ hθ i (L i) (hgL i)) k
      have eR : R = Rsol (theta g h L R) := by
        ext j k; exact congrFun (hRuniq _ hθ j (R j) (hgR j)) k
      refine ⟨?_, eL, eR⟩
      change theta g h L R = theta g h (Lsol (theta g h L R)) (Rsol (theta g h L R))
      rw [← eL, ← eR]
    · rintro ⟨-, eL, eR⟩
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hi := hLsol (theta g h L R) hθ i
        rwa [← eL] at hi
      · have hj := hRsol (theta g h L R) hθ j
        rwa [← eR] at hj
  · refine ⟨hfix, ?_⟩
    have hL : (ΓL (Lsol θ)).PosDef := by
      have h1 : (theta g h (Lsol θ) (Rsol θ)).ΓL = θ.ΓL := congrArg Collective.ΓL hfix
      change (theta g h (Lsol θ) (Rsol θ)).ΓL.PosDef
      rw [h1]; exact hUL θ hθ
    have hR : (ΓR (Rsol θ)).PosDef := by
      have h1 : (theta g h (Lsol θ) (Rsol θ)).ΓR = θ.ΓR := congrArg Collective.ΓR hfix
      change (theta g h (Lsol θ) (Rsol θ)).ΓR.PosDef
      rw [h1]; exact hUR θ hθ
    rw [grad_omegaAux_eq_zero_iff hα hn hp g h hfL hfR (Lsol θ) (Rsol θ) hL hR]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [rowGradL_congr (h1 := hL) (h2 := hUL θ hθ) hfix]
      exact hLsol θ hθ i
    · rw [rowGradR_congr (h1 := hR) (h2 := hUR θ hθ) hfix]
      exact hRsol θ hθ j

end Reduction

end FrozenCGMT.Gauss
