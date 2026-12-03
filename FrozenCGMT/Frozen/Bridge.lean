/-
From the operator form of `prop:O1` / `prop:O2` (`Frozen/O1`, `Frozen/O2`) to the matrix form used by the
estimates (`Estimates/*`), on `E = ℝ^{(ι ⊕ κ) × K}` (rows `L_i`, `R_j`, columns `a ∈ K`).

* `mat`/`clm`: matrices ↔ operators, with `tr`, `∘`, `⟪·,·⟫` and application translated
  (`trL_eq`, `mat_comp`, `inner_eq`, `ofLp_apply`).
* `Coords m Λ`: the frozen model in coordinates. The Gaussian inputs are `X_ij` (`M_c = p^{-1/2}E_ij`,
  `n_c = 0`) and the coordinates of `ψ = Σ_l g_l w_l` (`M_c = 0`, `n_c = w_l`, `Σ_l w_l w_lᵀ = 𝒢(Q)`); the
  Onsager term is `𝒮₀ = -(I_n ⊗ χ⁰_R ⊕ I_p ⊗ (n/p)χ⁰_L)`; and `∇f` is row-separable in derivative form:
  `∇³f(z)[u]`, `∇⁴f(z)[a,b]` are the row-local matrices of the symmetric tensors `T z`, `F z`
  (assumption (A1) of Paper I).
* `RHS2_eq`, `RHS_eq`: the integrands of `prop:O2`, `prop:O1` are the paper's right-hand sides.
-/
import FrozenCGMT.Frozen.O2
import FrozenCGMT.Estimates.Sums

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Emat bd Smat Wmat Somat Rmat χL χR ΓL ΓR D4m Sym3 wv)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

/-! ### Matrices and operators -/

/-- The matrix of an operator. -/
noncomputable def mat (A : Sp →L[ℝ] Sp) : Matrix Ix Ix ℝ :=
  (Matrix.toEuclideanCLM (n := Ix) (𝕜 := ℝ)).symm A

/-- The operator of a matrix. -/
noncomputable def clm (A : Matrix Ix Ix ℝ) : Sp →L[ℝ] Sp := Matrix.toEuclideanCLM (n := Ix) (𝕜 := ℝ) A

@[simp] lemma clm_mat (A : Sp →L[ℝ] Sp) : clm (mat A) = A :=
  (Matrix.toEuclideanCLM (n := Ix) (𝕜 := ℝ)).apply_symm_apply A

@[simp] lemma mat_clm (A : Matrix Ix Ix ℝ) : mat (clm A) = A :=
  (Matrix.toEuclideanCLM (n := Ix) (𝕜 := ℝ)).symm_apply_apply A

lemma mat_comp (A B : Sp →L[ℝ] Sp) : mat (A ∘L B) = mat A * mat B :=
  map_mul (Matrix.toEuclideanCLM (n := Ix) (𝕜 := ℝ)).symm A B

lemma mat_sub (A B : Sp →L[ℝ] Sp) : mat (A - B) = mat A - mat B :=
  map_sub (Matrix.toEuclideanCLM (n := Ix) (𝕜 := ℝ)).symm A B

lemma mat_zero : mat (0 : Sp →L[ℝ] Sp) = 0 :=
  map_zero (Matrix.toEuclideanCLM (n := Ix) (𝕜 := ℝ)).symm

lemma ofLp_apply (A : Sp →L[ℝ] Sp) (x : Sp) : ofLp (A x) = mat A *ᵥ ofLp x := by
  conv_lhs => rw [← clm_mat A]
  rfl

lemma inner_eq (x y : Sp) : ⟪x, y⟫ = ofLp x ⬝ᵥ ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

lemma trL_eq (A : Sp →L[ℝ] Sp) : Frozen.Core.trL A = trace (mat A) := by
  rw [Frozen.Core.trL_apply]
  conv_lhs => rw [← clm_mat A]
  rw [show ((clm (mat A) : Sp →L[ℝ] Sp) : Sp →ₗ[ℝ] Sp) = Matrix.toEuclideanLin (mat A) from
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin _, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun Ix ℝ).toBasis, LinearMap.toMatrix_toLin]

lemma mat_entry (A : Sp →L[ℝ] Sp) (a b : Ix) :
    mat A a b = ⟪EuclideanSpace.single a (1 : ℝ), A (EuclideanSpace.single b 1)⟫ := by
  rw [inner_eq, ofLp_apply]
  simp [dotProduct, mulVec, Pi.single_apply]

lemma mat_symm {A : Sp →L[ℝ] Sp} (h : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) : (mat A)ᵀ = mat A := by
  ext a b
  rw [transpose_apply, mat_entry, mat_entry, ← h, real_inner_comm]

lemma vn_eq_norm (v : Ix → ℝ) : Est.vn v = ‖toLp 2 v‖ := by
  rw [Est.vn_eq_sqrt, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

lemma opLe_mat {A : Sp →L[ℝ] Sp} {c : ℝ} (h : ‖A‖ ≤ c) : Est.OpLe (mat A) c := by
  intro v
  rw [vn_eq_norm, vn_eq_norm]
  have : toLp 2 (mat A *ᵥ v) = A (toLp 2 v) := by
    apply (WithLp.linearEquiv 2 ℝ (Ix → ℝ)).injective
    simp [ofLp_apply]
  rw [this]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-! ### The frozen model in coordinates -/

variable {N : ℕ}

/-- The frozen model of Paper I in coordinates (see the module docstring). -/
structure Coords (m : Frozen.Model Sp N) (Λ : Type*) [Fintype Λ] where
  e : Fin (N + 1) ≃ (ι × κ) ⊕ Λ
  w : Λ → Ix → ℝ
  QL : Matrix K K ℝ
  QR : Matrix K K ℝ
  χ0L : Matrix K K ℝ
  χ0R : Matrix K K ℝ
  T : Sp → (ι ⊕ κ) → K → K → K → ℝ
  F : Sp → (ι ⊕ κ) → K → K → K → K → ℝ
  hMX : ∀ i j, m.M (e.symm (Sum.inl (i, j))) = clm ((Real.sqrt pR)⁻¹ • Emat i j)
  hnX : ∀ i j, m.nv (e.symm (Sum.inl (i, j))) = 0
  hMψ : ∀ l, m.M (e.symm (Sum.inr l)) = 0
  hnψ : ∀ l, m.nv (e.symm (Sum.inr l)) = toLp 2 (w l)
  hw : ∑ l, vecMulVec (w l) (w l) = bd QR ((nR / pR) • QL)
  hS0 : m.S0 = clm (-bd χ0R ((nR / pR) • χ0L))
  hD3 : ∀ z u, mat (m.D3 z u) = Est.D3 (T z) (ofLp u)
  hD4 : ∀ z a b, mat (m.D4 z a b) = D4m (F z) (ofLp a) (ofLp b)
  hT : ∀ z, Sym3 (T z)

variable {Λ : Type*} [Fintype Λ]

lemma sum3_rot {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    ∑ b, ∑ c, ∑ a, f b c a = ∑ a, ∑ c, ∑ b, f b c a := by
  refine (sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun a _ => Finset.sum_comm

/-- `tr(N ∇³f[u]) = wᵀu` with `w_c = Σ_{ab} ∂³_{abc}f N_ab`. -/
lemma trace_N_D3 {T : (ι ⊕ κ) → K → K → K → ℝ} (hT : Sym3 T) (Nm : Matrix Ix Ix ℝ)
    (u : Ix → ℝ) : trace (Nm * Est.D3 T u) = wv T Nm ⬝ᵥ u := by
  rw [trace_mul_comm, Est.trace_blockDiag_mul (Est.D3_blockDiag T u)]
  simp only [dotProduct, wv, Fintype.sum_prod_type, trace, diag_apply, Matrix.mul_apply, Est.dblk,
    Est.D3, if_true, Finset.sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [sum3_rot]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  have : T r a b c = T r c b a := by rw [hT.1 r a b c, hT.2 r b a c, hT.1 r b c a]
  rw [this]; ring

/-- `H⁻¹` as a matrix. -/
noncomputable def Gm (m : Frozen.Model Sp N) (θ : Frozen.Par N) : Matrix Ix Ix ℝ :=
  mat (m.HiX θ : Sp →L[ℝ] Sp)

local notation "𝔾[" m' "]" => Gm (ι := ι) (κ := κ) (K := K) m'


lemma ofLp_HiX {m : Frozen.Model Sp N} (θ : Frozen.Par N) (y : Sp) : ofLp (m.HiX θ y) = 𝔾[m] θ *ᵥ ofLp y := ofLp_apply _ _

lemma mat_Nop {m : Frozen.Model Sp N} (P : Sp →L[ℝ] Sp) (θ : Frozen.Par N) : mat (m.Nop P θ) = 𝔾[m] θ * mat P * 𝔾[m] θ := by
  simp only [Frozen.Core.Nop, mat_comp, Matrix.mul_assoc, Gm]

lemma G_symm (m : Frozen.Model Sp N) (θ : Frozen.Par N) : (𝔾[m] θ)ᵀ = 𝔾[m] θ :=
  mat_symm fun v w => by rw [Frozen.Core.HiX_eq, m.Hinv_sym]

variable {P : EuclideanSpace ℝ ((ι ⊕ κ) × K) →L[ℝ] EuclideanSpace ℝ ((ι ⊕ κ) × K)}

lemma Nm_symm (m : Frozen.Model Sp N) (hP : ∀ u w, ⟪P u, w⟫ = ⟪u, P w⟫) (θ : Frozen.Par N) :
    (mat (m.Nop P θ))ᵀ = mat (m.Nop P θ) := mat_symm (m.Nop_symm hP θ)

/-- `v = H⁻¹ w`. -/
lemma ofLp_vv {m : Frozen.Model Sp N} (C : Coords m Λ) (θ : Frozen.Par N) :
    ofLp (m.vv P θ) = 𝔾[m] θ *ᵥ wv (C.T (m.X θ)) (mat (m.Nop P θ)) := by
  funext a
  have h := m.trL_D3_Hi P θ (EuclideanSpace.single a 1)
  rw [inner_eq, trL_eq, mat_comp, C.hD3, ofLp_HiX, trace_N_D3 (C.hT _),
    Matrix.dotProduct_mulVec, ← mulVec_transpose, G_symm m] at h
  simpa [dotProduct, Pi.single_apply] using h.symm

/-! ### `prop:O2` in matrix form -/

/-- `𝒮₀` as a matrix. -/
noncomputable def S0m {m : Frozen.Model Sp N} (C : Coords m Λ) : Matrix Ix Ix ℝ :=
  -bd (ι := ι) (κ := κ) C.χ0R ((nR / pR) • C.χ0L)

lemma hc_sqrt : ((Real.sqrt pR)⁻¹) ^ 2 = pR⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

lemma M_ne {m : Frozen.Model Sp N} (C : Coords m Λ) [Nonempty K] (i : ι) (j : κ) : m.M (C.e.symm (Sum.inl (i, j))) ≠ 0 := by
  intro h
  have h' := congrArg mat h
  rw [C.hMX, mat_clm, mat_zero] at h'
  obtain ⟨a⟩ := ‹Nonempty K›
  have := congrFun (congrFun h' (Sum.inl i, a)) (Sum.inr j, a)
  have hp : 0 < pR := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨j⟩)
  simp [Emat] at this
  exact hp.ne' (by exact_mod_cast this)

/-- **`prop:O2`, integrand in matrix form**: `RHS2 = tr(NΔ𝒮) - vᵀΔ𝒮x + ½∇³f[v,Ξ-Ξ_Q] - ½∇⁴f[Ξ-Ξ_Q,N]
+ 𝒯(Ξ-Ξ_Q) - 2C₁`, with `Δ𝒮 = 𝒮[H⁻¹] + 𝒮₀`, `Ξ = H⁻¹WH⁻¹`, `Ξ_Q = H⁻¹ Σ_l w_l w_lᵀ H⁻¹`. -/
theorem RHS2_eq {m : Frozen.Model Sp N} (C : Coords m Λ) [Nonempty K] (hP : ∀ u w, ⟪P u, w⟫ = ⟪u, P w⟫) {s : ℝ} (h0 : 0 < s) (h1 : s < 1)
    (g : Fin (N + 1) → ℝ) :
    m.RHS2 P s (Frozen.Core.thS s g) =
      trace (mat (m.Nop P (Frozen.Core.thS s g)) * (Smat (𝔾[m] (Frozen.Core.thS s g)) + S0m C)) -
      ofLp (m.vv P (Frozen.Core.thS s g)) ⬝ᵥ
        ((Smat (𝔾[m] (Frozen.Core.thS s g)) + S0m C) *ᵥ ofLp (m.X (Frozen.Core.thS s g))) +
      Est.nabla3 (C.T (m.X (Frozen.Core.thS s g))) (ofLp (m.vv P (Frozen.Core.thS s g)))
        (𝔾[m] (Frozen.Core.thS s g) * Wmat (ofLp (m.X (Frozen.Core.thS s g))) * 𝔾[m] (Frozen.Core.thS s g) -
          𝔾[m] (Frozen.Core.thS s g) * (∑ l, vecMulVec (C.w l) (C.w l)) * 𝔾[m] (Frozen.Core.thS s g)) / 2 -
      Est.nabla4 (C.F (m.X (Frozen.Core.thS s g))) (mat (m.Nop P (Frozen.Core.thS s g)))
        (𝔾[m] (Frozen.Core.thS s g) * Wmat (ofLp (m.X (Frozen.Core.thS s g))) * 𝔾[m] (Frozen.Core.thS s g) -
          𝔾[m] (Frozen.Core.thS s g) * (∑ l, vecMulVec (C.w l) (C.w l)) * 𝔾[m] (Frozen.Core.thS s g)) / 2 +
      Est.calT (C.T (m.X (Frozen.Core.thS s g))) (𝔾[m] (Frozen.Core.thS s g)) (mat (m.Nop P (Frozen.Core.thS s g)))
        (𝔾[m] (Frozen.Core.thS s g) * Wmat (ofLp (m.X (Frozen.Core.thS s g))) * 𝔾[m] (Frozen.Core.thS s g) -
          𝔾[m] (Frozen.Core.thS s g) * (∑ l, vecMulVec (C.w l) (C.w l)) * 𝔾[m] (Frozen.Core.thS s g)) -
      2 * Est.C1 pR (C.T (m.X (Frozen.Core.thS s g))) (𝔾[m] (Frozen.Core.thS s g))
        (mat (m.Nop P (Frozen.Core.thS s g))) (ofLp (m.X (Frozen.Core.thS s g))) := by
  refine Eq.trans ?_ (Est.sum_O2 hc_sqrt (C.hT _) (C.F _) (G_symm m _) (Nm_symm m hP _) (S0m C) C.w
    (ofLp (m.vv P (Frozen.Core.thS s g))) (ofLp (m.X (Frozen.Core.thS s g))))
  unfold Frozen.Core.RHS2
  rw [m.Sterm_eq, ← C.e.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1; congr 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [m.κΨdd_X' hP h0 g _ (M_ne C i j)]
    simp only [trL_eq, mat_comp, inner_eq, ofLp_apply, C.hD3, C.hD4, C.hMX, mat_clm, Gm,
      Matrix.mul_assoc]
  · refine sum_congr rfl fun l _ => ?_
    rw [m.κΨdd_ψ P h1 g _ (C.hMψ l)]
    simp only [trL_eq, mat_comp, inner_eq, ofLp_apply, C.hD3, C.hD4, C.hnψ, mat_clm, Gm,
      Matrix.mul_assoc, ofLp_toLp]
  · simp only [trL_eq, mat_comp, inner_eq, ofLp_apply, C.hS0, mat_clm, S0m]

/-! ### `prop:O1` in matrix form -/

lemma D3_def {m : Frozen.Model Sp N} (z : Sp) : fderiv ℝ (fderiv ℝ m.gf) z = m.D3 z := rfl

lemma Hinv_X {m : Frozen.Model Sp N} (θ : Frozen.Par N) : m.Hinv θ (m.X θ) = m.HiX θ := rfl

/-- `u = H⁻¹∇Φ(x)`. -/
lemma ofLp_U {m : Frozen.Model Sp N} (o : Frozen.Obs Sp) (θ : Frozen.Par N) :
    ofLp (m.U o θ) = 𝔾[m] θ *ᵥ ofLp (o.gΦ (m.X θ)) := by
  rw [← m.Hinv_eq_of θ (m.X θ) (m.U_spec o θ), Hinv_X, ofLp_HiX]

/-- **`prop:O1`, integrand in matrix form**: `RHS = uᵀΔ𝒮x + ½tr(∇²Φ(Ξ-Ξ_Q)) - ½∇³f[u,Ξ-Ξ_Q]`. -/
theorem RHS_eq {m : Frozen.Model Sp N} (C : Coords m Λ) (o : Frozen.Obs Sp) (θ : Frozen.Par N) :
    m.RHS o θ =
      ofLp (m.U o θ) ⬝ᵥ ((Smat (𝔾[m] θ) + S0m C) *ᵥ ofLp (m.X θ)) +
      trace (mat (fderiv ℝ o.gΦ (m.X θ)) * (𝔾[m] θ * Wmat (ofLp (m.X θ)) * 𝔾[m] θ -
          𝔾[m] θ * (∑ l, vecMulVec (C.w l) (C.w l)) * 𝔾[m] θ)) / 2 -
      Est.nabla3 (C.T (m.X θ)) (ofLp (m.U o θ)) (𝔾[m] θ * Wmat (ofLp (m.X θ)) * 𝔾[m] θ -
          𝔾[m] θ * (∑ l, vecMulVec (C.w l) (C.w l)) * 𝔾[m] θ) / 2 := by
  refine Eq.trans ?_ (Est.sum_O1 hc_sqrt (C.hT _) (G_symm m _) (mat (fderiv ℝ o.gΦ (m.X θ))) (S0m C) C.w
    (ofLp (m.U o θ)) (ofLp (m.X θ)))
  unfold Frozen.Core.RHS
  rw [← C.e.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1; congr 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Frozen.Core.Tc, D3_def, Hinv_X, C.hnX, map_zero, ContinuousLinearMap.zero_apply,
      inner_zero_left, zero_div, add_zero, sub_zero]
    simp only [inner_eq, ofLp_apply, C.hD3, C.hMX, mat_clm, Gm]
  · refine sum_congr rfl fun l _ => ?_
    simp only [Frozen.Core.Tc, D3_def, Hinv_X, C.hMψ, map_zero, ContinuousLinearMap.zero_apply,
      inner_zero_left, inner_zero_right, zero_div, add_zero, sub_zero, zero_sub, zero_add]
    simp only [inner_eq, ofLp_apply, C.hD3, C.hnψ, mat_clm, Gm, ofLp_toLp]
  · simp only [inner_eq, ofLp_apply, C.hS0, mat_clm, S0m]

end FrozenCGMT.Bridge
