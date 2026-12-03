/-
**The `R`-rows of the Galerkin BEN action** (`prop:ben-bd`, `thm:ben-K`).

Row variable `y = (W, ρ)` (`Sum.inl` = `W`, min; `Sum.inr` = `ρ`, max). With `w'(t) = Σ a_l φ^T_l(t)`, `w = ∫₀ᵗ w'`,
`ρ = Σ ρ_l φ^T_l` on `[0, T]` and `ŵ_a(s) = Σ a_l ∫₀ˢ φ_l` (so `w(Ts) = √T ŵ_a(s)`), the coordinates are
`W = T Ĝ a` with `(Ĝ a)_l = ∫₀¹ ŵ_a φ_l` (the Legendre coefficients of `w`), and the row objective
`∫₀ᵀ [λw²/2 − λρ²/2 + ρw'] + w(T)²/2` is the quadratic form `½⟪𝕄 y, y⟫` with
`𝕄 = [[ΓᵀH Γ, Γᵀ], [Γ, −λ]]`, `Γ = T⁻¹Ĝ⁻¹`, `aᵀHa = λT²∫₀¹ŵ_a² + Tŵ_a(1)²`.
`G0_inj` (from `G_inj`) makes `Ĝ` invertible; `W_block` gives `⟪J_R 𝕄 w, w⟫ ≥ λ‖w‖²`.
-/
import FrozenCGMT.BEN.RowL

open MeasureTheory intervalIntegral RealInnerProductSpace Polynomial Matrix

set_option linter.unusedSimpArgs false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.BENRow

open FrozenCGMT.Legendre

/-! ### The polynomial antiderivative -/

/-- `∫₀ˣ p`. -/
noncomputable def pint (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k / (k + 1)) * X ^ (k + 1)

lemma derivative_pint (p : ℝ[X]) : derivative (pint p) = p := by
  rw [pint, derivative_sum]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, Nat.cast_add_one, div_mul_cancel₀ _ (by positivity)]

lemma eval_zero_pint (p : ℝ[X]) : (pint p).eval 0 = 0 := by
  simp [pint, eval_finsetSum]

lemma natDegree_pint (p : ℝ[X]) : (pint p).natDegree ≤ p.natDegree + 1 :=
  natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.1 hk; omega)

lemma natDegree_phi (l : ℕ) : (phi l).natDegree ≤ l := (natDegree_C_mul_le _ _).trans (natDegree_Lp l).le

variable {Kg : ℕ}

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

/-- `P_l = ∫₀ˢ φ_l`. -/
noncomputable def Pm (l : Fin Kg) : ℝ[X] := pint (phi l)

/-- `ŵ_a = Σ_l a_l P_l`. -/
noncomputable def what (a : Fin Kg → ℝ) : ℝ[X] := ∑ l, C (a l) * Pm l

lemma eval_what (a : Fin Kg → ℝ) (x : ℝ) : (what a).eval x = ∑ l, a l * (Pm l).eval x := by
  simp [what, eval_finsetSum]

/-- `Ĝ_{lm} = ∫ P_m φ_l`. -/
noncomputable def G0 : Matrix (Fin Kg) (Fin Kg) ℝ := fun l m => ∫ x in (0:ℝ)..1, (Pm m).eval x * (phi l).eval x

lemma G0_mulVec (a : Fin Kg → ℝ) (l : Fin Kg) :
    (G0 *ᵥ a) l = ∫ x in (0:ℝ)..1, (what a).eval x * (phi l).eval x := by
  simp_rw [eval_what, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun m _ => ((iiP (Pm m) (phi l)).const_mul (a m)).congr
    (fun x _ => by (try simp only); ring)]
  simp only [mulVec, dotProduct, G0]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm, ← intervalIntegral.integral_const_mul]
  exact integral_congr fun x _ => by ring

lemma G0_inj : Function.Injective (Matrix.mulVecLin (G0 (Kg := Kg))) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h0 : ∀ l : Fin Kg, ∫ x in (0:ℝ)..1, (what a).eval x * (phi l).eval x = 0 := fun l => by
    rw [← G0_mulVec]; exact congrFun ha l
  have hw : what a = 0 := by
    refine G_inj (K := Kg) ?_ ?_ fun l hl => ?_
    · refine natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_C_mul_le _ _).trans ?_
      exact (natDegree_pint _).trans (by have := natDegree_phi l; omega)
    · simp [what, eval_finsetSum, Pm, eval_zero_pint]
    · have := h0 ⟨l, hl⟩
      simp only [phi, eval_mul, eval_C] at this
      have e : ∫ x in (0:ℝ)..1, (what a).eval x * (√(2 * (l:ℝ) + 1) * (Lp l).eval x) =
          √(2 * (l:ℝ) + 1) * ∫ x in (0:ℝ)..1, (what a).eval x * (Lp l).eval x := by
        rw [← intervalIntegral.integral_const_mul]; exact integral_congr fun x _ => by ring
      rw [e] at this
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have hd : ∑ l, C (a l) * phi l = 0 := by
    have := congrArg derivative hw
    simpa [what, derivative_sum, Pm, derivative_pint] using this
  funext m
  have hm := orthonormal
  have : ∫ x in (0:ℝ)..1, (∑ l, C (a l) * phi l).eval x * (phi m).eval x = a m := by
    simp only [eval_finsetSum, eval_mul, eval_C, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum fun (l : Fin Kg) _ => ((iiP (phi l) (phi m)).const_mul (a l)).congr
      (fun x _ => by (try simp only); ring)]
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul, orthonormal]
    rw [Finset.sum_eq_single m (fun l _ hl => by rw [if_neg (fun h => hl (Fin.ext h)), mul_zero])
      (fun h => absurd (Finset.mem_univ m) h)]
    simp
  rw [hd] at this
  simpa using this.symm

/-- `Ĝ⁻¹`. -/
noncomputable def Ginv : (Fin Kg → ℝ) ≃ₗ[ℝ] (Fin Kg → ℝ) := (LinearEquiv.ofInjectiveEndo _ G0_inj).symm

/-- `Γ = T⁻¹ Ĝ⁻¹`: `a = Γ W`. -/
noncomputable def Gam (T : ℝ) : Matrix (Fin Kg) (Fin Kg) ℝ := T⁻¹ • LinearMap.toMatrix' (Ginv (Kg := Kg)).toLinearMap

lemma G0_Gam (T : ℝ) (W : Fin Kg → ℝ) : G0 *ᵥ (Gam T *ᵥ W) = T⁻¹ • W := by
  rw [Gam, smul_mulVec, LinearMap.toMatrix'_mulVec, mulVec_smul]
  congr 1
  exact (LinearEquiv.ofInjectiveEndo _ G0_inj).apply_symm_apply W

/-! ### The quadratic form of `w` -/

/-- `I_{ml} = ∫₀¹ P_m P_l`. -/
noncomputable def Imat : Matrix (Fin Kg) (Fin Kg) ℝ := fun m l => ∫ x in (0:ℝ)..1, (Pm m).eval x * (Pm l).eval x

/-- `p_l = P_l(1)`. -/
noncomputable def pv : Fin Kg → ℝ := fun l => (Pm l).eval 1

/-- `H = λT² I + T p pᵀ`. -/
noncomputable def Hq (lam T : ℝ) : Matrix (Fin Kg) (Fin Kg) ℝ := (lam * T ^ 2) • Imat + T • vecMulVec pv pv

lemma Imat_symm : (Imat (Kg := Kg))ᵀ = Imat := by
  ext m l; simp only [transpose_apply, Imat]; exact integral_congr fun x _ => by ring

lemma Hq_symm (lam T : ℝ) : (Hq (Kg := Kg) lam T)ᵀ = Hq lam T := by
  rw [Hq, transpose_add, transpose_smul, transpose_smul, transpose_vecMulVec, Imat_symm]

lemma int_what_sq (a : Fin Kg → ℝ) :
    ∫ x in (0:ℝ)..1, (what a).eval x * (what a).eval x = a ⬝ᵥ (Imat *ᵥ a) := by
  simp_rw [eval_what, Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum (f := fun m x => ∑ l, a m * (Pm m).eval x * (a l * (Pm l).eval x))
    fun m _ => (continuous_finsetSum _ fun l _ =>
    (continuous_const.mul (Pm m).continuous).mul (continuous_const.mul (Pm l).continuous)).intervalIntegrable _ _]
  simp only [dotProduct, mulVec, Imat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_finsetSum (f := fun l x => a m * (Pm m).eval x * (a l * (Pm l).eval x))
    fun l _ => ((iiP (Pm m) (Pm l)).const_mul (a m * a l)).congr (fun x _ => by (try simp only); ring)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show a m * ((∫ x in (0:ℝ)..1, (Pm m).eval x * (Pm l).eval x) * a l) =
    (a m * a l) * ∫ x in (0:ℝ)..1, (Pm m).eval x * (Pm l).eval x by ring, ← intervalIntegral.integral_const_mul]
  exact integral_congr fun x _ => by (try simp only); ring

lemma quad (lam T : ℝ) (a : Fin Kg → ℝ) :
    a ⬝ᵥ (Hq lam T *ᵥ a) = lam * T ^ 2 * (∫ x in (0:ℝ)..1, (what a).eval x * (what a).eval x) +
      T * (what a).eval 1 ^ 2 := by
  rw [int_what_sq, Hq, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, eval_what]
  congr 1
  simp only [smul_eq_mul, vecMulVec_mulVec]
  simp [dotProduct, pv, sq, Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc]

/-- **The `W`-block**: `aᵀHa ≥ λ|W|²` for `a = ΓW`. -/
lemma Wblock {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 < T) (W : Fin Kg → ℝ) :
    lam * ∑ l, W l ^ 2 ≤ (Gam T *ᵥ W) ⬝ᵥ (Hq lam T *ᵥ (Gam T *ᵥ W)) := by
  set a := Gam T *ᵥ W
  have hb := W_block (what a) Kg (lam := lam * T) (by positivity)
  have hco : ∀ l : Fin Kg, ∫ x in (0:ℝ)..1, (what a).eval x * (phi l).eval x = T⁻¹ * W l := fun l => by
    rw [← G0_mulVec, G0_Gam]; rfl
  rw [← Fin.sum_univ_eq_sum_range (fun l => (∫ x in (0:ℝ)..1, (what a).eval x * (phi l).eval x) ^ 2)] at hb
  simp only [hco] at hb
  rw [quad]
  have e : lam * T * ∑ l : Fin Kg, (T⁻¹ * W l) ^ 2 = T⁻¹ * (lam * ∑ l, W l ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
  rw [e] at hb
  have := mul_le_mul_of_nonneg_left hb hT.le
  rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul] at this
  nlinarith

/-! ### The row operator -/

/-- The full row matrix `𝕄 = [[ΓᵀHΓ, Γᵀ], [Γ, −λ]]`. -/
noncomputable def Mbig (lam T : ℝ) : Matrix Ib Ib ℝ :=
  fromBlocks ((Gam T)ᵀ * Hq lam T * Gam T) (Gam T)ᵀ (Gam T) (-lam • (1 : Matrix (Fin Kg) (Fin Kg) ℝ))

lemma Mbig_symm (lam T : ℝ) : (Mbig (Kg := Kg) lam T)ᵀ = Mbig lam T := by
  rw [Mbig, fromBlocks_transpose, transpose_mul, transpose_mul, Hq_symm, transpose_transpose,
    transpose_smul, transpose_one, Matrix.mul_assoc]

/-- The operator of a matrix on `EB`. -/
noncomputable def Mop (M : Matrix Ib Ib ℝ) : EB →L[ℝ] EB :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (M *ᵥ fun i => y i)
      map_add' := fun x y => by
        ext i
        change (M *ᵥ ((fun i => x i) + fun i => y i)) i = _
        rw [mulVec_add]; rfl
      map_smul' := fun c x => by
        ext i
        change (M *ᵥ (c • fun i => x i)) i = _
        rw [mulVec_smul]; rfl }

@[simp] lemma Mop_apply (M : Matrix Ib Ib ℝ) (y : EB) (i : Ib) : Mop M y i = (M *ᵥ fun j => y j) i := rfl

lemma inner_dot (v w : EB) : ⟪v, w⟫ = (fun i => v i) ⬝ᵥ (fun i => w i) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma Mop_symm {M : Matrix Ib Ib ℝ} (hM : Mᵀ = M) (v w : EB) : ⟪Mop M v, w⟫ = ⟪v, Mop M w⟫ := by
  rw [inner_dot, inner_dot]
  change (M *ᵥ fun i => v i) ⬝ᵥ (fun i => w i) = (fun i => v i) ⬝ᵥ (M *ᵥ fun i => w i)
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hM]
  exact dotProduct_comm _ _

/-- `σ_R = −σ_L = (+1 on W, −1 on ρ)`. -/
def sR : Ib → ℝ := fun i => -sL i

lemma sR_sq (i : Ib) : sR i * sR i = 1 := by rcases i with i | i <;> simp [sR, sL]

lemma Jd_sR : Jd (sR (Kg := Kg)) = -Jd sL := by
  ext y i; simp [sR]

lemma elim_dot (u v x y : Fin Kg → ℝ) : Sum.elim u v ⬝ᵥ Sum.elim x y = u ⬝ᵥ x + v ⬝ᵥ y := by
  simp [dotProduct, Fintype.sum_sum_type]

lemma key (lam T : ℝ) (W ρ : Fin Kg → ℝ) :
    (Mbig lam T *ᵥ Sum.elim W ρ) ⬝ᵥ Sum.elim W (-ρ) =
      (Gam T *ᵥ W) ⬝ᵥ (Hq lam T *ᵥ (Gam T *ᵥ W)) + lam * (ρ ⬝ᵥ ρ) := by
  rw [Mbig, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, elim_dot]
  have t1 : (((Gam T)ᵀ * Hq lam T * Gam T) *ᵥ W) ⬝ᵥ W = (Gam T *ᵥ W) ⬝ᵥ (Hq lam T *ᵥ (Gam T *ᵥ W)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
  have t2 : ((Gam T)ᵀ *ᵥ ρ) ⬝ᵥ W = (Gam T *ᵥ W) ⬝ᵥ ρ := by
    rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
  have t4 : ((-lam • (1 : Matrix (Fin Kg) (Fin Kg) ℝ)) *ᵥ ρ) = -lam • ρ := by
    rw [smul_mulVec, one_mulVec]
  rw [add_dotProduct, add_dotProduct, t1, t2, t4, dotProduct_neg, dotProduct_neg, smul_dotProduct, smul_eq_mul]
  ring

/-- **(A3) for the `R`-rows**: `⟪J_R 𝕄 w, w⟫ ≥ λ‖w‖²`. -/
theorem hposR {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 < T) (w : EB) :
    lam * ‖w‖ ^ 2 ≤ ⟪Jd sR (Mop (Mbig lam T) w), w⟫ := by
  rw [inner_Jd, inner_dot]
  set W : Fin Kg → ℝ := fun l => w (Sum.inl l)
  set ρ : Fin Kg → ℝ := fun l => w (Sum.inr l)
  have hv : (fun i => w i) = Sum.elim W ρ := by funext i; rcases i with i | i <;> rfl
  have hJ : (fun i => Jd sR w i) = Sum.elim W (-ρ) := by
    funext i; rcases i with i | i <;> simp [sR, sL, W, ρ]
  have hM : (fun i => Mop (Mbig lam T) w i) = Mbig lam T *ᵥ Sum.elim W ρ := by rw [← hv]; rfl
  rw [hM, hJ, key]
  have hW := Wblock (Kg := Kg) hlam hT W
  have hn : ‖w‖ ^ 2 = ∑ l, W l ^ 2 + ρ ⬝ᵥ ρ := by
    rw [PsiHyp.sum_sq_split]; simp [dotProduct, sq, W, ρ]
  rw [hn]; nlinarith

end FrozenCGMT.BENRow
