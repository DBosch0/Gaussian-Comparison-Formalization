/-
The row-average observables of **`cor:rowlaw`**: `Φ(z) = Σ_r w_r φ(z_r)` for a row function `φ ∈ C²` with
`‖∇φ(0)‖ ≤ h₁`, `‖∇²φ‖ ≤ h₂`, and weights `w_r ≥ 0` (`w = 1/n` on the `L`-rows for `n⁻¹Σ_i φ(ℓ_i)`, `w = 1/p` on
the `R`-rows for `p⁻¹Σ_j φ(ρ_j)`). They satisfy the observable hypotheses `Hyps.hg`, `Hyps.hM`
(`rowObs_hg`, `rowObs_hM`), so `obs_fluct` applies (`rowlaw_L`, `rowlaw_R`).
-/
import FrozenCGMT.Frozen.RowLaw

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (vn OpLe Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

/-! ### Row functions -/

/-- A row function: `φ ∈ C²` with `‖∇φ(0)‖ ≤ h₁` and `‖∇²φ‖ ≤ h₂`. -/
structure RowFn (K : Type*) [Fintype K] where
  φ : EuclideanSpace ℝ K → ℝ
  gφ : EuclideanSpace ℝ K → EuclideanSpace ℝ K
  hφ : ∀ y, HasFDerivAt φ (innerSL ℝ (gφ y)) y
  hgφ : ContDiff ℝ 1 gφ
  h₁ : ℝ
  h₂ : ℝ
  hb1 : ‖gφ 0‖ ≤ h₁
  hb2 : ∀ y, ‖fderiv ℝ gφ y‖ ≤ h₂

namespace RowFn

variable (F : RowFn K)

lemma h₂_nonneg : 0 ≤ F.h₂ := (norm_nonneg _).trans (F.hb2 0)
lemma h₁_nonneg : 0 ≤ F.h₁ := (norm_nonneg _).trans F.hb1

lemma differentiable_gφ : Differentiable ℝ F.gφ := F.hgφ.differentiable (by norm_num)

lemma norm_gφ_le (y : EK) : ‖F.gφ y‖ ≤ F.h₁ + F.h₂ * ‖y‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := F.gφ) (x := 0) (y := y)
    (fun z _ => F.differentiable_gφ z) (fun z _ => F.hb2 z) (Set.mem_univ _) (Set.mem_univ _)
  rw [sub_zero] at h
  have := norm_sub_norm_le (F.gφ y) (F.gφ 0)
  linarith [F.hb1]

lemma pg_φ : PolyGrowth F.φ := by
  refine ⟨|F.φ 0| + F.h₁ + F.h₂, 2, fun y => ?_⟩
  have hd : ∀ z, fderiv ℝ F.φ z = innerSL ℝ (F.gφ z) := fun z => (F.hφ z).fderiv
  have h := (convex_closedBall (0 : EK) ‖y‖).norm_image_sub_le_of_norm_fderiv_le (f := F.φ)
    (x := 0) (y := y) (C := F.h₁ + F.h₂ * ‖y‖) (fun z _ => (F.hφ z).differentiableAt)
    (fun z hz => by
      rw [hd, innerSL_apply_norm]
      have : ‖z‖ ≤ ‖y‖ := by simpa using hz
      have := F.norm_gφ_le z
      nlinarith [F.h₂_nonneg])
    (Metric.mem_closedBall_self (norm_nonneg y)) (by simp)
  rw [sub_zero, Real.norm_eq_abs] at h
  have h1 := F.h₁_nonneg; have h2 := F.h₂_nonneg; have hy := norm_nonneg y
  have : |F.φ y| ≤ |F.φ 0| + (F.h₁ + F.h₂ * ‖y‖) * ‖y‖ := by
    have := abs_sub_abs_le_abs_sub (F.φ y) (F.φ 0); linarith
  refine this.trans ?_
  have ha := abs_nonneg (F.φ 0)
  nlinarith [mul_nonneg ha hy, mul_nonneg h1 hy, mul_nonneg h2 hy, mul_nonneg (mul_nonneg ha hy) hy,
    mul_nonneg (mul_nonneg h1 hy) hy, mul_nonneg (mul_nonneg h2 hy) hy]

end RowFn

/-! ### Rows of `x` -/

/-- The row `z_r ∈ ℝ^k`. -/
noncomputable def rowL (r : ι ⊕ κ) : Sp →L[ℝ] EK :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => toLp 2 (fun a => z (r, a))
      map_add' := fun z w => by ext a; simp
      map_smul' := fun c z => by ext a; simp }

/-- The embedding of a row. -/
noncomputable def embL (r : ι ⊕ κ) : EK →L[ℝ] Sp :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => toLp 2 (fun p : Ix => if p.1 = r then y p.2 else 0)
      map_add' := fun y w => by ext p; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c y => by ext p; simp only [PiLp.smul_apply]; split_ifs <;> simp }

lemma rowL_apply (r : ι ⊕ κ) (z : Sp) (a : K) : rowL r z a = z (r, a) := rfl

lemma embL_apply (r : ι ⊕ κ) (y : EK) (p : Ix) :
    embL r y p = if p.1 = r then y p.2 else 0 := rfl

lemma inner_embL (r : ι ⊕ κ) (y : EK) (z : Sp) : ⟪embL r y, z⟫ = ⟪y, rowL r z⟫ := by
  simp only [PiLp.inner_apply, embL_apply, rowL_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r (fun r' _ h => by simp [h]) (by simp)]
  simp

/-- `‖Σ_r embL_r y_r‖² = Σ_r ‖y_r‖²`. -/
lemma norm_sum_embL_sq (y : ι ⊕ κ → EK) : ‖∑ r, embL r (y r)‖ ^ 2 = ∑ r, ‖y r‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  simp [embL_apply, -Fintype.sum_sum_type, Finset.sum_ite_eq]

/-- `Σ_r ‖z_r‖² = ‖z‖²`. -/
lemma sum_norm_rowL_sq (z : Sp) : ∑ r, ‖rowL r z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq z, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma norm_rowL_le (r : ι ⊕ κ) (z : Sp) : ‖rowL r z‖ ≤ ‖z‖ := by
  have h := single_le_sum (f := fun r => ‖rowL r z‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ r)
  rw [sum_norm_rowL_sq] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma norm_embL (r : ι ⊕ κ) (y : EK) : ‖embL r y‖ = ‖y‖ := by
  have h := norm_sum_embL_sq (fun r' => if r' = r then y else (0 : EK))
  simp only [apply_ite, map_zero, norm_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  rw [show (∑ x, (if x = r then ‖y‖ else 0) ^ 2) = ‖y‖ ^ 2 by
    simp [ite_pow, Finset.sum_ite_eq']] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

lemma opNorm_embL_le (r : ι ⊕ κ) : ‖embL (ι := ι) (κ := κ) (K := K) r‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by rw [norm_embL, one_mul]

lemma opNorm_rowL_le (r : ι ⊕ κ) : ‖rowL (ι := ι) (κ := κ) (K := K) r‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by rw [one_mul]; exact norm_rowL_le r z

/-! ### The observable `Σ_r w_r φ(z_r)` -/

variable (F : RowFn K) (w : ι ⊕ κ → ℝ)

noncomputable def rΦ (z : Sp) : ℝ := ∑ r, w r * F.φ (rowL r z)

noncomputable def rgΦ (z : Sp) : Sp := ∑ r, w r • embL r (F.gφ (rowL r z))

noncomputable def rHΦ (z : Sp) : Sp →L[ℝ] Sp :=
  ∑ r, w r • (embL r ∘L (fderiv ℝ F.gφ (rowL r z) ∘L rowL r))

lemma hasFDerivAt_rΦ (z : Sp) : HasFDerivAt (rΦ F w) (innerSL ℝ (rgΦ F w z)) z := by
  have h := HasFDerivAt.fun_sum (u := univ) fun r _ =>
    ((F.hφ (rowL r z)).comp z (rowL r).hasFDerivAt).const_mul (w r)
  refine (show HasFDerivAt (rΦ F w) _ z from h).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, rgΦ, sum_inner, inner_smul_left,
    inner_embL, smul_eq_mul, RCLike.conj_to_real]

lemma hasFDerivAt_rgΦ (z : Sp) : HasFDerivAt (rgΦ F w) (rHΦ F w z) z := by
  have h := HasFDerivAt.fun_sum (u := univ) fun r _ =>
    ((embL r).hasFDerivAt.comp z (((F.differentiable_gφ _).hasFDerivAt).comp z
      (rowL r).hasFDerivAt)).const_smul (w r)
  exact h

lemma norm_rgΦ_le (z : Sp) : ‖rgΦ F w z‖ ≤ (∑ r, |w r|) * (F.h₁ + F.h₂ * ‖z‖) := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun r _ => ?_
  rw [norm_smul, norm_embL, Real.norm_eq_abs]
  have h1 := F.norm_gφ_le (rowL r z)
  have h2 := norm_rowL_le r z
  have := F.h₂_nonneg
  have : F.h₁ + F.h₂ * ‖rowL r z‖ ≤ F.h₁ + F.h₂ * ‖z‖ := by nlinarith
  exact mul_le_mul_of_nonneg_left (h1.trans this) (abs_nonneg _)

lemma norm_rHΦ_le (z : Sp) : ‖rHΦ F w z‖ ≤ (∑ r, |w r|) * F.h₂ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun r _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ‖embL r ∘L (fderiv ℝ F.gφ (rowL r z) ∘L rowL r)‖ ≤
        ‖embL (ι := ι) (κ := κ) r‖ * (‖fderiv ℝ F.gφ (rowL r z)‖ * ‖rowL (ι := ι) (κ := κ) r‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (F.h₂ * 1) :=
        mul_le_mul (opNorm_embL_le r) (mul_le_mul (F.hb2 _) (opNorm_rowL_le r) (norm_nonneg _)
          F.h₂_nonneg) (by positivity) zero_le_one
    _ = F.h₂ := by ring

/-- The row-average observable `Σ_r w_r φ(z_r)`. -/
noncomputable def rowObs : Frozen.Obs Sp where
  Φ := rΦ F w
  gΦ := rgΦ F w
  hΦ := hasFDerivAt_rΦ F w
  hgΦ := ContDiff.sum fun r _ => ((embL r).contDiff.comp (F.hgφ.comp (rowL r).contDiff)).const_smul (w r)
  p0 := PolyGrowth.sum univ fun r => (F.pg_φ.comp (K := 1) fun z => by
      have := norm_rowL_le r z; linarith).const_mul (w r)
  p1 := polyGrowth_of_linear (K := (∑ r, |w r|) * (F.h₁ + F.h₂)) fun z => by
      rw [abs_norm]
      refine (norm_rgΦ_le F w z).trans ?_
      have := F.h₁_nonneg; have := F.h₂_nonneg; have := norm_nonneg z
      have hs : 0 ≤ ∑ r, |w r| := sum_nonneg fun r _ => abs_nonneg _
      have : F.h₁ + F.h₂ * ‖z‖ ≤ (F.h₁ + F.h₂) * (1 + ‖z‖) := by nlinarith
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hs
  p2 := (polyGrowth_const ((∑ r, |w r|) * F.h₂)).of_le fun z => by
      rw [abs_norm, (hasFDerivAt_rgΦ F w z).fderiv]; exact norm_rHΦ_le F w z

/-! ### The observable hypotheses -/

variable {F w}

/-- `‖∇Φ(z)‖ ≤ √2 (h₁ (Σ w²)^{1/2} + h₂ w_max ‖z‖)`. -/
lemma rowObs_hg (hw : ∀ r, 0 ≤ w r) {wm : ℝ} (hwm0 : 0 ≤ wm) (hwm : ∀ r, w r ≤ wm) (z : Sp) :
    ‖rgΦ F w z‖ ≤ Real.sqrt 2 * (F.h₁ * Real.sqrt (∑ r, w r ^ 2) + F.h₂ * wm * ‖z‖) := by
  have h1 := F.h₁_nonneg; have h2 := F.h₂_nonneg
  have hw2 : ∀ r, w r ^ 2 ≤ wm ^ 2 := fun r => pow_le_pow_left₀ (hw r) (hwm r) 2
  set S := ∑ r, w r ^ 2
  have hS : 0 ≤ S := sum_nonneg fun r _ => sq_nonneg _
  have e : rgΦ F w z = ∑ r, embL r (w r • F.gφ (rowL r z)) := by simp [rgΦ, map_smul]
  have hsq : ‖rgΦ F w z‖ ^ 2 = ∑ r, w r ^ 2 * ‖F.gφ (rowL r z)‖ ^ 2 := by
    rw [e, norm_sum_embL_sq]
    simp [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hb : ∑ r, w r ^ 2 * ‖F.gφ (rowL r z)‖ ^ 2 ≤
      2 * F.h₁ ^ 2 * S + 2 * F.h₂ ^ 2 * wm ^ 2 * ‖z‖ ^ 2 := by
    rw [← sum_norm_rowL_sq z, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    have hg := F.norm_gφ_le (rowL r z)
    have hl := norm_nonneg (rowL r z)
    have hgn := norm_nonneg (F.gφ (rowL r z))
    have q : ‖F.gφ (rowL r z)‖ ^ 2 ≤ 2 * F.h₁ ^ 2 + 2 * F.h₂ ^ 2 * ‖rowL r z‖ ^ 2 := by
      have : ‖F.gφ (rowL r z)‖ ^ 2 ≤ (F.h₁ + F.h₂ * ‖rowL r z‖) ^ 2 :=
        pow_le_pow_left₀ hgn hg 2
      nlinarith [sq_nonneg (F.h₁ - F.h₂ * ‖rowL r z‖)]
    have hwr := sq_nonneg (w r)
    have := mul_le_mul_of_nonneg_left q hwr
    have := mul_le_mul_of_nonneg_right (hw2 r) (mul_nonneg (sq_nonneg F.h₂) (sq_nonneg ‖rowL r z‖))
    nlinarith
  have hA : (F.h₁ * Real.sqrt S) ^ 2 = F.h₁ ^ 2 * S := by rw [mul_pow, Real.sq_sqrt hS]
  have hR : 0 ≤ Real.sqrt 2 * (F.h₁ * Real.sqrt S + F.h₂ * wm * ‖z‖) := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 ?_
  rw [hsq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hAB : 0 ≤ F.h₁ * Real.sqrt S * (F.h₂ * wm * ‖z‖) := by positivity
  nlinarith

/-- `‖∇²Φ‖ ≤ w_max h₂`. -/
lemma rowObs_hM (hw : ∀ r, 0 ≤ w r) {wm : ℝ} (hwm0 : 0 ≤ wm) (hwm : ∀ r, w r ≤ wm) (z : Sp) :
    ‖fderiv ℝ (rgΦ F w) z‖ ≤ wm * F.h₂ := by
  rw [(hasFDerivAt_rgΦ F w z).fderiv]
  have h2 := F.h₂_nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e : rHΦ F w z v = ∑ r, embL r (w r • fderiv ℝ F.gφ (rowL r z) (rowL r v)) := by
    simp [rHΦ, map_smul]
  have hsq : ‖rHΦ F w z v‖ ^ 2 ≤ (wm * F.h₂ * ‖v‖) ^ 2 := by
    rw [e, norm_sum_embL_sq, mul_pow, ← sum_norm_rowL_sq v, Finset.mul_sum]
    refine sum_le_sum fun r _ => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hA : ‖fderiv ℝ F.gφ (rowL r z) (rowL r v)‖ ≤ F.h₂ * ‖rowL r v‖ :=
      ((fderiv ℝ F.gφ (rowL r z)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (F.hb2 _) (norm_nonneg _))
    have hA2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
    have hw2 : w r ^ 2 ≤ wm ^ 2 := pow_le_pow_left₀ (hw r) (hwm r) 2
    calc w r ^ 2 * ‖fderiv ℝ F.gφ (rowL r z) (rowL r v)‖ ^ 2 ≤ wm ^ 2 * (F.h₂ * ‖rowL r v‖) ^ 2 :=
          mul_le_mul hw2 hA2 (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-! ### `n⁻¹Σ_i φ(ℓ_i)` and `p⁻¹Σ_j φ(ρ_j)` -/

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- Weights `1/n` on the `L`-rows. -/
noncomputable def wL : ι ⊕ κ → ℝ := Sum.elim (fun _ => nR⁻¹) (fun _ => 0)
/-- Weights `1/p` on the `R`-rows. -/
noncomputable def wR : ι ⊕ κ → ℝ := Sum.elim (fun _ => 0) (fun _ => pR⁻¹)

lemma rΦ_wL (F : RowFn K) (z : Sp) :
    rΦ F (wL (ι := ι) (κ := κ)) z = nR⁻¹ * ∑ i, F.φ (rowL (Sum.inl i) z) := by
  simp [rΦ, wL, Fintype.sum_sum_type, Finset.mul_sum]

lemma rΦ_wR (F : RowFn K) (z : Sp) :
    rΦ F (wR (ι := ι) (κ := κ)) z = pR⁻¹ * ∑ j, F.φ (rowL (Sum.inr j) z) := by
  simp [rΦ, wR, Fintype.sum_sum_type, Finset.mul_sum]

lemma sqrt_inv_eq {x : ℝ} (hx : 0 < x) : (Real.sqrt x)⁻¹ = Real.sqrt x / x := by
  have hs := Real.mul_self_sqrt hx.le
  have hp : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  rw [eq_div_iff hx.ne']
  field_simp
  nlinarith

/-- **`cor:rowlaw`, `L`-rows**: if `√2 h₁, √2 h₂ ≤ φ₁` and `h₂ ≤ φ₂`, then for every `t > 0`,
`P(|n⁻¹Σ_i φ(ℓ_i(x₁)) − E n⁻¹Σ_i φ(ℓ_i(x₀))| ≥ (K_O + t)/√n) ≤ K_Φ M₄/t²`. -/
theorem rowlaw_L [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) (h0 : βv C 0 = 0)
    (F : RowFn K) (hF1 : Real.sqrt 2 * F.h₁ ≤ Q.φ₁) (hF2 : Real.sqrt 2 * F.h₂ ≤ Q.φ₁)
    (hF3 : F.h₂ ≤ Q.φ₂) {t : ℝ} (ht : 0 < t) :
    γ {g | (KO C Q K c₀ + t) / Q.s ≤
        |nR⁻¹ * ∑ i, F.φ (rowL (Sum.inl i) (m.X (θs 1 g))) -
          ∫ g, nR⁻¹ * ∑ i, F.φ (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ|} ≤
      ENNReal.ofReal (KΦ C Q * M4c C c₀ / t ^ 2) := by
  have hn := nR_pos Q
  have hw : ∀ r, 0 ≤ wL (ι := ι) (κ := κ) r := fun r => by
    rcases r with i | j <;> simp [wL] <;> positivity
  have hwm : ∀ r, wL (ι := ι) (κ := κ) r ≤ nR⁻¹ := fun r => by
    rcases r with i | j <;> simp [wL] <;> positivity
  have hS : ∑ r, wL (ι := ι) (κ := κ) r ^ 2 = nR⁻¹ := by
    simp [wL, Fintype.sum_sum_type]; field_simp
  have h1 := F.h₁_nonneg; have h2 := F.h₂_nonneg
  have hg : ∀ z, vn (ofLp ((rowObs F (wL (ι := ι) (κ := κ))).gΦ z)) ≤ Q.φ₁ * (Real.sqrt nR + vn (ofLp z)) / nR := by
    intro z
    rw [vn_ofLp, vn_ofLp]
    refine (rowObs_hg hw (by positivity) hwm z).trans ?_
    rw [hS, Real.sqrt_inv, sqrt_inv_eq hn]
    have hz := norm_nonneg z
    have hsn := Real.sqrt_nonneg nR
    calc Real.sqrt 2 * (F.h₁ * (Real.sqrt nR / nR) + F.h₂ * nR⁻¹ * ‖z‖) =
          (Real.sqrt 2 * F.h₁ * Real.sqrt nR + Real.sqrt 2 * F.h₂ * ‖z‖) / nR := by
          field_simp
      _ ≤ (Q.φ₁ * Real.sqrt nR + Q.φ₁ * ‖z‖) / nR := by gcongr
      _ = _ := by ring
  have hM : ∀ z, OpLe (mat (fderiv ℝ (rowObs F (wL (ι := ι) (κ := κ))).gΦ z)) (Q.φ₂ / nR) := fun z =>
    opLe_mat ((rowObs_hM hw (by positivity) hwm z).trans (by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hF3 (by positivity)))
  have := obs_fluct H hc₀ hf0 h0 hg hM ht
  simpa only [rowObs, rΦ_wL] using this

/-- **`cor:rowlaw`, `L`-rows**: if `√2 h₁, √2 h₂ ≤ φ₁` and `h₂ ≤ φ₂`, then for every `t > 0`,
`P(|n⁻¹Σ_i φ(ℓ_i(x₁)) − E n⁻¹Σ_i φ(ℓ_i(x₀))| ≥ (K_O + t)/√n) ≤ K_Φ M₄/t²`. -/
theorem rowlaw_LE [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ} (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    (F : RowFn K) (hF1 : Real.sqrt 2 * F.h₁ ≤ Q.φ₁) (hF2 : Real.sqrt 2 * F.h₂ ≤ Q.φ₁)
    (hF3 : F.h₂ ≤ Q.φ₂) {t : ℝ} (ht : 0 < t) :
    γ {g | (KOE C Q K c₀ Eb + t) / Q.s ≤
        |nR⁻¹ * ∑ i, F.φ (rowL (Sum.inl i) (m.X (θs 1 g))) -
          ∫ g, nR⁻¹ * ∑ i, F.φ (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ|} ≤
      ENNReal.ofReal (KΦ C Q * M4c C c₀ / t ^ 2) := by
  have hn := nR_pos Q
  have hw : ∀ r, 0 ≤ wL (ι := ι) (κ := κ) r := fun r => by
    rcases r with i | j <;> simp [wL] <;> positivity
  have hwm : ∀ r, wL (ι := ι) (κ := κ) r ≤ nR⁻¹ := fun r => by
    rcases r with i | j <;> simp [wL] <;> positivity
  have hS : ∑ r, wL (ι := ι) (κ := κ) r ^ 2 = nR⁻¹ := by
    simp [wL, Fintype.sum_sum_type]; field_simp
  have h1 := F.h₁_nonneg; have h2 := F.h₂_nonneg
  have hg : ∀ z, vn (ofLp ((rowObs F (wL (ι := ι) (κ := κ))).gΦ z)) ≤ Q.φ₁ * (Real.sqrt nR + vn (ofLp z)) / nR := by
    intro z
    rw [vn_ofLp, vn_ofLp]
    refine (rowObs_hg hw (by positivity) hwm z).trans ?_
    rw [hS, Real.sqrt_inv, sqrt_inv_eq hn]
    have hz := norm_nonneg z
    have hsn := Real.sqrt_nonneg nR
    calc Real.sqrt 2 * (F.h₁ * (Real.sqrt nR / nR) + F.h₂ * nR⁻¹ * ‖z‖) =
          (Real.sqrt 2 * F.h₁ * Real.sqrt nR + Real.sqrt 2 * F.h₂ * ‖z‖) / nR := by
          field_simp
      _ ≤ (Q.φ₁ * Real.sqrt nR + Q.φ₁ * ‖z‖) / nR := by gcongr
      _ = _ := by ring
  have hM : ∀ z, OpLe (mat (fderiv ℝ (rowObs F (wL (ι := ι) (κ := κ))).gΦ z)) (Q.φ₂ / nR) := fun z =>
    opLe_mat ((rowObs_hM hw (by positivity) hwm z).trans (by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hF3 (by positivity)))
  have := obs_fluctE H hc₀ hf0 hB hg hM ht
  simpa only [rowObs, rΦ_wL] using this

/-- **`cor:rowlaw`, `R`-rows**: if `√(2α) h₁, √2 α h₂ ≤ φ₁` and `α h₂ ≤ φ₂`, then for every `t > 0`,
`P(|p⁻¹Σ_j φ(ρ_j(x₁)) − E p⁻¹Σ_j φ(ρ_j(x₀))| ≥ (K_O + t)/√n) ≤ K_Φ M₄/t²`. -/
theorem rowlaw_R [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) (h0 : βv C 0 = 0)
    (F : RowFn K) (hF1 : Real.sqrt 2 * Real.sqrt Q.α * F.h₁ ≤ Q.φ₁)
    (hF2 : Real.sqrt 2 * Q.α * F.h₂ ≤ Q.φ₁) (hF3 : Q.α * F.h₂ ≤ Q.φ₂) {t : ℝ} (ht : 0 < t) :
    γ {g | (KO C Q K c₀ + t) / Q.s ≤
        |pR⁻¹ * ∑ j, F.φ (rowL (Sum.inr j) (m.X (θs 1 g))) -
          ∫ g, pR⁻¹ * ∑ j, F.φ (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ|} ≤
      ENNReal.ofReal (KΦ C Q * M4c C c₀ / t ^ 2) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hw : ∀ r, 0 ≤ wR (ι := ι) (κ := κ) r := fun r => by
    rcases r with i | j <;> simp [wR] <;> positivity
  have hwm : ∀ r, wR (ι := ι) (κ := κ) r ≤ pR⁻¹ := fun r => by
    rcases r with i | j <;> simp [wR] <;> positivity
  have hS : ∑ r, wR (ι := ι) (κ := κ) r ^ 2 = pR⁻¹ := by
    simp [wR, Fintype.sum_sum_type]; field_simp
  have h1 := F.h₁_nonneg; have h2 := F.h₂_nonneg
  have hpi : pR⁻¹ = Q.α / nR := pinv_eq Q
  have hsp : Real.sqrt pR⁻¹ = Real.sqrt Q.α * Real.sqrt nR / nR := by
    rw [hpi, Real.sqrt_div hα.le, div_eq_mul_inv, ← Real.sqrt_inv, Real.sqrt_inv, sqrt_inv_eq hn]
    ring
  have hg : ∀ z, vn (ofLp ((rowObs F (wR (ι := ι) (κ := κ))).gΦ z)) ≤ Q.φ₁ * (Real.sqrt nR + vn (ofLp z)) / nR := by
    intro z
    rw [vn_ofLp, vn_ofLp]
    refine (rowObs_hg hw (by positivity) hwm z).trans ?_
    rw [hS, hsp, hpi]
    have hz := norm_nonneg z
    have hsn := Real.sqrt_nonneg nR
    calc Real.sqrt 2 * (F.h₁ * (Real.sqrt Q.α * Real.sqrt nR / nR) + F.h₂ * (Q.α / nR) * ‖z‖) =
          (Real.sqrt 2 * Real.sqrt Q.α * F.h₁ * Real.sqrt nR + Real.sqrt 2 * Q.α * F.h₂ * ‖z‖) / nR := by
          field_simp
      _ ≤ (Q.φ₁ * Real.sqrt nR + Q.φ₁ * ‖z‖) / nR := by gcongr
      _ = _ := by ring
  have hM : ∀ z, OpLe (mat (fderiv ℝ (rowObs F (wR (ι := ι) (κ := κ))).gΦ z)) (Q.φ₂ / nR) := fun z =>
    opLe_mat ((rowObs_hM hw (by positivity) hwm z).trans (by
      rw [hpi, div_mul_eq_mul_div, mul_comm]
      exact div_le_div_of_nonneg_right (by linarith) hn.le))
  have := obs_fluct H hc₀ hf0 h0 hg hM ht
  simpa only [rowObs, rΦ_wR] using this


/-- **`cor:rowlaw`, `R`-rows**: if `√(2α) h₁, √2 α h₂ ≤ φ₁` and `α h₂ ≤ φ₂`, then for every `t > 0`,
`P(|p⁻¹Σ_j φ(ρ_j(x₁)) − E p⁻¹Σ_j φ(ρ_j(x₀))| ≥ (K_O + t)/√n) ≤ K_Φ M₄/t²`. -/
theorem rowlaw_RE [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ} (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    (F : RowFn K) (hF1 : Real.sqrt 2 * Real.sqrt Q.α * F.h₁ ≤ Q.φ₁)
    (hF2 : Real.sqrt 2 * Q.α * F.h₂ ≤ Q.φ₁) (hF3 : Q.α * F.h₂ ≤ Q.φ₂) {t : ℝ} (ht : 0 < t) :
    γ {g | (KOE C Q K c₀ Eb + t) / Q.s ≤
        |pR⁻¹ * ∑ j, F.φ (rowL (Sum.inr j) (m.X (θs 1 g))) -
          ∫ g, pR⁻¹ * ∑ j, F.φ (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ|} ≤
      ENNReal.ofReal (KΦ C Q * M4c C c₀ / t ^ 2) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hw : ∀ r, 0 ≤ wR (ι := ι) (κ := κ) r := fun r => by
    rcases r with i | j <;> simp [wR] <;> positivity
  have hwm : ∀ r, wR (ι := ι) (κ := κ) r ≤ pR⁻¹ := fun r => by
    rcases r with i | j <;> simp [wR] <;> positivity
  have hS : ∑ r, wR (ι := ι) (κ := κ) r ^ 2 = pR⁻¹ := by
    simp [wR, Fintype.sum_sum_type]; field_simp
  have h1 := F.h₁_nonneg; have h2 := F.h₂_nonneg
  have hpi : pR⁻¹ = Q.α / nR := pinv_eq Q
  have hsp : Real.sqrt pR⁻¹ = Real.sqrt Q.α * Real.sqrt nR / nR := by
    rw [hpi, Real.sqrt_div hα.le, div_eq_mul_inv, ← Real.sqrt_inv, Real.sqrt_inv, sqrt_inv_eq hn]
    ring
  have hg : ∀ z, vn (ofLp ((rowObs F (wR (ι := ι) (κ := κ))).gΦ z)) ≤ Q.φ₁ * (Real.sqrt nR + vn (ofLp z)) / nR := by
    intro z
    rw [vn_ofLp, vn_ofLp]
    refine (rowObs_hg hw (by positivity) hwm z).trans ?_
    rw [hS, hsp, hpi]
    have hz := norm_nonneg z
    have hsn := Real.sqrt_nonneg nR
    calc Real.sqrt 2 * (F.h₁ * (Real.sqrt Q.α * Real.sqrt nR / nR) + F.h₂ * (Q.α / nR) * ‖z‖) =
          (Real.sqrt 2 * Real.sqrt Q.α * F.h₁ * Real.sqrt nR + Real.sqrt 2 * Q.α * F.h₂ * ‖z‖) / nR := by
          field_simp
      _ ≤ (Q.φ₁ * Real.sqrt nR + Q.φ₁ * ‖z‖) / nR := by gcongr
      _ = _ := by ring
  have hM : ∀ z, OpLe (mat (fderiv ℝ (rowObs F (wR (ι := ι) (κ := κ))).gΦ z)) (Q.φ₂ / nR) := fun z =>
    opLe_mat ((rowObs_hM hw (by positivity) hwm z).trans (by
      rw [hpi, div_mul_eq_mul_div, mul_comm]
      exact div_le_div_of_nonneg_right (by linarith) hn.le))
  have := obs_fluctE H hc₀ hf0 hB hg hM ht
  simpa only [rowObs, rΦ_wR] using this
end FrozenCGMT.Bridge
