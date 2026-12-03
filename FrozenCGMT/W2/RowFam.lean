/-
**Row observables with per-row functions and growing Hessians** (for `thm:obs-w2`(iii) with `ξ`-dependence and the
pseudo-Lipschitz case).

A `RowFn2` is a `C²` function `ψ : ℝ^k → ℝ` with `‖∇ψ(y)‖ ≤ g₁ + g₂‖y‖` and `‖∇²ψ(y)‖ ≤ k₁ + k₂‖y‖`. For a family
`F r` of them and weights `w_r ≥ 0`, `Φ(z) = Σ_r w_r F_r(z_r)` (`rowObsF`) has
* `‖∇Φ(z)‖ ≤ √2 ((Σ_r w_r² g₁,r²)^{1/2} + g_max ‖z‖)` (`rowObsF_hg`),
* `‖∇²Φ(z)‖ ≤ k₁,max + k₂,max ‖z‖` (`rowObsF_op`),
* `|tr(∇²Φ(z) A)| ≤ c k (Σ_r w_r k₁,r + (Σ_r w_r² k₂,r²)^{1/2} ‖z‖)` for `‖A‖ ≤ c` (`rowObsF_tr`).
The last bound is the row-block Hessian estimate of the proof of `thm:obs-w2`(iii): it does not see `max_r k₁,r`.
-/
import FrozenCGMT.W2.RatesLip

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (vn OpLe Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

/-- A `C²` row function with linearly growing gradient and Hessian. -/
structure RowFn2 (K : Type*) [Fintype K] where
  φ : EuclideanSpace ℝ K → ℝ
  gφ : EuclideanSpace ℝ K → EuclideanSpace ℝ K
  hφ : ∀ y, HasFDerivAt φ (innerSL ℝ (gφ y)) y
  hgφ : ContDiff ℝ 1 gφ
  (g₁ g₂ k₁ k₂ : ℝ)
  hg₂ : 0 ≤ g₂
  hk₂ : 0 ≤ k₂
  hg : ∀ y, ‖gφ y‖ ≤ g₁ + g₂ * ‖y‖
  hk : ∀ y, ‖fderiv ℝ gφ y‖ ≤ k₁ + k₂ * ‖y‖

namespace RowFn2

variable (F : RowFn2 K)

lemma g₁_nonneg : 0 ≤ F.g₁ := by have := F.hg 0; simp at this; exact (norm_nonneg _).trans this
lemma k₁_nonneg : 0 ≤ F.k₁ := by have := F.hk 0; simp at this; exact (norm_nonneg _).trans this

lemma pg_φ : PolyGrowth F.φ := by
  refine ⟨|F.φ 0| + F.g₁ + F.g₂, 2, fun y => ?_⟩
  have hd : ∀ z, fderiv ℝ F.φ z = innerSL ℝ (F.gφ z) := fun z => (F.hφ z).fderiv
  have h := (convex_closedBall (0 : EK) ‖y‖).norm_image_sub_le_of_norm_fderiv_le (f := F.φ)
    (x := 0) (y := y) (C := F.g₁ + F.g₂ * ‖y‖) (fun z _ => (F.hφ z).differentiableAt)
    (fun z hz => by
      rw [hd, innerSL_apply_norm]
      have : ‖z‖ ≤ ‖y‖ := by simpa using hz
      have := F.hg z
      nlinarith [F.hg₂])
    (Metric.mem_closedBall_self (norm_nonneg y)) (by simp)
  rw [sub_zero, Real.norm_eq_abs] at h
  have h1 := F.g₁_nonneg; have h2 := F.hg₂; have hy := norm_nonneg y
  have : |F.φ y| ≤ |F.φ 0| + (F.g₁ + F.g₂ * ‖y‖) * ‖y‖ := by
    have := abs_sub_abs_le_abs_sub (F.φ y) (F.φ 0); linarith
  refine this.trans ?_
  have ha := abs_nonneg (F.φ 0)
  nlinarith [mul_nonneg ha hy, mul_nonneg h1 hy, mul_nonneg h2 hy, mul_nonneg (mul_nonneg ha hy) hy,
    mul_nonneg (mul_nonneg h1 hy) hy, mul_nonneg (mul_nonneg h2 hy) hy]

lemma differentiable_gφ : Differentiable ℝ F.gφ := F.hgφ.differentiable (by norm_num)

/-- A `RowFn` is a `RowFn2` with `k₂ = 0`. -/
noncomputable def ofRowFn (F : RowFn K) : RowFn2 K where
  φ := F.φ
  gφ := F.gφ
  hφ := F.hφ
  hgφ := F.hgφ
  g₁ := F.h₁
  g₂ := F.h₂
  k₁ := F.h₂
  k₂ := 0
  hg₂ := F.h₂_nonneg
  hk₂ := le_rfl
  hg := F.norm_gφ_le
  hk y := by simpa using F.hb2 y

end RowFn2

/-! ### The family observable `Σ_r w_r F_r(z_r)` -/

variable (F : ι ⊕ κ → RowFn2 K) (w : ι ⊕ κ → ℝ)

noncomputable def fΦ (z : Sp) : ℝ := ∑ r, w r * (F r).φ (rowL r z)

noncomputable def fgΦ (z : Sp) : Sp := ∑ r, w r • embL r ((F r).gφ (rowL r z))

noncomputable def fHΦ (z : Sp) : Sp →L[ℝ] Sp :=
  ∑ r, w r • (embL r ∘L (fderiv ℝ (F r).gφ (rowL r z) ∘L rowL r))

lemma hasFDerivAt_fΦ (z : Sp) : HasFDerivAt (fΦ F w) (innerSL ℝ (fgΦ F w z)) z := by
  have h := HasFDerivAt.fun_sum (u := univ) fun r _ =>
    (((F r).hφ (rowL r z)).comp z (rowL r).hasFDerivAt).const_mul (w r)
  refine (show HasFDerivAt (fΦ F w) _ z from h).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, fgΦ, sum_inner, inner_smul_left,
    inner_embL, smul_eq_mul, RCLike.conj_to_real]

lemma hasFDerivAt_fgΦ (z : Sp) : HasFDerivAt (fgΦ F w) (fHΦ F w z) z := by
  have h := HasFDerivAt.fun_sum (u := univ) fun r _ =>
    ((embL r).hasFDerivAt.comp z ((((F r).differentiable_gφ _).hasFDerivAt).comp z
      (rowL r).hasFDerivAt)).const_smul (w r)
  exact h

/-- `‖∇²Φ(z) v‖ ≤ Σ_r |w_r| ‖∇²F_r(z_r)‖ ‖v_r‖`. -/
lemma norm_fHΦ_apply_le (z v : Sp) :
    ‖fHΦ F w z v‖ ≤ ∑ r, |w r| * ‖fderiv ℝ (F r).gφ (rowL r z)‖ * ‖rowL r v‖ := by
  simp only [fHΦ, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [norm_smul, norm_embL, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((fderiv ℝ (F r).gφ (rowL r z)).le_opNorm _) (abs_nonneg _)

lemma norm_fHΦ_le (z : Sp) :
    ‖fHΦ F w z‖ ≤ ∑ r, |w r| * ((F r).k₁ + (F r).k₂ * ‖z‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun v => ?_
  · exact sum_nonneg fun r _ => mul_nonneg (abs_nonneg _)
      (add_nonneg (F r).k₁_nonneg (mul_nonneg (F r).hk₂ (norm_nonneg _)))
  refine (norm_fHΦ_apply_le F w z v).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun r _ => ?_
  have h1 := (F r).hk (rowL r z)
  have h2 : ‖rowL r z‖ ≤ ‖z‖ := norm_rowL_le r z
  have h3 : ‖rowL r v‖ ≤ ‖v‖ := norm_rowL_le r v
  have := (F r).hk₂
  have h4 : ‖fderiv ℝ (F r).gφ (rowL r z)‖ ≤ (F r).k₁ + (F r).k₂ * ‖z‖ := by nlinarith
  have := abs_nonneg (w r)
  have h5 := mul_le_mul h4 h3 (norm_nonneg _) (by linarith [norm_nonneg (fderiv ℝ (F r).gφ (rowL r z))])
  calc |w r| * ‖fderiv ℝ (F r).gφ (rowL r z)‖ * ‖rowL r v‖ =
        |w r| * (‖fderiv ℝ (F r).gφ (rowL r z)‖ * ‖rowL r v‖) := by ring
    _ ≤ |w r| * (((F r).k₁ + (F r).k₂ * ‖z‖) * ‖v‖) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
    _ = _ := by ring

lemma norm_fgΦ_le (z : Sp) : ‖fgΦ F w z‖ ≤ ∑ r, |w r| * ((F r).g₁ + (F r).g₂ * ‖z‖) := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [norm_smul, norm_embL, Real.norm_eq_abs]
  have h1 := (F r).hg (rowL r z)
  have h2 := norm_rowL_le r z
  have := (F r).hg₂
  exact mul_le_mul_of_nonneg_left (h1.trans (by nlinarith)) (abs_nonneg _)

/-- The family observable `Σ_r w_r F_r(z_r)`. -/
noncomputable def rowObsF : Frozen.Obs Sp where
  Φ := fΦ F w
  gΦ := fgΦ F w
  hΦ := hasFDerivAt_fΦ F w
  hgΦ := ContDiff.sum fun r _ =>
    ((embL r).contDiff.comp ((F r).hgφ.comp (rowL r).contDiff)).const_smul (w r)
  p0 := PolyGrowth.sum univ fun r => (((F r).pg_φ.comp (K := 1) fun z => by
      have := norm_rowL_le r z; linarith).const_mul (w r))
  p1 := polyGrowth_of_linear (K := ∑ r, |w r| * ((F r).g₁ + (F r).g₂)) fun z => by
      rw [abs_norm]
      refine (norm_fgΦ_le F w z).trans ?_
      rw [Finset.sum_mul]
      refine sum_le_sum fun r _ => ?_
      have := (F r).g₁_nonneg; have := (F r).hg₂; have := norm_nonneg z
      have h : (F r).g₁ + (F r).g₂ * ‖z‖ ≤ ((F r).g₁ + (F r).g₂) * (1 + ‖z‖) := by nlinarith
      calc |w r| * ((F r).g₁ + (F r).g₂ * ‖z‖) ≤ |w r| * (((F r).g₁ + (F r).g₂) * (1 + ‖z‖)) :=
            mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ = _ := by ring
  p2 := polyGrowth_of_linear (K := ∑ r, |w r| * ((F r).k₁ + (F r).k₂)) fun z => by
      rw [abs_norm, (hasFDerivAt_fgΦ F w z).fderiv]
      refine (norm_fHΦ_le F w z).trans ?_
      rw [Finset.sum_mul]
      refine sum_le_sum fun r _ => ?_
      have := (F r).k₁_nonneg; have := (F r).hk₂; have := norm_nonneg z
      have h : (F r).k₁ + (F r).k₂ * ‖z‖ ≤ ((F r).k₁ + (F r).k₂) * (1 + ‖z‖) := by nlinarith
      calc |w r| * ((F r).k₁ + (F r).k₂ * ‖z‖) ≤ |w r| * (((F r).k₁ + (F r).k₂) * (1 + ‖z‖)) :=
            mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ = _ := by ring


/-! ### The three bounds -/

variable {F w}

/-- `‖∇Φ(z)‖ ≤ √2 ((Σ_r w_r² g₁,r²)^{1/2} + g_max ‖z‖)`. -/
lemma rowObsF_hg (hw : ∀ r, 0 ≤ w r) {gm : ℝ} (hgm0 : 0 ≤ gm) (hgm : ∀ r, w r * (F r).g₂ ≤ gm) (z : Sp) :
    ‖fgΦ F w z‖ ≤ Real.sqrt 2 * (Real.sqrt (∑ r, w r ^ 2 * (F r).g₁ ^ 2) + gm * ‖z‖) := by
  set S := ∑ r, w r ^ 2 * (F r).g₁ ^ 2
  have hS : 0 ≤ S := sum_nonneg fun r _ => by positivity
  have e : fgΦ F w z = ∑ r, embL r (w r • (F r).gφ (rowL r z)) := by simp [fgΦ, map_smul]
  have hsq : ‖fgΦ F w z‖ ^ 2 = ∑ r, w r ^ 2 * ‖(F r).gφ (rowL r z)‖ ^ 2 := by
    rw [e, norm_sum_embL_sq]
    simp [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hb : ∑ r, w r ^ 2 * ‖(F r).gφ (rowL r z)‖ ^ 2 ≤ 2 * S + 2 * gm ^ 2 * ‖z‖ ^ 2 := by
    rw [← sum_norm_rowL_sq z, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    have hg := (F r).hg (rowL r z)
    have hl := norm_nonneg (rowL r z)
    have hgn := norm_nonneg ((F r).gφ (rowL r z))
    have h1 := (F r).g₁_nonneg; have h2 := (F r).hg₂
    have hwg : 0 ≤ w r * (F r).g₂ := mul_nonneg (hw r) h2
    have hwg2 : (w r * (F r).g₂) ^ 2 ≤ gm ^ 2 := pow_le_pow_left₀ hwg (hgm r) 2
    have q : ‖(F r).gφ (rowL r z)‖ ^ 2 ≤ 2 * (F r).g₁ ^ 2 + 2 * (F r).g₂ ^ 2 * ‖rowL r z‖ ^ 2 := by
      have : ‖(F r).gφ (rowL r z)‖ ^ 2 ≤ ((F r).g₁ + (F r).g₂ * ‖rowL r z‖) ^ 2 :=
        pow_le_pow_left₀ hgn hg 2
      nlinarith [sq_nonneg ((F r).g₁ - (F r).g₂ * ‖rowL r z‖)]
    have := mul_le_mul_of_nonneg_left q (sq_nonneg (w r))
    have := mul_le_mul_of_nonneg_right hwg2 (sq_nonneg ‖rowL r z‖)
    nlinarith
  have hA : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS
  have hR : 0 ≤ Real.sqrt 2 * (Real.sqrt S + gm * ‖z‖) := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 ?_
  rw [hsq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hAB : 0 ≤ Real.sqrt S * (gm * ‖z‖) := by positivity
  nlinarith

/-- `‖∇²Φ(z)‖ ≤ k₁,max + k₂,max ‖z‖`. -/
lemma rowObsF_op (hw : ∀ r, 0 ≤ w r) {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (h₁ : ∀ r, w r * (F r).k₁ ≤ m₁) (h₂ : ∀ r, w r * (F r).k₂ ≤ m₂) (z : Sp) :
    ‖fderiv ℝ (fgΦ F w) z‖ ≤ m₁ + m₂ * ‖z‖ := by
  rw [(hasFDerivAt_fgΦ F w z).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e : fHΦ F w z v = ∑ r, embL r (w r • fderiv ℝ (F r).gφ (rowL r z) (rowL r v)) := by
    simp [fHΦ, map_smul]
  have hsq : ‖fHΦ F w z v‖ ^ 2 ≤ ((m₁ + m₂ * ‖z‖) * ‖v‖) ^ 2 := by
    rw [e, norm_sum_embL_sq, mul_pow, ← sum_norm_rowL_sq v, Finset.mul_sum]
    refine sum_le_sum fun r _ => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hH := (F r).hk (rowL r z)
    have hl := norm_rowL_le r z
    have hk2 := (F r).hk₂; have hk1 := (F r).k₁_nonneg
    have hA : ‖fderiv ℝ (F r).gφ (rowL r z) (rowL r v)‖ ≤
        ((F r).k₁ + (F r).k₂ * ‖z‖) * ‖rowL r v‖ :=
      ((fderiv ℝ (F r).gφ (rowL r z)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hH.trans (by nlinarith)) (norm_nonneg _))
    have hwk : w r * ((F r).k₁ + (F r).k₂ * ‖z‖) ≤ m₁ + m₂ * ‖z‖ := by
      have := h₁ r; have := h₂ r; have := norm_nonneg z
      nlinarith [mul_le_mul_of_nonneg_right (h₂ r) (norm_nonneg z)]
    have hwk0 : 0 ≤ w r * ((F r).k₁ + (F r).k₂ * ‖z‖) := mul_nonneg (hw r) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left hA (hw r)
    have h4 : w r * ‖fderiv ℝ (F r).gφ (rowL r z) (rowL r v)‖ ≤ (m₁ + m₂ * ‖z‖) * ‖rowL r v‖ := by
      refine h3.trans ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hwk (norm_nonneg _)
    have h5 := pow_le_pow_left₀ (mul_nonneg (hw r) (norm_nonneg _)) h4 2
    calc w r ^ 2 * ‖fderiv ℝ (F r).gφ (rowL r z) (rowL r v)‖ ^ 2 =
          (w r * ‖fderiv ℝ (F r).gφ (rowL r z) (rowL r v)‖) ^ 2 := by ring
      _ ≤ ((m₁ + m₂ * ‖z‖) * ‖rowL r v‖) ^ 2 := h5
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

lemma rowL_singleF (r r' : ι ⊕ κ) (a : K) :
    ‖rowL r (EuclideanSpace.single ((r', a) : Ix) (1:ℝ))‖ = if r' = r then 1 else 0 := by
  have e : rowL r (EuclideanSpace.single ((r', a) : Ix) (1:ℝ)) =
      if r' = r then EuclideanSpace.single a (1:ℝ) else 0 := by
    ext b
    rw [rowL_apply]
    by_cases h : r' = r
    · subst h; simp [PiLp.single_apply, Prod.ext_iff, eq_comm]
    · simp [PiLp.single_apply, Prod.ext_iff, h, Ne.symm h]
  rw [e]; split_ifs <;> simp

/-- `|tr(mat(B) A)| ≤ c Σ_m ‖B e_m‖` for `‖A‖ ≤ c`. -/
lemma trace_mat_le (B : Sp →L[ℝ] Sp) {A : Matrix Ix Ix ℝ} {c : ℝ} (hA : OpLe A c) :
    |trace (mat B * A)| ≤ c * ∑ m : Ix, ‖B (EuclideanSpace.single m (1:ℝ))‖ := by
  rw [Matrix.trace_mul_comm, Matrix.trace, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
  set u : Ix → ℝ := fun q => mat B q m
  have hu : vn u = ‖B (EuclideanSpace.single m (1:ℝ))‖ := by
    rw [vn_eq_norm]; congr 1
  have e : (A * mat B) m m = (A *ᵥ u) m := by simp [Matrix.mul_apply, mulVec, dotProduct, u]
  rw [Matrix.diag_apply, e, ← hu]
  exact (Est.abs_apply_le_vn _ m).trans (hA u)

/-- **Row-block trace bound**: `|tr(∇²Φ(z) A)| ≤ c k (Σ_r w_r k₁,r + (Σ_r w_r² k₂,r²)^{1/2} ‖z‖)`. -/
lemma rowObsF_tr (hw : ∀ r, 0 ≤ w r) (z : Sp) {A : Matrix Ix Ix ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : OpLe A c) :
    |trace (mat (fderiv ℝ (fgΦ F w) z) * A)| ≤
      c * Fintype.card K * (∑ r, w r * (F r).k₁ + Real.sqrt (∑ r, w r ^ 2 * (F r).k₂ ^ 2) * ‖z‖) := by
  rw [(hasFDerivAt_fgΦ F w z).fderiv]
  refine (trace_mat_le _ hA).trans ?_
  have h1 : ∑ m : Ix, ‖fHΦ F w z (EuclideanSpace.single m (1:ℝ))‖ ≤
      ∑ m : Ix, ∑ r, |w r| * ‖fderiv ℝ (F r).gφ (rowL r z)‖ * ‖rowL r (EuclideanSpace.single m (1:ℝ))‖ :=
    sum_le_sum fun m _ => norm_fHΦ_apply_le F w z _
  have h2 : ∑ m : Ix, ∑ r, |w r| * ‖fderiv ℝ (F r).gφ (rowL r z)‖ * ‖rowL r (EuclideanSpace.single m (1:ℝ))‖ =
      Fintype.card K * ∑ r, w r * ‖fderiv ℝ (F r).gφ (rowL r z)‖ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp only [rowL_singleF, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq', abs_of_nonneg (hw r)]; ring
  have h3 : ∑ r, w r * ‖fderiv ℝ (F r).gφ (rowL r z)‖ ≤
      ∑ r, w r * (F r).k₁ + Real.sqrt (∑ r, w r ^ 2 * (F r).k₂ ^ 2) * ‖z‖ := by
    have hb : ∀ r, w r * ‖fderiv ℝ (F r).gφ (rowL r z)‖ ≤ w r * (F r).k₁ + (w r * (F r).k₂) * ‖rowL r z‖ :=
      fun r => by
        have := mul_le_mul_of_nonneg_left ((F r).hk (rowL r z)) (hw r); linarith
    refine (sum_le_sum fun r _ => hb r).trans ?_
    rw [Finset.sum_add_distrib]
    have cs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun r => w r * (F r).k₂) (fun r => ‖rowL r z‖)
    have e1 : ∑ r, (w r * (F r).k₂) ^ 2 = ∑ r, w r ^ 2 * (F r).k₂ ^ 2 := by
      congr 1; ext r; ring
    have e2 : Real.sqrt (∑ r, ‖rowL r z‖ ^ 2) = ‖z‖ := by
      rw [sum_norm_rowL_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [e1, e2] at cs
    linarith
  have hk : (0:ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
  calc c * ∑ m : Ix, ‖fHΦ F w z (EuclideanSpace.single m (1:ℝ))‖ ≤
        c * (Fintype.card K * ∑ r, w r * ‖fderiv ℝ (F r).gφ (rowL r z)‖) :=
        mul_le_mul_of_nonneg_left (h1.trans (le_of_eq h2)) hc
    _ ≤ c * (Fintype.card K * (∑ r, w r * (F r).k₁ + Real.sqrt (∑ r, w r ^ 2 * (F r).k₂ ^ 2) * ‖z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hk) hc
    _ = _ := by ring

end FrozenCGMT.Bridge
