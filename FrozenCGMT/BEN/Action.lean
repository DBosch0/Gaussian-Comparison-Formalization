/-
**The coordinate row objectives are the row actions of the paper**, on `[0, T]`.

With `φ^T_l(t) = φ_l(t/T)/√T`, `V_ι(t) = Σ_l y_{ι l} φ^T_l(t)`, `a = ΓW`, `w' = Σ_l a_l φ^T_l`, `w = ∫₀ᵗ w'`:
* `fL_eq`: `f^L = ∫₀ᵀ [ψ*(v₂) − ψ*(v₁) − ξ(v₁ − v₂)] dt`;
* `W_eq`: the coordinates `W` are the Legendre coefficients of `w`;
* `fReg_eq`: `f^R = ∫₀ᵀ [r(w) − r(−ρ) + ρw'] dt + w(T)²/2`;
* `fR_eq`: `½⟪𝕄y, y⟫ = ∫₀ᵀ [λw²/2 − λρ²/2 + ρw'] dt + w(T)²/2`.
-/
import FrozenCGMT.BEN.Reg

open MeasureTheory intervalIntegral RealInnerProductSpace Polynomial Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.BENRow

open FrozenCGMT.Legendre

variable {Kg : ℕ}

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

/-- `φ^T_l(t) = φ_l(t/T)/√T`. -/
noncomputable def phiT (T : ℝ) (l : ℕ) (t : ℝ) : ℝ := (√T)⁻¹ * (phi l).eval (t / T)

/-- `Σ_l c_l φ^T_l(t)`. -/
noncomputable def ser (T : ℝ) (c : Fin Kg → ℝ) (t : ℝ) : ℝ := ∑ l : Fin Kg, c l * phiT T l t

/-- `w(t) = ∫₀ᵗ w'`, `w' = Σ_l a_l φ^T_l`. -/
noncomputable def wpath (T : ℝ) (a : Fin Kg → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, ser T a s

lemma continuous_phiT (T : ℝ) (l : ℕ) : Continuous (phiT T l) :=
  continuous_const.mul ((phi l).continuous.comp (continuous_id.div_const T))

lemma continuous_ser (T : ℝ) (c : Fin Kg → ℝ) : Continuous (ser T c) :=
  continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_phiT T l)

/-- Change of variables `t = Ts`. -/
lemma cv {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) : ∫ t in (0:ℝ)..T, f (t / T) = T * ∫ s in (0:ℝ)..1, f s := by
  rw [intervalIntegral.integral_comp_div (fun s => f s) hT.ne', zero_div, div_self hT.ne', smul_eq_mul]

lemma int_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (u v : ℝ) :
    ∫ t in u..v, (f t - g t) = (∫ t in u..v, f t) - ∫ t in u..v, g t :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

lemma int_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (u v : ℝ) :
    ∫ t in u..v, (f t + g t) = (∫ t in u..v, f t) + ∫ t in u..v, g t :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

lemma int_sub_add {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (u v : ℝ) :
    ∫ t in u..v, (f t - g t + h t) = (∫ t in u..v, f t) - (∫ t in u..v, g t) + ∫ t in u..v, h t := by
  rw [int_add (f := fun t => f t - g t) (hf.sub hg) hh, int_sub hf hg]

/-- The path coded by the coordinates `ι`. -/
lemma inner_Phi_ser (T : ℝ) (ι : Fin Kg → Ib) (y : EB) (t : ℝ) :
    ⟪Phi T ι (t / T), y⟫ = ser T (fun l => y (ι l)) t := by
  rw [inner_Phi, ser, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [phiT]; ring

/-- **The `L`-row action**: `f^L = ∫₀ᵀ [ψ*(v₂) − ψ*(v₁) − ξ(v₁ − v₂)] dt`. -/
theorem fL_eq {ψ : ℝ → ℝ} (hψ : Continuous ψ) {T : ℝ} (hT : 0 < T) (ξ : ℝ) (y : EB) :
    fL ψ T ξ y = ∫ t in (0:ℝ)..T, (ψ (ser T (fun l => y (Sum.inr l)) t) - ψ (ser T (fun l => y (Sum.inl l)) t)
      - ξ * (ser T (fun l => y (Sum.inl l)) t - ser T (fun l => y (Sum.inr l)) t)) := by
  have hr := continuous_Phi T (Sum.inr : Fin Kg → Ib)
  have hl := continuous_Phi T (Sum.inl : Fin Kg → Ib)
  have cr : Continuous fun s => ⟪Phi T (Sum.inr : Fin Kg → Ib) s, y⟫ := hr.inner continuous_const
  have cl : Continuous fun s => ⟪Phi T (Sum.inl : Fin Kg → Ib) s, y⟫ := hl.inner continuous_const
  simp_rw [← inner_Phi_ser]
  rw [cv hT (fun s => ψ ⟪Phi T (Sum.inr : Fin Kg → Ib) s, y⟫ - ψ ⟪Phi T (Sum.inl : Fin Kg → Ib) s, y⟫
      - ξ * (⟪Phi T (Sum.inl : Fin Kg → Ib) s, y⟫ - ⟪Phi T (Sum.inr : Fin Kg → Ib) s, y⟫))]
  have hc : ⟪(cL T : EB), y⟫ = T * ∫ s in (0:ℝ)..1,
      (⟪Phi T (Sum.inr : Fin Kg → Ib) s, y⟫ - ⟪Phi T (Sum.inl : Fin Kg → Ib) s, y⟫) := by
    rw [cL, real_inner_smul_left, real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ),
      ← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ y)
        (f := fun s => Phi T (Sum.inr : Fin Kg → Ib) s - Phi T Sum.inl s) ((hr.sub hl).intervalIntegrable _ _)]
    congr 1
    refine integral_congr fun s _ => ?_
    simp only [innerSL_apply_apply, inner_sub_right]
    rw [real_inner_comm y, real_inner_comm y]
  rw [fL, hc, G, G]
  simp only [smul_eq_mul, mul_one]
  have k1 : Continuous fun s => ψ ⟪Phi T (Sum.inr : Fin Kg → Ib) s, y⟫ := hψ.comp cr
  have k2 : Continuous fun s => ψ ⟪Phi T (Sum.inl : Fin Kg → Ib) s, y⟫ := hψ.comp cl
  have k3 : Continuous fun s => ξ * (⟪Phi T (Sum.inl : Fin Kg → Ib) s, y⟫ -
      ⟪Phi T (Sum.inr : Fin Kg → Ib) s, y⟫) := continuous_const.mul (cl.sub cr)
  rw [int_sub (f := fun s => ψ ⟪Phi T (Sum.inr : Fin Kg → Ib) s, y⟫ -
      ψ ⟪Phi T (Sum.inl : Fin Kg → Ib) s, y⟫) (k1.sub k2) k3, int_sub k1 k2,
    intervalIntegral.integral_const_mul, int_sub cl cr, int_sub cr cl]
  ring

/-! ### The `R`-rows -/

lemma derivative_what (a : Fin Kg → ℝ) : derivative (what a) = ∑ l : Fin Kg, C (a l) * phi l := by
  simp [what, derivative_sum, Pm, derivative_pint]

/-- `w(t) = √T ŵ_a(t/T)`. -/
lemma wpath_eq {T : ℝ} (hT : 0 < T) (a : Fin Kg → ℝ) (t : ℝ) : wpath T a t = √T * (what a).eval (t / T) := by
  have hd : ∀ s, HasDerivAt (fun s => √T * (what a).eval (s / T)) (ser T a s) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => s / T) (1 / T) s := (hasDerivAt_id' s).div_const T
    have h2 := (((what a).hasDerivAt (s / T)).comp s h1).const_mul (√T)
    refine h2.congr_deriv ?_
    have hs : √T * (1 / T) = (√T)⁻¹ := by
      have := Real.sqrt_pos.2 hT
      rw [eq_comm, inv_eq_iff_eq_inv, mul_one_div, inv_div, eq_div_iff this.ne']
      exact Real.mul_self_sqrt hT.le
    rw [derivative_what, ser, mul_comm (eval _ _), ← mul_assoc, hs]
    simp only [eval_finsetSum, eval_mul, eval_C, Finset.mul_sum, phiT]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h0 : (what a).eval 0 = 0 := by simp [eval_what, Pm, eval_zero_pint]
  rw [wpath, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((continuous_ser T a).intervalIntegrable _ _)]
  simp [h0]

/-- `⟪Ψ(t/T), y⟫ = w(t)`. -/
lemma inner_Psi_w {T : ℝ} (hT : 0 < T) (y : EB) (t : ℝ) :
    ⟪Psi T (t / T), y⟫ = wpath T (Gam T *ᵥ Wc y) t := by rw [inner_Psi, wpath_eq hT]

/-- **The coordinates `W` are the Legendre coefficients of `w`.** -/
theorem W_eq {T : ℝ} (hT : 0 < T) (W : Fin Kg → ℝ) (l : Fin Kg) :
    W l = ∫ t in (0:ℝ)..T, wpath T (Gam T *ᵥ W) t * phiT T l t := by
  have hs := (Real.sqrt_pos.2 hT).ne'
  have e : ∀ t, wpath T (Gam T *ᵥ W) t * phiT T l t =
      (fun s => (what (Gam T *ᵥ W)).eval s * (phi l).eval s) (t / T) := fun t => by
    rw [wpath_eq hT, phiT]; field_simp
  simp_rw [e]
  rw [cv hT (fun s => (what (Gam T *ᵥ W)).eval s * (phi l).eval s), ← G0_mulVec, G0_Gam]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]

/-- Parseval on `[0, T]`. -/
lemma int_ser_mul {T : ℝ} (hT : 0 < T) (c d : Fin Kg → ℝ) :
    ∫ t in (0:ℝ)..T, ser T c t * ser T d t = c ⬝ᵥ d := by
  have ho : ∀ l m : Fin Kg, ∫ t in (0:ℝ)..T, phiT T l t * phiT T m t = if l = m then 1 else 0 := fun l m => by
    have e : ∀ t, phiT T l t * phiT T m t =
        (fun s => T⁻¹ * ((phi l).eval s * (phi m).eval s)) (t / T) := fun t => by
      have : (√T)⁻¹ * (√T)⁻¹ = T⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hT.le]
      simp only [phiT]; rw [← this]; ring
    simp_rw [e]
    rw [cv hT (fun s => T⁻¹ * ((phi l).eval s * (phi m).eval s)), intervalIntegral.integral_const_mul,
      orthonormal, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
    simp [Fin.ext_iff]
  have e : ∀ t, ser T c t * ser T d t =
      ∑ l : Fin Kg, ∑ m : Fin Kg, (c l * d m) * (phiT T l t * phiT T m t) := fun t => by
    rw [ser, ser, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  have hc : ∀ l m : Fin Kg, Continuous fun t => (c l * d m) * (phiT T l t * phiT T m t) := fun l m =>
    continuous_const.mul ((continuous_phiT T l).mul (continuous_phiT T m))
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum
    (f := fun (l : Fin Kg) t => ∑ m : Fin Kg, (c l * d m) * (phiT T l t * phiT T m t))
    fun l _ => (continuous_finsetSum _ fun m _ => hc l m).intervalIntegrable _ _]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_finsetSum
    (f := fun (m : Fin Kg) t => (c l * d m) * (phiT T l t * phiT T m t))
    fun m _ => (hc l m).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul, ho]
  simp

/-- The quadratic form of `𝕄`. -/
lemma inner_Mbig (lam T : ℝ) (y : EB) :
    ⟪Mop (Mbig lam T) y, y⟫ = (Gam T *ᵥ Wc y) ⬝ᵥ (Hq lam T *ᵥ (Gam T *ᵥ Wc y)) +
      2 * ((fun l => y (Sum.inr l)) ⬝ᵥ (Gam T *ᵥ Wc y)) -
      lam * ((fun l => y (Sum.inr l)) ⬝ᵥ fun l => y (Sum.inr l)) := by
  set W : Fin Kg → ℝ := Wc y
  set ρ : Fin Kg → ℝ := fun l => y (Sum.inr l)
  have hv : (fun i => y i) = Sum.elim W ρ := by funext i; rcases i with i | i <;> rfl
  have hM : (fun i => Mop (Mbig lam T) y i) = Mbig lam T *ᵥ Sum.elim W ρ := by rw [← hv]; rfl
  rw [inner_dot, hM, hv, Mbig, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, elim_dot]
  have t1 : (((Gam T)ᵀ * Hq lam T * Gam T) *ᵥ W) ⬝ᵥ W = (Gam T *ᵥ W) ⬝ᵥ (Hq lam T *ᵥ (Gam T *ᵥ W)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
  have t2 : ((Gam T)ᵀ *ᵥ ρ) ⬝ᵥ W = ρ ⬝ᵥ (Gam T *ᵥ W) := by rw [mulVec_transpose, ← dotProduct_mulVec]
  have t4 : ((-lam • (1 : Matrix (Fin Kg) (Fin Kg) ℝ)) *ᵥ ρ) = -lam • ρ := by rw [smul_mulVec, one_mulVec]
  rw [add_dotProduct, add_dotProduct, t1, t2, t4, smul_dotProduct, smul_eq_mul, dotProduct_comm (Gam T *ᵥ W) ρ]
  ring

lemma wT_sq {T : ℝ} (hT : 0 < T) (a : Fin Kg → ℝ) : wpath T a T ^ 2 = T * (what a).eval 1 ^ 2 := by
  rw [wpath_eq hT, div_self hT.ne', mul_pow, Real.sq_sqrt hT.le]

lemma continuous_wpath {T : ℝ} (hT : 0 < T) (a : Fin Kg → ℝ) : Continuous (wpath T a) := by
  rw [show wpath T a = fun t => √T * (what a).eval (t / T) from funext (wpath_eq hT a)]
  exact continuous_const.mul ((what a).continuous.comp (continuous_id.div_const T))

/-- **The regularised `R`-row action**: `f^R = ∫₀ᵀ [r(w) − r(−ρ) + ρw'] dt + w(T)²/2`. -/
theorem fReg_eq {r : ℝ → ℝ} (hr : Continuous r) {T : ℝ} (hT : 0 < T) (y : EB) :
    fReg r T y = (∫ t in (0:ℝ)..T, (r (wpath T (Gam T *ᵥ Wc y) t) - r (-ser T (fun l => y (Sum.inr l)) t)
      + ser T (fun l => y (Sum.inr l)) t * ser T (Gam T *ᵥ Wc y) t)) +
      wpath T (Gam T *ᵥ Wc y) T ^ 2 / 2 := by
  set a := Gam T *ᵥ Wc y
  set ρ : Fin Kg → ℝ := fun l => y (Sum.inr l)
  have c1 : Continuous fun t => r (wpath T a t) := hr.comp (continuous_wpath hT a)
  have c2 : Continuous fun t => r (-ser T ρ t) := hr.comp (continuous_ser T ρ).neg
  have c3 : Continuous fun t => ser T ρ t * ser T a t := (continuous_ser T ρ).mul (continuous_ser T a)
  have e1 : T * G r (Psi T) (fun _ => (1:ℝ)) y = ∫ t in (0:ℝ)..T, r (wpath T a t) := by
    simp_rw [a, ← inner_Psi_w hT]
    rw [cv hT (fun s => r ⟪Psi T s, y⟫), G]; simp
  have e2 : T * G r (Phin T) (fun _ => (1:ℝ)) y = ∫ t in (0:ℝ)..T, r (-ser T ρ t) := by
    simp_rw [ρ, ← inner_Phi_ser T Sum.inr y]
    rw [cv hT (fun s => r (-⟪Phi T (Sum.inr : Fin Kg → Ib) s, y⟫)), G]; simp [Phin, inner_neg_left]
  rw [int_sub_add c1 c2 c3,
    ← e1, ← e2, int_ser_mul hT, wT_sq hT, fReg, f2, inner_Mbig, quad]
  ring

/-- **The quadratic `R`-row action**: `½⟪𝕄y, y⟫ = ∫₀ᵀ [λw²/2 − λρ²/2 + ρw'] dt + w(T)²/2`. -/
theorem fR_eq (lam : ℝ) {T : ℝ} (hT : 0 < T) (y : EB) :
    1 / 2 * ⟪Mop (Mbig lam T) y, y⟫ =
      (∫ t in (0:ℝ)..T, (lam / 2 * (wpath T (Gam T *ᵥ Wc y) t * wpath T (Gam T *ᵥ Wc y) t)
        - lam / 2 * (ser T (fun l => y (Sum.inr l)) t * ser T (fun l => y (Sum.inr l)) t)
        + ser T (fun l => y (Sum.inr l)) t * ser T (Gam T *ᵥ Wc y) t)) +
      wpath T (Gam T *ᵥ Wc y) T ^ 2 / 2 := by
  set a := Gam T *ᵥ Wc y
  set ρ : Fin Kg → ℝ := fun l => y (Sum.inr l)
  have cw := continuous_wpath hT a
  have cρ := continuous_ser T ρ
  have c1 : Continuous fun t => lam / 2 * (wpath T a t * wpath T a t) := continuous_const.mul (cw.mul cw)
  have c2 : Continuous fun t => lam / 2 * (ser T ρ t * ser T ρ t) := continuous_const.mul (cρ.mul cρ)
  have c3 : Continuous fun t => ser T ρ t * ser T a t := cρ.mul (continuous_ser T a)
  have ew : ∫ t in (0:ℝ)..T, wpath T a t * wpath T a t =
      T ^ 2 * ∫ s in (0:ℝ)..1, (what a).eval s * (what a).eval s := by
    have e : ∀ t, wpath T a t * wpath T a t =
        (fun s => T * ((what a).eval s * (what a).eval s)) (t / T) := fun t => by
      have := Real.mul_self_sqrt hT.le
      simp only [wpath_eq hT]
      calc _ = (√T * √T) * ((what a).eval (t / T) * (what a).eval (t / T)) := by ring
        _ = _ := by rw [this]
    simp_rw [e]
    rw [cv hT (fun s => T * ((what a).eval s * (what a).eval s)), intervalIntegral.integral_const_mul]
    ring
  rw [int_sub_add c1 c2 c3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ew,
    int_ser_mul hT, int_ser_mul hT, wT_sq hT, inner_Mbig, quad]
  ring

end FrozenCGMT.BENRow
