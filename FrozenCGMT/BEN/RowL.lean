/-
**The `L`-rows of the Galerkin BEN action** (`prop:ben-bd`, `thm:ben-K`).

Row variable `y = (v₁, v₂) ∈ ℝ^{K} ⊕ ℝ^{K}` (`Sum.inl` = `v₁`, max; `Sum.inr` = `v₂`, min), row input the label `ξ`.
In the rescaled time `s = t/T ∈ [0,1]` and the orthonormal basis `φ_l^T(t) = φ_l(t/T)/√T` of `P_{K−1} ⊂ L²(0,T)`,
`V_b(t) = ⟪Φ_b(t/T), y⟫` with `Φ_b(s) = T^{-1/2} Σ_l φ_l(s) e_{b,l}`, and the row objective
`∫₀ᵀ [ψ*(V₂) − ψ*(V₁) − ξ(V₁ − V₂)] dt` is `fL ψ T ξ y`. Its gradient `gL` is a parametric integral; we compute its
first three derivatives, bound the second and third (`c₃`, `c₄` depend on `K` through `∫‖Φ‖⁴`), and prove the
block-definiteness `⟪J_L Dg w, w⟫ ≥ ‖w‖²/A` from `psi_block`.
-/
import FrozenCGMT.BEN.Integral
import FrozenCGMT.Legendre.BENBlocks
import FrozenCGMT.Frozen.Construct

open MeasureTheory intervalIntegral RealInnerProductSpace Polynomial

set_option linter.unusedSimpArgs false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

open FrozenCGMT.Legendre

variable {Kg : ℕ}

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

/-! ### The conjugate loss -/

/-- `ψ*` with `ψ* ∈ C⁴`, `1/A ≤ ψ*'' ≤ κ`, `|ψ*'''| ≤ B₃`, `|ψ*''''| ≤ B₄` (`ass:ben`). -/
structure PsiHyp (ψ : ℝ → ℝ) (A κ B₃ B₄ : ℝ) : Prop where
  hc : ContDiff ℝ 4 ψ
  hA : 0 < A
  lo : ∀ u, 1 / A ≤ iteratedDeriv 2 ψ u
  hi : ∀ u, iteratedDeriv 2 ψ u ≤ κ
  b3 : ∀ u, |iteratedDeriv 3 ψ u| ≤ B₃
  b4 : ∀ u, |iteratedDeriv 4 ψ u| ≤ B₄

namespace PsiHyp

variable {ψ : ℝ → ℝ} {A κ B₃ B₄ : ℝ} (H : PsiHyp ψ A κ B₃ B₄)
include H

lemma hd (k : ℕ) (hk : k < 4) (u : ℝ) : HasDerivAt (iteratedDeriv k ψ) (iteratedDeriv (k + 1) ψ u) u := by
  rw [iteratedDeriv_succ]
  exact ((H.hc.differentiable_iteratedDeriv k (by exact_mod_cast hk)) u).hasDerivAt

lemma hd0 (u : ℝ) : HasDerivAt ψ (iteratedDeriv 1 ψ u) u := by
  simpa [iteratedDeriv_zero] using H.hd 0 (by norm_num) u

lemma cont (k : ℕ) (hk : k ≤ 4) : Continuous (iteratedDeriv k ψ) :=
  H.hc.continuous_iteratedDeriv k (by exact_mod_cast hk)

lemma b2 (u : ℝ) : |iteratedDeriv 2 ψ u| ≤ κ := by
  have : 0 < 1 / A := one_div_pos.2 H.hA
  rw [abs_of_pos (this.trans_le (H.lo u))]; exact H.hi u

lemma κ_pos : 0 < κ := (one_div_pos.2 H.hA).trans_le ((H.lo 0).trans (H.hi 0))

lemma cd1 : ContDiff ℝ 3 (iteratedDeriv 1 ψ) := by
  rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv' 3 1 H.hc

/-- Quadratic growth: `|ψ u| ≤ |ψ 0| + |ψ'(0)||u| + κu²`. -/
lemma growth (u : ℝ) : |ψ u| ≤ |ψ 0| + |iteratedDeriv 1 ψ 0| * |u| + κ * u ^ 2 := by
  have hlip : ∀ v, |iteratedDeriv 1 ψ v - iteratedDeriv 1 ψ 0| ≤ κ * |v| := fun v => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := iteratedDeriv 1 ψ) (C := κ) (s := Set.univ)
      (fun x _ => (H.hd 1 (by norm_num) x).differentiableAt)
      (fun x _ => by rw [(H.hd 1 (by norm_num) x).deriv]; exact H.b2 x) convex_univ trivial trivial (x := 0) (y := v)
    simpa [Real.norm_eq_abs] using this
  set φ : ℝ → ℝ := fun v => ψ v - iteratedDeriv 1 ψ 0 * v
  have hφ : ∀ v, HasDerivAt φ (iteratedDeriv 1 ψ v - iteratedDeriv 1 ψ 0) v := fun v =>
    ((H.hd0 v).sub ((hasDerivAt_id' v).const_mul (iteratedDeriv 1 ψ 0))).congr_deriv (by ring)
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (C := κ * |u|) (s := Set.Icc (-|u|) |u|)
    (fun x _ => (hφ x).differentiableAt)
    (fun x hx => by
      rw [(hφ x).deriv, Real.norm_eq_abs]
      exact (hlip x).trans (mul_le_mul_of_nonneg_left (abs_le.2 hx) H.κ_pos.le)) (convex_Icc _ _)
    (x := 0) ⟨by simp, abs_nonneg _⟩ (y := u) ⟨neg_abs_le u, le_abs_self u⟩
  simp only [φ, Real.norm_eq_abs, sub_zero, mul_zero] at hm
  have e : ψ u = ψ 0 + iteratedDeriv 1 ψ 0 * u + ((ψ u - iteratedDeriv 1 ψ 0 * u) - ψ 0) := by ring
  rw [e]
  calc |ψ 0 + iteratedDeriv 1 ψ 0 * u + ((ψ u - iteratedDeriv 1 ψ 0 * u) - ψ 0)|
      ≤ |ψ 0| + |iteratedDeriv 1 ψ 0 * u| + |(ψ u - iteratedDeriv 1 ψ 0 * u) - ψ 0| := abs_add_three _ _ _
    _ ≤ |ψ 0| + |iteratedDeriv 1 ψ 0| * |u| + κ * |u| * |u| := by rw [abs_mul]; linarith
    _ = _ := by rw [mul_assoc, ← sq, sq_abs]

end PsiHyp

/-! ### The basis vectors -/

/-- `Φ_ι(s) = T^{-1/2} Σ_l φ_l(s) e_{ι l}`. -/
noncomputable def Phi (T : ℝ) (ι : Fin Kg → Ib) (s : ℝ) : EB :=
  (√T)⁻¹ • ∑ l : Fin Kg, (phi (l : ℕ)).eval s • EuclideanSpace.single (ι l) (1:ℝ)

lemma cd_eval (p : ℝ[X]) {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : ℝ => p.eval x) := by
  have := p.contDiff_aeval (𝕜 := ℝ) n
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this

lemma contDiff_Phi (T : ℝ) (ι : Fin Kg → Ib) {n : WithTop ℕ∞} : ContDiff ℝ n (Phi T ι) := by
  unfold Phi
  refine (ContDiff.sum fun (l : Fin Kg) _ => ?_).const_smul _
  exact (cd_eval (phi (l : ℕ))).smul contDiff_const

lemma continuous_Phi (T : ℝ) (ι : Fin Kg → Ib) : Continuous (Phi T ι) := (contDiff_Phi T ι (n := 0)).continuous

lemma inner_Phi (T : ℝ) (ι : Fin Kg → Ib) (s : ℝ) (y : EB) :
    ⟪Phi T ι s, y⟫ = (√T)⁻¹ * ∑ l : Fin Kg, (phi (l : ℕ)).eval s * y (ι l) := by
  simp [Phi, inner_smul_left, sum_inner, EuclideanSpace.inner_single_left]

/-! ### The sign operator `J_L = diag(−1, +1)` -/

/-- The diagonal sign operator. -/
noncomputable def Jd (σ : Ib → ℝ) : EB →L[ℝ] EB :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (fun i => σ i * y i)
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp; ring }

@[simp] lemma Jd_apply (σ : Ib → ℝ) (y : EB) (i : Ib) : Jd σ y i = σ i * y i := rfl

/-- `σ_L = (−1 on v₁, +1 on v₂)`. -/
def sL : Ib → ℝ := Sum.elim (fun _ => -1) (fun _ => 1)

lemma sL_sq (i : Ib) : sL i * sL i = 1 := by rcases i with i | i <;> simp [sL]

lemma inner_Jd (σ : Ib → ℝ) (v w : EB) : ⟪Jd σ v, w⟫ = ⟪v, Jd σ w⟫ := by
  simp only [PiLp.inner_apply, Jd_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma norm_Jd {σ : Ib → ℝ} (hσ : ∀ i, σ i * σ i = 1) (v : EB) : ‖Jd σ v‖ = ‖v‖ := by
  have : ‖Jd σ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Jd_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    nlinarith [hσ i]
  rw [← Real.sqrt_sq (norm_nonneg (Jd σ v)), this, Real.sqrt_sq (norm_nonneg _)]

lemma Jd_Jd {σ : Ib → ℝ} (hσ : ∀ i, σ i * σ i = 1) (v : EB) : Jd σ (Jd σ v) = v := by
  ext i; simp only [Jd_apply, ← mul_assoc, hσ, one_mul]

lemma inner_Phi_Jd (T : ℝ) (σ : Ib → ℝ) (ι : Fin Kg → Ib) (c : ℝ) (hc : ∀ l, σ (ι l) = c) (s : ℝ) (w : EB) :
    ⟪Phi T ι s, Jd σ w⟫ = c * ⟪Phi T ι s, w⟫ := by
  rw [inner_Phi, inner_Phi, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Jd_apply, hc]; ring

/-! ### The row objective, gradient and its derivatives -/

variable (ψ : ℝ → ℝ) (T : ℝ)

local notation "Φr" => Phi T (Sum.inr : Fin Kg → Ib)
local notation "Φl" => Phi T (Sum.inl : Fin Kg → Ib)

/-- The label direction `c_L = T ∫₀¹ (Φ₂ − Φ₁)`. -/
noncomputable def cL : EB := T • ∫ s in (0:ℝ)..1, (Φr s - Φl s)

/-- The row objective `f^L(y; ξ)`. -/
noncomputable def fL (ξ : ℝ) (y : EB) : ℝ :=
  T * (G ψ Φr (fun _ => (1:ℝ)) y - G ψ Φl (fun _ => (1:ℝ)) y) + ξ * ⟪cL T, y⟫

/-- `D^k g` without the label term: `T (G(ψ^{(k+1)}, Φ₂, A_k) − G(ψ^{(k+1)}, Φ₁, A_k))`. -/
noncomputable def Dk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (k : ℕ)
    (Ar Al : ℝ → F) (y : EB) : F :=
  T • (G (iteratedDeriv (k + 1) ψ) Φr Ar y - G (iteratedDeriv (k + 1) ψ) Φl Al y)

/-- The row gradient `g^L(y; ξ)`. -/
noncomputable def gL (ξ : ℝ) (y : EB) : EB := Dk ψ T 0 Φr Φl y + ξ • cL T

/-- The third-derivative constant of the `L`-rows. -/
noncomputable def c3L (B₃ : ℝ) : ℝ :=
  T * (B₃ * (∫ t in (0:ℝ)..1, ‖up Φr (up Φr Φr) t‖) + B₃ * ∫ t in (0:ℝ)..1, ‖up Φl (up Φl Φl) t‖)

/-- The fourth-derivative constant of the `L`-rows. -/
noncomputable def c4L (B₄ : ℝ) : ℝ :=
  T * (B₄ * (∫ t in (0:ℝ)..1, ‖up Φr (up Φr (up Φr Φr)) t‖) +
    B₄ * ∫ t in (0:ℝ)..1, ‖up Φl (up Φl (up Φl Φl)) t‖)

variable {ψ} {A κ B₃ B₄ : ℝ} (H : PsiHyp ψ A κ B₃ B₄)
include H

namespace PsiHyp

lemma hasFDerivAt_Dk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (k : ℕ)
    (hk : k + 1 < 4) {B : ℝ} (hB : ∀ u, |iteratedDeriv (k + 2) ψ u| ≤ B) {Ar Al : ℝ → F}
    (hAr : Continuous Ar) (hAl : Continuous Al) (y : EB) :
    HasFDerivAt (Dk ψ T k Ar Al) (Dk ψ T (k + 1) (up Φr Ar) (up Φl Al) y) y := by
  have h1 := hasFDerivAt_G (H.hd (k + 1) hk) (H.cont (k + 2) (by omega)) hB (continuous_Phi T Sum.inr) hAr y
  have h2 := hasFDerivAt_G (H.hd (k + 1) hk) (H.cont (k + 2) (by omega)) hB (continuous_Phi T Sum.inl) hAl y
  exact (h1.sub h2).const_smul T

lemma fderiv_Dk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (k : ℕ)
    (hk : k + 1 < 4) {B : ℝ} (hB : ∀ u, |iteratedDeriv (k + 2) ψ u| ≤ B) {Ar Al : ℝ → F}
    (hAr : Continuous Ar) (hAl : Continuous Al) :
    fderiv ℝ (Dk ψ T k Ar Al) = Dk ψ T (k + 1) (up Φr Ar) (up Φl Al) :=
  funext fun y => (H.hasFDerivAt_Dk T k hk hB hAr hAl y).fderiv

lemma norm_Dk_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (k : ℕ)
    (hk : k + 1 ≤ 4) (hT : 0 ≤ T) {B : ℝ} (hB : ∀ u, |iteratedDeriv (k + 1) ψ u| ≤ B) {Ar Al : ℝ → F}
    (hAr : Continuous Ar) (hAl : Continuous Al) (y : EB) :
    ‖Dk ψ T k Ar Al y‖ ≤ T * (B * (∫ t in (0:ℝ)..1, ‖Ar t‖) + B * ∫ t in (0:ℝ)..1, ‖Al t‖) := by
  rw [Dk, norm_smul, Real.norm_eq_abs, abs_of_nonneg hT]
  have a1 := norm_G_le (H.cont _ hk) hB (continuous_Phi T Sum.inr) hAr y
  have a2 := norm_G_le (H.cont _ hk) hB (continuous_Phi T Sum.inl) hAl y
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add a1 a2)) hT

end PsiHyp

namespace PsiHyp

lemma fderiv_gL (ξ : ℝ) : fderiv ℝ (gL ψ T ξ : EB → EB) = Dk ψ T 1 (up Φr Φr) (up Φl Φl) := by
  funext y
  have := H.hasFDerivAt_Dk T 0 (by norm_num) H.b2 (continuous_Phi T (Sum.inr : Fin Kg → Ib))
    (continuous_Phi T (Sum.inl : Fin Kg → Ib)) y
  exact (this.add_const (ξ • cL T)).fderiv

omit H in
lemma cr : Continuous (up Φr Φr) := continuous_up (continuous_Phi T _) (continuous_Phi T _)
omit H in
lemma cl : Continuous (up Φl Φl) := continuous_up (continuous_Phi T _) (continuous_Phi T _)
omit H in
lemma crr : Continuous (up Φr (up Φr Φr)) := continuous_up (continuous_Phi T _) (cr T)
omit H in
lemma cll : Continuous (up Φl (up Φl Φl)) := continuous_up (continuous_Phi T _) (cl T)

lemma fderiv2_gL (ξ : ℝ) :
    fderiv ℝ (fderiv ℝ (gL ψ T ξ : EB → EB)) = Dk ψ T 2 (up Φr (up Φr Φr)) (up Φl (up Φl Φl)) := by
  rw [H.fderiv_gL T ξ]; exact H.fderiv_Dk T 1 (by norm_num) H.b3 (cr T) (cl T)

lemma fderiv3_gL (ξ : ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (gL ψ T ξ : EB → EB))) =
      Dk ψ T 3 (up Φr (up Φr (up Φr Φr))) (up Φl (up Φl (up Φl Φl))) := by
  rw [H.fderiv2_gL T ξ]; exact H.fderiv_Dk T 2 (by norm_num) H.b4 (crr T) (cll T)

lemma h3 (hT : 0 ≤ T) (ξ : ℝ) (y : EB) : ‖fderiv ℝ (fderiv ℝ (gL ψ T ξ : EB → EB)) y‖ ≤ c3L T B₃ (Kg := Kg) := by
  rw [H.fderiv2_gL T ξ]; exact H.norm_Dk_le T 2 (by norm_num) hT H.b3 (crr T) (cll T) y

lemma h4 (hT : 0 ≤ T) (ξ : ℝ) (y : EB) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (gL ψ T ξ : EB → EB))) y‖ ≤ c4L T B₄ (Kg := Kg) := by
  rw [H.fderiv3_gL T ξ]
  exact H.norm_Dk_le T 3 (by norm_num) hT H.b4 (continuous_up (continuous_Phi T _) (crr T (Kg := Kg)))
    (continuous_up (continuous_Phi T _) (cll T (Kg := Kg))) y

lemma contDiff_G1 (ι : Fin Kg → Ib) : ContDiff ℝ 3 (G (iteratedDeriv 1 ψ) (Phi T ι) (Phi T ι)) := by
  have hf : ContDiff ℝ 3 (fun p : EB × ℝ => iteratedDeriv 1 ψ ⟪Phi T ι p.2, p.1⟫ • Phi T ι p.2) :=
    (H.cd1.comp (((contDiff_Phi T ι).comp contDiff_snd).inner ℝ contDiff_fst)).smul
      ((contDiff_Phi T ι).comp contDiff_snd)
  exact hf.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)

lemma contDiff_gL (ξ : ℝ) : ContDiff ℝ 3 (gL ψ T ξ : EB → EB) :=
  (((H.contDiff_G1 T Sum.inr).sub (H.contDiff_G1 T Sum.inl)).const_smul T).add contDiff_const

/-- Symmetry of the Hessian. -/
lemma inner_D1 (y v w : EB) :
    ⟪Dk ψ T 1 (up Φr Φr) (up Φl Φl) y v, w⟫ =
      T * ((∫ t in (0:ℝ)..1, iteratedDeriv 2 ψ ⟪Φr t, y⟫ * (⟪Φr t, v⟫ * ⟪Φr t, w⟫)) -
        ∫ t in (0:ℝ)..1, iteratedDeriv 2 ψ ⟪Φl t, y⟫ * (⟪Φl t, v⟫ * ⟪Φl t, w⟫)) := by
  rw [Dk, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, real_inner_smul_left, inner_sub_left,
    inner_G_up (H.cont 2 (by norm_num)) (continuous_Phi T _), inner_G_up (H.cont 2 (by norm_num)) (continuous_Phi T _)]

lemma hsym (ξ : ℝ) (y v w : EB) : ⟪fderiv ℝ (gL ψ T ξ : EB → EB) y v, w⟫ = ⟪v, fderiv ℝ (gL ψ T ξ : EB → EB) y w⟫ := by
  rw [real_inner_comm _ v, H.fderiv_gL T ξ, H.inner_D1 T, H.inner_D1 T]
  congr 2 <;> exact integral_congr fun t _ => by ring

omit H in
/-- `T ⟪Φ_ι(s), w⟫² = (Σ_l w_{ι l} φ_l(s))²`. -/
lemma T_inner_sq (hT : 0 < T) (ι : Fin Kg → Ib) (s : ℝ) (w : EB) :
    T * ⟪Phi T ι s, w⟫ ^ 2 = (∑ l, w (ι l) * (phi l).eval s) ^ 2 := by
  rw [inner_Phi, mul_pow, inv_pow, Real.sq_sqrt hT.le, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  congr 1; exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The block bound on one side. -/
lemma block (hT : 0 < T) (ι : Fin Kg → Ib) (y w : EB) :
    1 / A * ∑ l, w (ι l) ^ 2 ≤
      T * ∫ t in (0:ℝ)..1, iteratedDeriv 2 ψ ⟪Phi T ι t, y⟫ * (⟪Phi T ι t, w⟫ * ⟪Phi T ι t, w⟫) := by
  set c : ℕ → ℝ := fun l => if h : l < Kg then w (ι ⟨l, h⟩) else 0
  have hc : ∀ x : ℝ, (∑ l, w (ι l) * (phi l).eval x) = ∑ l ∈ Finset.range Kg, c l * (phi l).eval x := by
    intro x
    rw [← Fin.sum_univ_eq_sum_range (fun l => c l * (phi l).eval x)]
    exact Finset.sum_congr rfl fun l _ => by simp [c, l.isLt]
  have hc2 : ∑ l, w (ι l) ^ 2 = ∑ l ∈ Finset.range Kg, c l ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun l => c l ^ 2)]
    exact Finset.sum_congr rfl fun l _ => by simp [c, l.isLt]
  have hm : ContinuousOn (fun x => iteratedDeriv 2 ψ ⟪Phi T ι x, y⟫) (Set.Icc 0 1) :=
    ((H.cont 2 (by norm_num)).comp ((continuous_Phi T ι).inner continuous_const)).continuousOn
  have hb := (psi_block Kg c hm (m₀ := 1 / A) (m₁ := κ) (fun t _ => H.lo _) (fun t _ => H.hi _)).1
  rw [hc2]
  refine hb.trans (le_of_eq ?_)
  rw [← intervalIntegral.integral_const_mul]
  refine integral_congr fun x _ => ?_
  rw [← hc, ← T_inner_sq T hT ι x w]; ring

omit H in
lemma sum_sq_split (w : EB) : ‖w‖ ^ 2 = ∑ l, w (Sum.inl l) ^ 2 + ∑ l, w (Sum.inr l) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp [Real.norm_eq_abs, sq_abs]

/-- **(A3) for the `L`-rows**: `⟪J_L Dg w, w⟫ ≥ ‖w‖²/A`. -/
theorem hposL (hT : 0 < T) (ξ : ℝ) (y w : EB) :
    1 / A * ‖w‖ ^ 2 ≤ ⟪Jd sL (fderiv ℝ (gL ψ T ξ : EB → EB) y w), w⟫ := by
  rw [inner_Jd, H.fderiv_gL T ξ, H.inner_D1 T]
  have er : ∀ t, ⟪Φr t, Jd sL w⟫ = 1 * ⟪Φr t, w⟫ := fun t => inner_Phi_Jd T sL _ 1 (fun l => by simp [sL]) t w
  have el : ∀ t, ⟪Φl t, Jd sL w⟫ = -1 * ⟪Φl t, w⟫ := fun t => inner_Phi_Jd T sL _ (-1) (fun l => by simp [sL]) t w
  simp_rw [er, el]
  have hl := H.block T hT Sum.inl y w
  have hr := H.block T hT Sum.inr y w
  have e : ∀ (ι : Fin Kg → Ib) (c : ℝ), (∫ t in (0:ℝ)..1, iteratedDeriv 2 ψ ⟪Phi T ι t, y⟫ * (⟪Phi T ι t, w⟫ *
      (c * ⟪Phi T ι t, w⟫))) = c * ∫ t in (0:ℝ)..1, iteratedDeriv 2 ψ ⟪Phi T ι t, y⟫ *
      (⟪Phi T ι t, w⟫ * ⟪Phi T ι t, w⟫) := fun ι c => by
    rw [← intervalIntegral.integral_const_mul]; exact integral_congr fun t _ => by ring
  rw [e, e, sum_sq_split]
  nlinarith

/-! ### The objective and its gradient -/

lemma hgrad (ξ : ℝ) (y : EB) : HasFDerivAt (fL ψ T ξ) (innerSL ℝ (gL ψ T ξ y)) y := by
  have h1 := hasFDerivAt_G_scalar H.hd0 (H.cont 1 (by norm_num)) (continuous_Phi T Sum.inr) y
  have h2 := hasFDerivAt_G_scalar H.hd0 (H.cont 1 (by norm_num)) (continuous_Phi T Sum.inl) y
  have h3 := ((innerSL ℝ (cL T)).hasFDerivAt (x := y)).const_mul ξ
  have := ((h1.sub h2).const_mul T).add h3
  convert this using 1
  · funext v; rfl
  · ext v
    simp [gL, Dk, inner_add_left, inner_sub_left, real_inner_smul_left]

omit H in
/-- `‖Φ_ι(s)‖ ≤ M` on `[0, 1]`. -/
lemma exists_M (ι : Fin Kg → Ib) : ∃ M, 0 ≤ M ∧ ∀ s ∈ Set.Icc (0:ℝ) 1, ‖Phi T ι s‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_Phi T ι).continuousOn
  exact ⟨max M 0, le_max_right _ _, fun s hs => (hM s hs).trans (le_max_left _ _)⟩

lemma G_growth (ι : Fin Kg → Ib) : ∃ C, ∀ y : EB, |G ψ (Phi T ι) (fun _ => (1:ℝ)) y| ≤ C * (1 + ‖y‖) ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := PsiHyp.exists_M T ι
  set C₀ := |ψ 0| + |iteratedDeriv 1 ψ 0| * M + κ * M ^ 2
  refine ⟨C₀, fun y => ?_⟩
  have hy := norm_nonneg y
  have hpt : ∀ s ∈ Set.uIoc (0:ℝ) 1, ‖ψ ⟪Phi T ι s, y⟫ • (1:ℝ)‖ ≤ C₀ * (1 + ‖y‖) ^ 2 := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hb : |⟪Phi T ι s, y⟫| ≤ M * ‖y‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM s (Set.Ioc_subset_Icc_self hs)) hy)
    rw [smul_eq_mul, mul_one, Real.norm_eq_abs]
    refine (H.growth _).trans ?_
    have hsq : ⟪Phi T ι s, y⟫ ^ 2 ≤ (M * ‖y‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have k0 := H.κ_pos.le
    have a1 : |iteratedDeriv 1 ψ 0| * |⟪Phi T ι s, y⟫| ≤ |iteratedDeriv 1 ψ 0| * M * (1 + ‖y‖) ^ 2 := by
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left (hb.trans ?_) (abs_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ hM0; nlinarith
    have a2 : κ * ⟪Phi T ι s, y⟫ ^ 2 ≤ κ * M ^ 2 * (1 + ‖y‖) ^ 2 := by
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left (hsq.trans ?_) k0
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    have a0 : |ψ 0| ≤ |ψ 0| * (1 + ‖y‖) ^ 2 := le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
    simp only [C₀, add_mul]; linarith
  have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simpa [G] using this

lemma pfL (ξ : ℝ) : FrozenCGMT.Gauss.PolyGrowth (fL ψ T ξ : EB → ℝ) := by
  obtain ⟨C1, h1⟩ := H.G_growth T (Sum.inr : Fin Kg → Ib)
  obtain ⟨C2, h2⟩ := H.G_growth T (Sum.inl : Fin Kg → Ib)
  refine ⟨|T| * (C1 + C2) + |ξ| * ‖(cL T : EB)‖, 2, fun y => ?_⟩
  have hy := norm_nonneg y
  have hc : |ξ * ⟪(cL T : EB), y⟫| ≤ |ξ| * ‖(cL T : EB)‖ * (1 + ‖y‖) ^ 2 := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
  have hG : |T * (G ψ Φr (fun _ => (1:ℝ)) y - G ψ Φl (fun _ => (1:ℝ)) y)| ≤ |T| * (C1 + C2) * (1 + ‖y‖) ^ 2 := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
    have := add_le_add (h1 y) (h2 y); linarith
  calc |fL ψ T ξ y| ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hG hc
    _ = _ := by ring

end PsiHyp

end FrozenCGMT.BENRow
