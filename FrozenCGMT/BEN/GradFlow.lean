/-
**The gradient flow of `Φ(w) = Σ ℓ((Xw)_i − ξ_i) + Σ r(w_j)` is the BEN saddle, with the regularity of
`lem:galerkin`.**

`ℓ'` is the inverse of `ψ*'` (`exists_lp`). With `F = ∇Φ` (`gradF`), `v_i = ℓ'((Xw)_i − ξ_i)`:
* `gf_exists`, `gf_unique`: the flow `w' = −F(w)`, `w(0) = 0`, exists on `ℝ` and is unique;
* `gf_flow`: its path `(w, v, v, −w)` satisfies the system `Flow`; hence (`gf_saddle`, `gf_saddle_unique`) it is the
  unique saddle point of `𝓘_r`, with value `0` (`prop:ben-principle`);
* `gf_smooth`, `gf_dsq`: `‖w''‖ ≤ (As² + L)‖w'‖`, `‖v'‖ ≤ As‖w'‖`, `‖w'(t)‖ ≤ ‖w'(0)‖`.
-/
import FrozenCGMT.BEN.Flow
import FrozenCGMT.BEN.GalerkinConcrete

open MeasureTheory intervalIntegral RealInnerProductSpace Set
open scoped NNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace FrozenCGMT.BENRow

open FrozenCGMT.BENP

/-! ### `ℓ' = (ψ*')⁻¹` -/

namespace PsiHyp

variable {ψ : ℝ → ℝ} {A κ' B₃ B₄ : ℝ} (H : PsiHyp ψ A κ' B₃ B₄)
include H

/-- `ψ'` is `1/A`-monotone and `κ*`-Lipschitz. -/
lemma ml : ML (iteratedDeriv 1 ψ) (1 / A) κ' := by
  have hd : ∀ u, HasDerivAt (iteratedDeriv 1 ψ) (iteratedDeriv 2 ψ u) u := H.hd 1 (by norm_num)
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have := psi_mono H.hA hd H.lo a b
    rwa [div_eq_inv_mul, ← one_div] at this
  · refine psi_lip hd (fun x => ?_) a b
    rw [abs_of_nonneg ((one_div_pos.2 H.hA).le.trans (H.lo x))]
    exact H.hi x

/-- **`ℓ'` exists**: `ψ*'` has an inverse. -/
lemma exists_lp : ∃ lp : ℝ → ℝ, ∀ u, iteratedDeriv 1 ψ (lp u) = u := by
  have hA := one_div_pos.2 H.hA
  have hc := H.ml.cont
  have hs : Function.Surjective (iteratedDeriv 1 ψ) := by
    intro u
    set g := iteratedDeriv 1 ψ
    set R := A * |u - g 0| + 1
    have hR : 0 < R := by have := H.hA; positivity
    have h1 := H.ml.mono R 0
    have h2 := H.ml.mono 0 (-R)
    rw [sub_zero] at h1
    rw [zero_sub, neg_neg] at h2
    have hAR : |u - g 0| ≤ 1 / A * R := by
      have e : 1 / A * R = |u - g 0| + 1 / A := by simp only [R]; field_simp [H.hA.ne']
      rw [e]; linarith
    have k1 : 1 / A * R ≤ g R - g 0 := by
      have : 1 / A * R * R ≤ (g R - g 0) * R := by rw [mul_assoc, ← sq]; exact h1
      exact le_of_mul_le_mul_right this hR
    have k2 : 1 / A * R ≤ g 0 - g (-R) := by
      have : 1 / A * R * R ≤ (g 0 - g (-R)) * R := by rw [mul_assoc, ← sq]; exact h2
      exact le_of_mul_le_mul_right this hR
    have a := abs_le.1 hAR
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hc.continuousOn
      (show u ∈ Icc (g (-R)) (g R) from ⟨by linarith [a.1], by linarith [a.2]⟩)
    exact ⟨x, hx⟩
  exact ⟨Function.surjInv hs, Function.surjInv_eq hs⟩

variable {lp : ℝ → ℝ} (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u)
include hlp

/-- `ℓ'` is `A`-Lipschitz and monotone. -/
lemma lp_lip (a b : ℝ) : |lp a - lp b| ≤ A * |a - b| := by
  have h := H.ml.mono (lp a) (lp b)
  rw [hlp, hlp] at h
  have hA := H.hA
  rcases (abs_nonneg (lp a - lp b)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have h1 : (a - b) * (lp a - lp b) ≤ |a - b| * |lp a - lp b| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : 1 / A * |lp a - lp b| * |lp a - lp b| ≤ |a - b| * |lp a - lp b| := by
    rw [mul_assoc, abs_mul_abs_self, ← sq]; exact h.trans h1
  have h3 := le_of_mul_le_mul_right h2 h0
  rw [one_div, inv_mul_le_iff₀ hA] at h3
  exact h3

lemma lp_mono (a b : ℝ) : 0 ≤ (lp a - lp b) * (a - b) := by
  have h := H.ml.mono (lp a) (lp b)
  rw [hlp, hlp] at h
  have : 0 ≤ 1 / A * (lp a - lp b) ^ 2 := mul_nonneg (one_div_pos.2 H.hA).le (sq_nonneg _)
  linarith

lemma lp_cont : Continuous lp := by
  refine (LipschitzWith.of_dist_le_mul (K := A.toNNReal) fun a b => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal A H.hA.le]
  exact H.lp_lip hlp a b

/-- `ℓ'` is `C¹`. -/
lemma lp_contDiff : ContDiff ℝ 1 lp := by
  have hne : ∀ u, iteratedDeriv 2 ψ (lp u) ≠ 0 := fun u => ((one_div_pos.2 H.hA).trans_le (H.lo _)).ne'
  have hd : ∀ u, HasDerivAt lp (iteratedDeriv 2 ψ (lp u))⁻¹ u := fun u =>
    HasDerivAt.of_local_left_inverse (H.lp_cont hlp).continuousAt (H.hd 1 (by norm_num) (lp u)) (hne u)
      (Filter.Eventually.of_forall hlp)
  refine contDiff_one_iff_deriv.2 ⟨fun u => (hd u).differentiableAt, ?_⟩
  rw [show deriv lp = fun u => (iteratedDeriv 2 ψ (lp u))⁻¹ from funext fun u => (hd u).deriv]
  exact ((H.cont 2 (by norm_num)).comp (H.lp_cont hlp)).inv₀ hne

end PsiHyp

/-! ### The gradient -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "Ew" => EuclideanSpace ℝ κ
local notation "Ev" => EuclideanSpace ℝ ι

/-- `v_i = ℓ'((Xw)_i − ξ_i)`. -/
noncomputable def dualV (X : ι → κ → ℝ) (lp : ℝ → ℝ) (ξ : ι → ℝ) (w : Ew) : Ev :=
  WithLp.toLp 2 fun i => lp (∑ j, X i j * w j - ξ i)

/-- `∇Φ(w) = Xᵀℓ'(Xw − ξ) + r'(w)`. -/
noncomputable def gradF (X : ι → κ → ℝ) (lp r' : ℝ → ℝ) (ξ : ι → ℝ) (w : Ew) : Ew :=
  WithLp.toLp 2 fun j => ∑ i, X i j * dualV X lp ξ w i + r' (w j)

/-- `‖X‖ ≤ s`. -/
def OpB (X : ι → κ → ℝ) (s : ℝ) : Prop :=
  ∀ (u : ι → ℝ) (x : κ → ℝ), bil X u x ^ 2 ≤ s ^ 2 * (∑ i, u i ^ 2) * ∑ j, x j ^ 2

lemma nsq {τ : Type*} [Fintype τ] (x : EuclideanSpace ℝ τ) : ‖x‖ ^ 2 = ∑ j, x j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]

lemma inner_sum {τ : Type*} [Fintype τ] (x y : EuclideanSpace ℝ τ) : ⟪x, y⟫ = ∑ j, x j * y j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

section Grad

variable {X : ι → κ → ℝ} {s A μ L : ℝ} {lp r' : ℝ → ℝ} (ξ : ι → ℝ) (hs : 0 ≤ s) (hX : OpB X s) (hA : 0 ≤ A)

include hs hX in
lemma bil_le (u : Ev) (x : Ew) : |bil X (fun i => u i) (fun j => x j)| ≤ s * ‖u‖ * ‖x‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, nsq, nsq]
  exact hX _ _

include hs hX in
/-- `‖Xw‖ ≤ s‖w‖`. -/
lemma Xw_le (w : Ew) : ∑ i, (∑ j, X i j * w j) ^ 2 ≤ (s * ‖w‖) ^ 2 := by
  set u : Ev := WithLp.toLp 2 fun i => ∑ j, X i j * w j
  have h1 : bil X (fun i => u i) (fun j => w j) = ‖u‖ ^ 2 := by
    rw [nsq]; simp only [bil, u, sq]
  have h2 := (le_abs_self _).trans (bil_le hs hX u w)
  rw [h1] at h2
  have h3 : ‖u‖ ≤ s * ‖w‖ := by
    rcases (norm_nonneg u).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : ‖u‖ * ‖u‖ ≤ s * ‖w‖ * ‖u‖ := by nlinarith
      exact le_of_mul_le_mul_right this h0
  have h4 : ∑ i, (∑ j, X i j * w j) ^ 2 = ‖u‖ ^ 2 := by rw [nsq]
  rw [h4]
  exact pow_le_pow_left₀ (norm_nonneg _) h3 2

include hs hX hA in
/-- `v` is `As`-Lipschitz in `w`. -/
lemma dualV_lip (hl : ∀ a b, |lp a - lp b| ≤ A * |a - b|) (w w' : Ew) :
    ‖dualV X lp ξ w - dualV X lp ξ w'‖ ≤ A * s * ‖w - w'‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [nsq]
  have h := mul_le_mul_of_nonneg_left (Xw_le hs hX (w - w')) (sq_nonneg A)
  refine le_trans ?_ (h.trans_eq (by ring))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : ∑ j, X i j * (w - w') j = (∑ j, X i j * w j - ξ i) - (∑ j, X i j * w' j - ξ i) := by
    simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  have h1 := hl (∑ j, X i j * w j - ξ i) (∑ j, X i j * w' j - ξ i)
  rw [← e] at h1
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, sq_abs] at h2
  exact h2

/-- `⟪∇Φ(w) − ∇Φ(w'), x⟫ = (Δv)·Xx + Δr'·x`. -/
lemma grad_inner (w w' x : Ew) : ⟪gradF X lp r' ξ w - gradF X lp r' ξ w', x⟫ =
    bil X (fun i => (dualV X lp ξ w - dualV X lp ξ w') i) (fun j => x j) +
      ∑ j, (r' (w j) - r' (w' j)) * x j := by
  rw [inner_sum, bil_swap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∑ i, X i j * (dualV X lp ξ w - dualV X lp ξ w') i =
      ∑ i, X i j * dualV X lp ξ w i - ∑ i, X i j * dualV X lp ξ w' i := by
    simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  simp only [PiLp.sub_apply, gradF]
  ring

include hs hX hA in
/-- **`∇Φ` is `(As² + L)`-Lipschitz.** -/
lemma gradF_lip (hL : 0 ≤ L) (hl : ∀ a b, |lp a - lp b| ≤ A * |a - b|) (hr : ML r' μ L) (w w' : Ew) :
    ‖gradF X lp r' ξ w - gradF X lp r' ξ w'‖ ≤ (A * s ^ 2 + L) * ‖w - w'‖ := by
  set D := gradF X lp r' ξ w - gradF X lp r' ξ w'
  have h1 := grad_inner (X := X) (lp := lp) (r' := r') ξ w w' D
  have h0 : ⟪D, D⟫ = ‖D‖ ^ 2 := real_inner_self_eq_norm_sq D
  have b1 := (le_abs_self _).trans (bil_le hs hX (dualV X lp ξ w - dualV X lp ξ w') D)
  have b2 : s * ‖dualV X lp ξ w - dualV X lp ξ w'‖ * ‖D‖ ≤ s * (A * s * ‖w - w'‖) * ‖D‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dualV_lip ξ hs hX hA hl w w') hs) (norm_nonneg _)
  set R : Ew := WithLp.toLp 2 fun j => r' (w j) - r' (w' j)
  have hR : ‖R‖ ≤ L * ‖w - w'‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, nsq, nsq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hr.lip (w j) (w' j)) 2
    rw [sq_abs, mul_pow, sq_abs] at h2
    exact h2
  have b3 : ∑ j, (r' (w j) - r' (w' j)) * D j ≤ L * ‖w - w'‖ * ‖D‖ := by
    have : ∑ j, (r' (w j) - r' (w' j)) * D j = ⟪R, D⟫ := by rw [inner_sum]
    rw [this]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  rcases (norm_nonneg D).eq_or_lt with hD | hD
  · rw [← hD]; positivity
  · refine le_of_mul_le_mul_right ?_ hD
    nlinarith

/-- **`∇Φ` is monotone.** -/
lemma gradF_mono (hμ : 0 ≤ μ) (hm : ∀ a b, 0 ≤ (lp a - lp b) * (a - b)) (hr : ML r' μ L) (w w' : Ew) :
    0 ≤ ⟪gradF X lp r' ξ w - gradF X lp r' ξ w', w - w'⟫ := by
  rw [grad_inner]
  refine add_nonneg (Finset.sum_nonneg fun i _ => ?_) (Finset.sum_nonneg fun j _ => ?_)
  · have e : ∑ j, X i j * (w - w') j = (∑ j, X i j * w j - ξ i) - (∑ j, X i j * w' j - ξ i) := by
      simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
    rw [e]; exact hm _ _
  · have := hr.mono (w j) (w' j)
    exact (mul_nonneg hμ (sq_nonneg _)).trans this

lemma dualV_contDiff (hl : ContDiff ℝ 1 lp) : ContDiff ℝ 1 (dualV X lp ξ) := by
  refine contDiff_euclidean.2 fun i => ?_
  have hp : ∀ j : κ, ContDiff ℝ 1 fun w : Ew => w j := fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact hl.comp ((ContDiff.sum fun j _ => contDiff_const.mul (hp j)).sub contDiff_const)

lemma gradF_contDiff (hl : ContDiff ℝ 1 lp) (hr : ContDiff ℝ 1 r') : ContDiff ℝ 1 (gradF X lp r' ξ) := by
  refine contDiff_euclidean.2 fun j => ?_
  have hp : ∀ j : κ, ContDiff ℝ 1 fun w : Ew => w j := fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hv : ∀ i : ι, ContDiff ℝ 1 fun w : Ew => dualV X lp ξ w i := fun i =>
    contDiff_euclidean.1 (dualV_contDiff ξ hl) i
  exact (ContDiff.sum fun i _ => contDiff_const.mul (hv i)).add (hr.comp (hp j))

end Grad

/-! ### The flow and its path -/

/-- `γ` is the gradient flow of `Φ` from `0`. -/
structure IsGF (X : ι → κ → ℝ) (lp r' : ℝ → ℝ) (ξ : ι → ℝ) (γ : ℝ → Ew) : Prop where
  zero : γ 0 = 0
  flow : ∀ t, HasDerivAt γ (-gradF X lp r' ξ (γ t)) t

/-- The path `(w, v, v, −w)` of a curve. -/
noncomputable def gfPath (X : ι → κ → ℝ) (lp r' : ℝ → ℝ) (ξ : ι → ℝ) (γ : ℝ → Ew) : Path ι κ :=
  ⟨fun j t => -gradF X lp r' ξ (γ t) j, fun i t => dualV X lp ξ (γ t) i, fun i t => dualV X lp ξ (γ t) i,
    fun j t => -γ t j⟩

/-- The derivatives of the path. -/
noncomputable def gfD (X : ι → κ → ℝ) (lp r' : ℝ → ℝ) (ξ : ι → ℝ) (γ : ℝ → Ew) : Path ι κ :=
  ⟨fun j t => -(fderiv ℝ (gradF X lp r' ξ) (γ t) (-gradF X lp r' ξ (γ t))) j,
    fun i t => (fderiv ℝ (dualV X lp ξ) (γ t) (-gradF X lp r' ξ (γ t))) i,
    fun i t => (fderiv ℝ (dualV X lp ξ) (γ t) (-gradF X lp r' ξ (γ t))) i,
    fun j t => gradF X lp r' ξ (γ t) j⟩

lemma hasDerivAt_coord {τ : Type*} [Fintype τ] {f : ℝ → EuclideanSpace ℝ τ} {f' : EuclideanSpace ℝ τ} {t : ℝ}
    (h : HasDerivAt f f' t) (j : τ) : HasDerivAt (fun t => f t j) (f' j) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t h)

section GF

variable {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L : ℝ} {ψ lp r' : ℝ → ℝ} (H : PsiHyp ψ A κ' B₃ B₄)
  (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s) (hX : OpB X s)
  (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r')

include H hlp hs hX hL hr in
lemma neg_lip : LipschitzWith (A * s ^ 2 + L).toNNReal fun w => -gradF X lp r' ξ w := by
  have hA := H.hA.le
  refine LipschitzWith.of_dist_le_mul fun w w' => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm,
    show -gradF X lp r' ξ w - -gradF X lp r' ξ w' = -(gradF X lp r' ξ w - gradF X lp r' ξ w') by abel, norm_neg]
  exact gradF_lip ξ hs hX hA hL (H.lp_lip hlp) hr w w'

include H hlp hs hX hL hr hr1 in
/-- **The gradient flow exists, globally.** -/
theorem gf_exists : ∃ γ, IsGF X lp r' ξ γ := by
  obtain ⟨γ, h0, h⟩ := flow_exists (neg_lip H hlp ξ hs hX hL hr)
    (gradF_contDiff ξ (H.lp_contDiff hlp) hr1).neg 0
  exact ⟨γ, h0, h⟩

include H hlp hs hX hL hr in
/-- **It is unique.** -/
theorem gf_unique {γ γ' : ℝ → Ew} (h : IsGF X lp r' ξ γ) (h' : IsGF X lp r' ξ γ') (T : ℝ) :
    EqOn γ γ' (Icc 0 T) :=
  flow_unique (neg_lip H hlp ξ hs hX hL hr)
    (fun t _ => (h.flow t).continuousAt.continuousWithinAt) (fun t _ => (h.flow t).hasDerivWithinAt)
    (fun t _ => (h'.flow t).continuousAt.continuousWithinAt) (fun t _ => (h'.flow t).hasDerivWithinAt)
    (h.zero.trans h'.zero.symm)

variable {γ : ℝ → EuclideanSpace ℝ κ} (hγ : IsGF X lp r' ξ γ)
include hγ

lemma IsGF.cont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ.flow t).continuousAt

include H hlp hr1 in
/-- **The path of the flow is smooth.** -/
theorem gf_smooth : Smooth (gfPath X lp r' ξ γ) (gfD X lp r' ξ γ) := by
  have cF := gradF_contDiff (X := X) ξ (H.lp_contDiff hlp) hr1
  have cV := dualV_contDiff (X := X) ξ (H.lp_contDiff hlp)
  have hc := IsGF.cont ξ hγ
  have dF : ∀ t, HasDerivAt (fun t => gradF X lp r' ξ (γ t))
      (fderiv ℝ (gradF X lp r' ξ) (γ t) (-gradF X lp r' ξ (γ t))) t := fun t =>
    ((cF.differentiable (by norm_num)) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ.flow t)
  have dV : ∀ t, HasDerivAt (fun t => dualV X lp ξ (γ t))
      (fderiv ℝ (dualV X lp ξ) (γ t) (-gradF X lp r' ξ (γ t))) t := fun t =>
    ((cV.differentiable (by norm_num)) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ.flow t)
  have k1 : Continuous fun t => fderiv ℝ (gradF X lp r' ξ) (γ t) (-gradF X lp r' ξ (γ t)) :=
    ((cF.continuous_fderiv (by norm_num)).comp hc).clm_apply (cF.continuous.comp hc).neg
  have k2 : Continuous fun t => fderiv ℝ (dualV X lp ξ) (γ t) (-gradF X lp r' ξ (γ t)) :=
    ((cV.continuous_fderiv (by norm_num)).comp hc).clm_apply (cF.continuous.comp hc).neg
  have co : ∀ {τ : Type _} [Fintype τ] (j : τ), Continuous fun x : EuclideanSpace ℝ τ => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have coi : ∀ (j : ι), Continuous fun x : EuclideanSpace ℝ ι => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  exact ⟨fun j t => (hasDerivAt_coord (dF t) j).neg, fun i t => hasDerivAt_coord (dV t) i,
    fun i t => hasDerivAt_coord (dV t) i,
    fun j t => (hasDerivAt_coord (hγ.flow t) j).neg.congr_deriv (by simp [gfD]),
    fun j => ((co j).comp k1).neg, fun i => (coi i).comp k2, fun i => (coi i).comp k2,
    fun j => (co j).comp (cF.continuous.comp hc)⟩

include H hlp hr1 in
/-- `∫₀ᵗ w' = w`. -/
lemma gf_w (j : κ) (t : ℝ) : (gfPath X lp r' ξ γ).w j t = γ t j := by
  have hc := cont_of_deriv ((gf_smooth H hlp ξ hr1 hγ).a j)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => (hasDerivAt_coord (hγ.flow s) j).congr_deriv (show _ = (gfPath X lp r' ξ γ).a j s from rfl))
    (hc.intervalIntegrable _ _)
  show ∫ s in (0:ℝ)..t, (gfPath X lp r' ξ γ).a j s = _
  rw [h, hγ.zero]; simp

include H hlp hr1 in
/-- **The path of the gradient flow solves the system of the principle.** -/
theorem gf_flow {T : ℝ} (hT : 0 < T) :
    Flow X (fun i v => iteratedDeriv 1 ψ v + ξ i) r' T (gfPath X lp r' ξ γ) where
  adm := (gf_smooth H hlp ξ hr1 hγ).adm hT
  dual t _ i := by
    simp_rw [gf_w H hlp ξ hr1 hγ]
    show iteratedDeriv 1 ψ (lp (∑ j, X i j * γ t j - ξ i)) + ξ i = _
    rw [hlp]; ring
  grad t _ j := by
    rw [gf_w H hlp ξ hr1 hγ]
    show -(∑ i, X i j * dualV X lp ξ (γ t) i + r' (γ t j)) = -(∑ i, X i j * dualV X lp ξ (γ t) i) - r' (γ t j)
    ring
  v12 := rfl
  ρw j t := by rw [gf_w H hlp ξ hr1 hγ]; rfl

include H hlp hs hX hμ hL hr hr1 in
/-- **The regularity bound**: `D`-norm `≤ T(T²(As²+L)² + 2(As)² + 1)‖∇Φ(0)‖²`. -/
theorem gf_dsq {T : ℝ} (hT : 0 < T) : dsq T (gfD X lp r' ξ γ) ≤
    T * (T ^ 2 * (A * s ^ 2 + L) ^ 2 + 2 * (A * s) ^ 2 + 1) * ‖gradF X lp r' ξ 0‖ ^ 2 := by
  have hA := H.hA.le
  have hsm := gf_smooth H hlp ξ hr1 hγ
  set B := ‖gradF X lp r' ξ 0‖
  have hsp : ∀ t ∈ Icc 0 T, ‖gradF X lp r' ξ (γ t)‖ ≤ B := fun t ht => by
    have := gf_speed (gradF_mono (X := X) ξ hμ (H.lp_mono hlp) hr) (IsGF.cont ξ hγ).continuousOn
      (fun t _ => (hγ.flow t).hasDerivWithinAt) ht.1
    rwa [hγ.zero] at this
  -- `∫ ‖x(t)‖² ≤ T (c B)²`
  have key : ∀ {τ : Type _} [Fintype τ] (x : ℝ → EuclideanSpace ℝ τ) (f : τ → ℝ → ℝ) (c : ℝ), 0 ≤ c →
      (∀ j, Continuous (f j)) → (∀ t, ∑ j, f j t ^ 2 = ‖x t‖ ^ 2) →
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ c * ‖gradF X lp r' ξ (γ t)‖) →
      ∑ j, ∫ t in (0:ℝ)..T, f j t * f j t ≤ T * (c * B) ^ 2 := by
    intro τ _ x f c hc hf he hb
    have hi : ∀ j, IntervalIntegrable (fun t => f j t * f j t) volume 0 T := fun j =>
      ((hf j).mul (hf j)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_finsetSum fun j _ => hi j]
    have : ∫ t in (0:ℝ)..T, ∑ j, f j t * f j t ≤ ∫ t in (0:ℝ)..T, (c * B) ^ 2 := by
      refine intervalIntegral.integral_mono_on hT.le
        ((continuous_finsetSum _ fun j _ => (hf j).mul (hf j)).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t ht => ?_
      have e : ∑ j, f j t * f j t = ‖x t‖ ^ 2 := by rw [← he t]; exact Finset.sum_congr rfl fun j _ => (sq _).symm
      rw [e]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hb t ht).trans (mul_le_mul_of_nonneg_left (hsp t ht) hc)) 2
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have key' : ∀ (x : ℝ → EuclideanSpace ℝ ι) (f : ι → ℝ → ℝ) (c : ℝ), 0 ≤ c →
      (∀ j, Continuous (f j)) → (∀ t, ∑ j, f j t ^ 2 = ‖x t‖ ^ 2) →
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ c * ‖gradF X lp r' ξ (γ t)‖) →
      ∑ j, ∫ t in (0:ℝ)..T, f j t * f j t ≤ T * (c * B) ^ 2 := by
    intro x f c hc hf he hb
    have hi : ∀ j, IntervalIntegrable (fun t => f j t * f j t) volume 0 T := fun j =>
      ((hf j).mul (hf j)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_finsetSum fun j _ => hi j]
    have : ∫ t in (0:ℝ)..T, ∑ j, f j t * f j t ≤ ∫ t in (0:ℝ)..T, (c * B) ^ 2 := by
      refine intervalIntegral.integral_mono_on hT.le
        ((continuous_finsetSum _ fun j _ => (hf j).mul (hf j)).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t ht => ?_
      have e : ∑ j, f j t * f j t = ‖x t‖ ^ 2 := by rw [← he t]; exact Finset.sum_congr rfl fun j _ => (sq _).symm
      rw [e]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hb t ht).trans (mul_le_mul_of_nonneg_left (hsp t ht) hc)) 2
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have fF : ∀ w, ‖fderiv ℝ (gradF X lp r' ξ) w‖ ≤ A * s ^ 2 + L := fun w => by
    have hl : LipschitzWith (A * s ^ 2 + L).toNNReal (gradF X lp r' ξ) := by
      refine LipschitzWith.of_dist_le_mul fun w w' => ?_
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
      exact gradF_lip ξ hs hX hA hL (H.lp_lip hlp) hr w w'
    have := norm_fderiv_le_of_lipschitz ℝ hl (x₀ := w)
    rwa [Real.coe_toNNReal _ (by positivity)] at this
  have fV : ∀ w, ‖fderiv ℝ (dualV X lp ξ) w‖ ≤ A * s := fun w => by
    have hl : LipschitzWith (A * s).toNNReal (dualV X lp ξ) := by
      refine LipschitzWith.of_dist_le_mul fun w w' => ?_
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
      exact dualV_lip ξ hs hX hA (H.lp_lip hlp) w w'
    have := norm_fderiv_le_of_lipschitz ℝ hl (x₀ := w)
    rwa [Real.coe_toNNReal _ (by positivity)] at this
  have e1 := key (fun t => fderiv ℝ (gradF X lp r' ξ) (γ t) (-gradF X lp r' ξ (γ t)))
    (gfD X lp r' ξ γ).a (A * s ^ 2 + L) (by positivity) hsm.ca (fun t => by rw [nsq]; simp [gfD])
    (fun t _ => by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_neg]; exact mul_le_mul_of_nonneg_right (fF _) (norm_nonneg _))
  have e2 := key' (fun t => fderiv ℝ (dualV X lp ξ) (γ t) (-gradF X lp r' ξ (γ t)))
    (gfD X lp r' ξ γ).v2 (A * s) (by positivity) hsm.cv2 (fun t => by rw [nsq]; simp [gfD])
    (fun t _ => by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_neg]; exact mul_le_mul_of_nonneg_right (fV _) (norm_nonneg _))
  have e4 := key (fun t => gradF X lp r' ξ (γ t)) (gfD X lp r' ξ γ).ρ 1 zero_le_one hsm.cρ
    (fun t => by rw [nsq]; simp [gfD]) (fun t _ => by rw [one_mul])
  have e3 : ∑ i, ∫ t in (0:ℝ)..T, (gfD X lp r' ξ γ).v1 i t * (gfD X lp r' ξ γ).v1 i t ≤ T * (A * s * B) ^ 2 := e2
  rw [dsq]
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left e1 (sq_nonneg T)) e2) e3) e4).trans
    (le_of_eq (by ring))

end GF

/-! ### `prop:ben-principle` for the gradient flow -/

/-- A `PsiHyp` function (plus a label) is strongly convex. -/
lemma PsiHyp.sc {ψ : ℝ → ℝ} {A κ' B₃ B₄ : ℝ} (H : PsiHyp ψ A κ' B₃ B₄) (ξ : ℝ) :
    SC (fun v => ψ v + ξ * v) (fun v => iteratedDeriv 1 ψ v + ξ) (1 / A) where
  cont := H.hc.continuous.add (continuous_const.mul continuous_id)
  low a b := by
    -- `g(x) = ψ(x) − ψ'(a)(x − a) − (x − a)²/(2A)` has derivative of the sign of `x − a`
    set g : ℝ → ℝ := fun x => ψ x - iteratedDeriv 1 ψ a * (x - a) - 1 / A / 2 * (x - a) ^ 2
    have hd : ∀ x, HasDerivAt g (iteratedDeriv 1 ψ x - iteratedDeriv 1 ψ a - 1 / A * (x - a)) x := fun x => by
      have h1 := ((hasDerivAt_id x).sub_const a).const_mul (iteratedDeriv 1 ψ a)
      have h2 := (((hasDerivAt_id x).sub_const a).pow 2).const_mul (1 / A / 2)
      refine (((H.hd0 x).sub h1).sub h2).congr_deriv ?_
      simp; ring
    have hgab : g a ≤ g b := by
      rcases le_total a b with h | h
      · refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun x _ => (hd x).continuousAt.continuousWithinAt)
          (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
          (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
        rw [interior_Icc] at hx
        rw [(hd x).deriv]
        have := H.ml.mono x a
        have hxa : 0 < x - a := by linarith [hx.1]
        have : 1 / A * (x - a) * (x - a) ≤ (iteratedDeriv 1 ψ x - iteratedDeriv 1 ψ a) * (x - a) := by
          rw [mul_assoc, ← sq]; exact this
        linarith [le_of_mul_le_mul_right this hxa]
      · refine antitoneOn_of_deriv_nonpos (convex_Icc b a) (fun x _ => (hd x).continuousAt.continuousWithinAt)
          (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
          (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
        rw [interior_Icc] at hx
        rw [(hd x).deriv]
        have := H.ml.mono a x
        have hxa : 0 < a - x := by linarith [hx.2]
        have : 1 / A * (a - x) * (a - x) ≤ (iteratedDeriv 1 ψ a - iteratedDeriv 1 ψ x) * (a - x) := by
          rw [mul_assoc, ← sq]; exact this
        linarith [le_of_mul_le_mul_right this hxa]
    have e0 : g a = ψ a := by simp [g]
    have e1 : g b = ψ b - iteratedDeriv 1 ψ a * (b - a) - 1 / A / 2 * (b - a) ^ 2 := rfl
    rw [e0, e1] at hgab
    linarith
  growth := by
    refine ⟨|ψ 0| + |iteratedDeriv 1 ψ 0| + κ' + |ξ|, fun u => ?_⟩
    have h := H.growth u
    have hk := H.κ_pos.le
    have hu : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1), abs_nonneg u]
    have h1 : (1:ℝ) ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
    have t : |ψ u + ξ * u| ≤ |ψ u| + |ξ| * |u| := by rw [← abs_mul]; exact abs_add_le _ _
    have a1 := mul_le_mul_of_nonneg_left hu (abs_nonneg ξ)
    have a2 := mul_le_mul_of_nonneg_left hu (abs_nonneg (iteratedDeriv 1 ψ 0))
    have a3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (ψ 0))
    have a4 : κ' * u ^ 2 ≤ κ' * (1 + u ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hk
    nlinarith

/-- `λw²/2`. -/
lemma sc_quad (lam : ℝ) : SC (fun x => lam / 2 * x ^ 2) (fun x => lam * x) lam where
  cont := continuous_const.mul (continuous_id.pow 2)
  low a b := le_of_eq (by ring)
  growth := ⟨|lam| / 2, fun u => by
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg u), abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)⟩

/-- **`prop:ben-principle`**: the gradient flow gives a saddle point of `𝓘_r`, its value is `0`, and it is the unique
saddle point. -/
theorem gf_saddle {X : ι → κ → ℝ} {A κ' B₃ B₄ cr T : ℝ} {ψ lp r r' : ℝ → ℝ} (H : PsiHyp ψ A κ' B₃ B₄)
    (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (ξ : ι → ℝ) (hr : SC r r' cr) (hcr : 0 ≤ cr)
    (hr1 : ContDiff ℝ 1 r') (hT : 0 < T) {γ : ℝ → EuclideanSpace ℝ κ} (hγ : IsGF X lp r' ξ γ) :
    (IsSaddle X (fun i v => ψ v + ξ i * v) r T (gfPath X lp r' ξ γ) ∧
      act X (fun i v => ψ v + ξ i * v) r T (gfPath X lp r' ξ γ) = 0) ∧
    (0 < cr → ∀ z', IsSaddle X (fun i v => ψ v + ξ i * v) r T z' →
      (∀ j, z'.w j =ᵐ[μT T] (gfPath X lp r' ξ γ).w j) ∧ (∀ i, z'.v2 i =ᵐ[μT T] (gfPath X lp r' ξ γ).v2 i) ∧
      (∀ i, z'.v1 i =ᵐ[μT T] (gfPath X lp r' ξ γ).v1 i) ∧ ∀ j, z'.ρ j =ᵐ[μT T] (gfPath X lp r' ξ γ).ρ j) :=
  have hz := gf_flow H hlp ξ hr1 hγ hT
  have hA := one_div_pos.2 H.hA
  ⟨ben_saddle (fun i => H.sc (ξ i)) hr hA.le hcr hT hz,
   fun hc z' hz' => ben_unique (fun i => H.sc (ξ i)) hr hA hc hT hz hz'⟩

end FrozenCGMT.BENRow
