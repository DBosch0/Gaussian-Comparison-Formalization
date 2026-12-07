/-
**The BEN flow with time-dependent sources, and the concrete `lem:galerkin` with sources.**

For `C¹` sources `h^L_i(t)`, `h^R_j(t)` that are Lipschitz in `t` (constants `M_L`, `M_R`, as vectors), the field
`G(t, w) = Xᵀℓ'(Xw − ξ + h^L(t)) + r'(w) + h^R(t)` (`Gs`) is monotone, `(As² + L)`-Lipschitz in `w` and
`(AsM_L + M_R)`-Lipschitz in `t`, so (`BEN/NonAutoFlow`):
* `gs_exists`: the flow `w' = −G(t, w)`, `w(0) = 0` exists;
* `gs_flowSrc`: its path `(w, v, v, −w)`, `v = ℓ'(Xw − ξ + h^L)`, solves the BEN system with sources (`FlowSrc`);
* `gs_smooth`: the path is `C¹`;
* `gs_dsq`: with `U = ‖G(0, 0)‖ + (AsM_L + M_R)T` (the speed bound `na_speed`),
  `D-norm ≤ T³(AsM_L + M_R + (As² + L)U)² + 2T(AM_L + AsU)² + TU²`;
* **`galerkin_rate_src`**: the concrete `lem:galerkin` with sources: the Galerkin saddle with sources is within
  `(2(L+s)²/μ² + 2)·T²C/((2K−1)(2K+1))` of the flow in `L²(0, T)`, and its endpoint within `(L+s)²/(2μ)·T²C/(…)`.
-/
import FrozenCGMT.BEN.GradFlow
import FrozenCGMT.BEN.NonAutoFlow
import FrozenCGMT.BEN.GalerkinSrc

open MeasureTheory intervalIntegral RealInnerProductSpace Set
open scoped NNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.BENRow

open FrozenCGMT.BENP

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "Ew" => EuclideanSpace ℝ κ
local notation "Ev" => EuclideanSpace ℝ ι

/-- **The hypotheses on `ℓ'` used by the flow**: `ℓ' = lp` is `C¹`, nondecreasing and `A`-Lipschitz, i.e. `ℓ` is convex and
`C²` with `0 ≤ ℓ'' ≤ A`. -/
structure DLossHyp (lp : ℝ → ℝ) (A : ℝ) : Prop where
  hA : 0 ≤ A
  cd : ContDiff ℝ 1 lp
  lip : ∀ a b, |lp a - lp b| ≤ A * |a - b|
  mono : ∀ a b, 0 ≤ (lp a - lp b) * (a - b)

/-- **The paper's hypothesis**: `ℓ ∈ C²` with `0 ≤ ℓ'' ≤ A` gives `DLossHyp ℓ' A`. -/
lemma DLossHyp.of_C2 {l : ℝ → ℝ} {A : ℝ} (hc : ContDiff ℝ 2 l) (hlo : ∀ u, 0 ≤ deriv (deriv l) u)
    (hhi : ∀ u, deriv (deriv l) u ≤ A) : DLossHyp (deriv l) A := by
  have hd : ContDiff ℝ 1 (deriv l) := by
    have := (contDiff_succ_iff_deriv (n := 1)).1 hc
    exact this.2.2
  have hdd : ∀ u, HasDerivAt (deriv l) (deriv (deriv l) u) u := fun u =>
    ((hd.differentiable (by norm_num)) u).hasDerivAt
  have hA : 0 ≤ A := (hlo 0).trans (hhi 0)
  have hm : Monotone (deriv l) := monotone_of_deriv_nonneg (hd.differentiable (by norm_num)) hlo
  refine ⟨hA, hd, fun a b => ?_, fun a b => ?_⟩
  · have hl : LipschitzWith A.toNNReal (deriv l) := by
      refine lipschitzWith_of_nnnorm_deriv_le (hd.differentiable (by norm_num)) fun u => ?_
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hA, Real.norm_eq_abs, abs_of_nonneg (hlo u)]
      exact hhi u
    have := hl.dist_le_mul a b
    rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hA] at this
  · rcases le_total a b with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hm h)) (sub_nonpos.2 h)
    · exact mul_nonneg (sub_nonneg.2 (hm h)) (sub_nonneg.2 h)

/-- For the regulariser: `r ∈ C²` with `0 ≤ r'' ≤ L` gives `ML r' 0 L` (through `DLossHyp.of_C2`). -/
lemma DLossHyp.ml {f : ℝ → ℝ} {L : ℝ} (h : DLossHyp f L) : ML f 0 L :=
  ⟨fun a b => by simpa using h.mono a b, h.lip⟩

/-- `ass:ben` gives these hypotheses. -/
lemma PsiHyp.loss {ψ lp : ℝ → ℝ} {A κ' B₃ B₄ : ℝ} (H : PsiHyp ψ A κ' B₃ B₄)
    (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) : DLossHyp lp A :=
  ⟨H.hA.le, H.lp_contDiff hlp, H.lp_lip hlp, H.lp_mono hlp⟩

/-- `‖Xᵀu‖ ≤ s‖u‖`. -/
lemma XTu_le {X : ι → κ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hX : OpB X s) (u : Ev) :
    ‖(WithLp.toLp 2 (fun j => ∑ i, X i j * u i) : Ew)‖ ≤ s * ‖u‖ := by
  set x : Ew := WithLp.toLp 2 fun j => ∑ i, X i j * u i
  have h1 : bil X (fun i => u i) (fun j => x j) = ‖x‖ ^ 2 := by
    rw [bil_swap, nsq]; simp only [x, PiLp.toLp_apply, sq]
  have h2 := (le_abs_self _).trans (bil_le hs hX u x)
  rw [h1] at h2
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have : ‖x‖ * ‖x‖ ≤ s * ‖u‖ * ‖x‖ := by nlinarith
    exact le_of_mul_le_mul_right this h0

/-- `v` is `A`-Lipschitz in the label vector. -/
lemma dualV_xi_lip {X : ι → κ → ℝ} {A : ℝ} {lp : ℝ → ℝ} (hA : 0 ≤ A) (hl : ∀ a b, |lp a - lp b| ≤ A * |a - b|)
    (ξ ξ' : ι → ℝ) (w : Ew) :
    ‖dualV X lp ξ w - dualV X lp ξ' w‖ ≤ A * ‖(WithLp.toLp 2 ξ : Ev) - WithLp.toLp 2 ξ'‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [nsq, mul_pow, nsq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := hl (∑ j, X i j * w j - ξ i) (∑ j, X i j * w j - ξ' i)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, sq_abs] at h2
  simp only [PiLp.sub_apply, dualV, PiLp.toLp_apply]
  exact h2.trans (le_of_eq (by ring))

/-- `Σ_j ∫₀ᵀ f_j² ≤ T c²` when `Σ_j f_j² = ‖x‖²` and `‖x‖ ≤ c` on `[0, T]`. -/
lemma sum_int_sq_le {τ : Type*} [Fintype τ] {T c : ℝ} (hT : 0 ≤ T) (x : ℝ → EuclideanSpace ℝ τ)
    (f : τ → ℝ → ℝ) (hf : ∀ j, Continuous (f j)) (he : ∀ t, ∑ j, f j t ^ 2 = ‖x t‖ ^ 2)
    (hb : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ c) : ∑ j, ∫ t in (0:ℝ)..T, f j t * f j t ≤ T * c ^ 2 := by
  have hi : ∀ j, IntervalIntegrable (fun t => f j t * f j t) volume 0 T := fun j =>
    ((hf j).mul (hf j)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum fun j _ => hi j]
  have : ∫ t in (0:ℝ)..T, ∑ j, f j t * f j t ≤ ∫ t in (0:ℝ)..T, c ^ 2 := by
    refine intervalIntegral.integral_mono_on hT
      ((continuous_finsetSum _ fun j _ => (hf j).mul (hf j)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun t ht => ?_
    have e : ∑ j, f j t * f j t = ‖x t‖ ^ 2 := by rw [← he t]; exact Finset.sum_congr rfl fun j _ => (sq _).symm
    rw [e]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2
  refine this.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- The source vector `h(t)`. -/
noncomputable def svec {τ : Type*} (h : τ → ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ τ := WithLp.toLp 2 fun i => h i t

/-- The labels shifted by the source, `ξ_i − h^L_i(t)`. -/
def xiT (ξ : ι → ℝ) (hL : ι → ℝ → ℝ) (t : ℝ) : ι → ℝ := fun i => ξ i - hL i t

/-- The field `G(t, w) = ∇Φ_{ξ − h^L(t)}(w) + h^R(t)`. -/
noncomputable def Gs (X : ι → κ → ℝ) (lp r' : ℝ → ℝ) (ξ : ι → ℝ) (hL : ι → ℝ → ℝ) (hR : κ → ℝ → ℝ) (t : ℝ)
    (w : Ew) : Ew :=
  gradF X lp r' (xiT ξ hL t) w + WithLp.toLp 2 fun j => hR j t

/-- `v(t, w) = ℓ'(Xw − ξ + h^L(t))`. -/
noncomputable def Vs (X : ι → κ → ℝ) (lp : ℝ → ℝ) (ξ : ι → ℝ) (hL : ι → ℝ → ℝ) (t : ℝ) (w : Ew) : Ev :=
  dualV X lp (xiT ξ hL t) w

/-- The path `(w, v, v, −w)` of a curve. -/
noncomputable def gsPath (X : ι → κ → ℝ) (lp r' : ℝ → ℝ) (ξ : ι → ℝ) (hL : ι → ℝ → ℝ) (hR : κ → ℝ → ℝ)
    (γ : ℝ → Ew) : Path ι κ :=
  ⟨fun j t => -Gs X lp r' ξ hL hR t (γ t) j, fun i t => Vs X lp ξ hL t (γ t) i,
    fun i t => Vs X lp ξ hL t (γ t) i, fun j t => -γ t j⟩

/-- Its derivatives. -/
noncomputable def gsD (X : ι → κ → ℝ) (lp r' : ℝ → ℝ) (ξ : ι → ℝ) (hL : ι → ℝ → ℝ) (hR : κ → ℝ → ℝ)
    (γ : ℝ → Ew) : Path ι κ :=
  ⟨fun j t => -(fderiv ℝ (fun p : ℝ × Ew => Gs X lp r' ξ hL hR p.1 p.2) (t, γ t)
      ((1 : ℝ), -Gs X lp r' ξ hL hR t (γ t))) j,
    fun i t => (fderiv ℝ (fun p : ℝ × Ew => Vs X lp ξ hL p.1 p.2) (t, γ t)
      ((1 : ℝ), -Gs X lp r' ξ hL hR t (γ t))) i,
    fun i t => (fderiv ℝ (fun p : ℝ × Ew => Vs X lp ξ hL p.1 p.2) (t, γ t)
      ((1 : ℝ), -Gs X lp r' ξ hL hR t (γ t))) i,
    fun j t => Gs X lp r' ξ hL hR t (γ t) j⟩

section Src

variable {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L NL NR : ℝ} {dψ lp r' : ℝ → ℝ} (H : DLossHyp lp A)
  (hlp : ∀ u, dψ (lp u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s) (hX : OpB X s)
  (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r')
  {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ} (cL : ∀ i, ContDiff ℝ 1 (hsL i)) (cR : ∀ j, ContDiff ℝ 1 (hsR j))
  (hNL : 0 ≤ NL) (hNR : 0 ≤ NR)
  (lL : ∀ t t', ‖svec hsL t - svec hsL t'‖ ≤ NL * |t - t'|)
  (lR : ∀ t t', ‖svec hsR t - svec hsR t'‖ ≤ NR * |t - t'|)

lemma xiT_sub (t t' : ℝ) : (WithLp.toLp 2 (xiT ξ hsL t) : Ev) - WithLp.toLp 2 (xiT ξ hsL t') =
    -(svec hsL t - svec hsL t') := by
  ext i; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.toLp_apply, xiT, svec]; ring

include H hlp cL in
lemma Vs_contDiff : ContDiff ℝ 1 fun p : ℝ × Ew => Vs X lp ξ hsL p.1 p.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  have pk : ∀ k : κ, ContDiff ℝ 1 fun p : ℝ × Ew => p.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd
  show ContDiff ℝ 1 fun p : ℝ × Ew => lp (∑ k, X i k * p.2 k - (ξ i - hsL i p.1))
  exact (H.cd).comp ((ContDiff.sum fun k _ => contDiff_const.mul (pk k)).sub
    (contDiff_const.sub ((cL i).comp contDiff_fst)))

include H hlp hr1 cL cR in
lemma Gs_contDiff : ContDiff ℝ 1 fun p : ℝ × Ew => Gs X lp r' ξ hsL hsR p.1 p.2 := by
  refine contDiff_euclidean.2 fun j => ?_
  have pk : ∀ k : κ, ContDiff ℝ 1 fun p : ℝ × Ew => p.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd
  have hv : ∀ i, ContDiff ℝ 1 fun p : ℝ × Ew => Vs X lp ξ hsL p.1 p.2 i := fun i =>
    contDiff_euclidean.1 (Vs_contDiff (X := X) H hlp ξ cL) i
  show ContDiff ℝ 1 fun p : ℝ × Ew => (∑ i, X i j * Vs X lp ξ hsL p.1 p.2 i + r' (p.2 j)) + hsR j p.1
  exact ((ContDiff.sum fun i _ => contDiff_const.mul (hv i)).add (hr1.comp (pk j))).add ((cR j).comp contDiff_fst)

include H hlp hs hX in
lemma Vs_lipt (t t' : ℝ) (w : Ew) : ‖Vs X lp ξ hsL t w - Vs X lp ξ hsL t' w‖ ≤
    A * ‖svec hsL t - svec hsL t'‖ := by
  have := dualV_xi_lip (X := X) H.hA (H.lip) (xiT ξ hsL t) (xiT ξ hsL t') w
  rwa [xiT_sub, norm_neg] at this

include H hlp hs hX hμ hL hr hr1 cL cR hNL hNR lL lR in
/-- **The field with sources is a monotone, Lipschitz, `C¹` time-dependent field.** -/
theorem gs_field : NAField (Gs X lp r' ξ hsL hsR) (A * s ^ 2 + L) (A * s * NL + NR) := by
  have hA := H.hA
  have dG : ∀ t x y, Gs X lp r' ξ hsL hsR t x - Gs X lp r' ξ hsL hsR t y =
      gradF X lp r' (xiT ξ hsL t) x - gradF X lp r' (xiT ξ hsL t) y := fun t x y => by
    simp only [Gs]; abel
  refine ⟨Gs_contDiff (X := X) H hlp ξ hr1 cL cR, fun t x y => ?_, fun t x y => ?_, fun t t' x => ?_, by positivity,
    by positivity⟩
  · rw [dG]; exact gradF_mono (X := X) _ hμ (H.mono) hr x y
  · rw [dG]; exact gradF_lip _ hs hX hA hL (H.lip) hr x y
  · have e : Gs X lp r' ξ hsL hsR t x - Gs X lp r' ξ hsL hsR t' x =
        (WithLp.toLp 2 (fun j => ∑ i, X i j * (Vs X lp ξ hsL t x - Vs X lp ξ hsL t' x) i) : Ew) +
          (svec hsR t - svec hsR t') := by
      ext j
      simp only [Gs, svec, Vs, gradF, PiLp.add_apply, PiLp.sub_apply, PiLp.toLp_apply, mul_sub,
        Finset.sum_sub_distrib]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := (XTu_le hs hX _).trans (mul_le_mul_of_nonneg_left (Vs_lipt (hsL := hsL) H hlp ξ hs hX t t' x) hs)
    have h2 := mul_le_mul_of_nonneg_left (lL t t') (mul_nonneg hs hA)
    have h3 := lR t t'
    nlinarith [abs_nonneg (t - t')]

include H hlp hs hX hμ hL hr hr1 cL cR hNL hNR lL lR in
/-- **The flow with sources exists.** -/
theorem gs_exists : ∃ γ : ℝ → Ew, γ 0 = 0 ∧ ∀ t, HasDerivAt γ (-Gs X lp r' ξ hsL hsR t (γ t)) t :=
  na_flow_exists (gs_field H hlp ξ hs hX hμ hL hr hr1 cL cR hNL hNR lL lR) 0

variable {γ : ℝ → EuclideanSpace ℝ κ} (h0 : γ 0 = 0) (hγ : ∀ t, HasDerivAt γ (-Gs X lp r' ξ hsL hsR t (γ t)) t)

include hγ in
lemma gs_cont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt

include H hlp hr1 cL cR hγ in
/-- **The path of the flow with sources is smooth.** -/
theorem gs_smooth : Smooth (gsPath X lp r' ξ hsL hsR γ) (gsD X lp r' ξ hsL hsR γ) := by
  have cG := Gs_contDiff (X := X) H hlp ξ hr1 cL cR
  have cV := Vs_contDiff (X := X) H hlp ξ cL
  have hc : Continuous fun t => ((t : ℝ), γ t) := continuous_id.prodMk (gs_cont ξ hγ)
  have hcd : ∀ t, HasDerivAt (fun t => ((t : ℝ), γ t)) ((1 : ℝ), -Gs X lp r' ξ hsL hsR t (γ t)) t := fun t =>
    (hasDerivAt_id t).prodMk (hγ t)
  have dG : ∀ t, HasDerivAt (fun t => Gs X lp r' ξ hsL hsR t (γ t))
      (fderiv ℝ (fun p : ℝ × Ew => Gs X lp r' ξ hsL hsR p.1 p.2) (t, γ t)
        ((1 : ℝ), -Gs X lp r' ξ hsL hsR t (γ t))) t := fun t => by
    have := ((cG.differentiable (by norm_num)) (t, γ t)).hasFDerivAt.comp_hasDerivAt t (hcd t); exact this
  have dV : ∀ t, HasDerivAt (fun t => Vs X lp ξ hsL t (γ t))
      (fderiv ℝ (fun p : ℝ × Ew => Vs X lp ξ hsL p.1 p.2) (t, γ t)
        ((1 : ℝ), -Gs X lp r' ξ hsL hsR t (γ t))) t := fun t => by
    have := ((cV.differentiable (by norm_num)) (t, γ t)).hasFDerivAt.comp_hasDerivAt t (hcd t); exact this
  have cu : Continuous fun t => Gs X lp r' ξ hsL hsR t (γ t) := by
    have := cG.continuous.comp hc; exact this
  have dir : Continuous fun t => ((1 : ℝ), -Gs X lp r' ξ hsL hsR t (γ t)) := continuous_const.prodMk cu.neg
  have k1 : Continuous fun t => fderiv ℝ (fun p : ℝ × Ew => Gs X lp r' ξ hsL hsR p.1 p.2) (t, γ t)
      ((1 : ℝ), -Gs X lp r' ξ hsL hsR t (γ t)) :=
    by have := ((cG.continuous_fderiv (by norm_num)).comp hc).clm_apply dir; exact this
  have k2 : Continuous fun t => fderiv ℝ (fun p : ℝ × Ew => Vs X lp ξ hsL p.1 p.2) (t, γ t)
      ((1 : ℝ), -Gs X lp r' ξ hsL hsR t (γ t)) :=
    by have := ((cV.continuous_fderiv (by norm_num)).comp hc).clm_apply dir; exact this
  have co : ∀ (j : κ), Continuous fun x : Ew => x j := fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have coi : ∀ (j : ι), Continuous fun x : Ev => x j := fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  refine ⟨fun j t => ?_, fun i t => ?_, fun i t => ?_, fun j t => ?_, fun j => ?_, fun i => ?_, fun i => ?_,
    fun j => ?_⟩
  · exact (hasDerivAt_coord (dG t) j).neg
  · exact hasDerivAt_coord (dV t) i
  · exact hasDerivAt_coord (dV t) i
  · have h := (hasDerivAt_coord (hγ t) j).neg
    rw [PiLp.neg_apply, neg_neg] at h
    exact h
  · exact ((co j).comp k1).neg
  · exact (coi i).comp k2
  · exact (coi i).comp k2
  · exact (co j).comp cu

include H hlp hr1 cL cR h0 hγ in
lemma gs_w (j : κ) (t : ℝ) : (gsPath X lp r' ξ hsL hsR γ).w j t = γ t j := by
  have hc := cont_of_deriv ((gs_smooth H hlp ξ hr1 cL cR hγ).a j)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => (hasDerivAt_coord (hγ s) j).congr_deriv
      (show _ = (gsPath X lp r' ξ hsL hsR γ).a j s from rfl))
    (hc.intervalIntegrable _ _)
  show ∫ s in (0:ℝ)..t, (gsPath X lp r' ξ hsL hsR γ).a j s = _
  rw [h, h0]; simp

include H hlp hr1 cL cR h0 hγ in
/-- **The path of the flow with sources solves the BEN system with sources.** -/
theorem gs_flowSrc {T : ℝ} (hT : 0 < T) :
    FlowSrc X (fun i v => dψ v + ξ i) r' hsL hsR T (gsPath X lp r' ξ hsL hsR γ) where
  adm := (gs_smooth H hlp ξ hr1 cL cR hγ).adm hT
  dual t _ i := by
    simp_rw [gs_w H hlp ξ hr1 cL cR h0 hγ]
    show dψ (lp (∑ j, X i j * γ t j - (ξ i - hsL i t))) + ξ i = _
    rw [hlp]; ring
  grad t _ j := by
    rw [gs_w H hlp ξ hr1 cL cR h0 hγ]
    show -(∑ i, X i j * Vs X lp ξ hsL t (γ t) i + r' (γ t j) + hsR j t) =
      -(∑ i, X i j * Vs X lp ξ hsL t (γ t) i) - r' (γ t j) - hsR j t
    ring
  v12 := rfl
  ρw j t := by rw [gs_w H hlp ξ hr1 cL cR h0 hγ]; rfl

/-- The speed bound `U = ‖G(0, 0)‖ + (AsM_L + M_R)T`. -/
noncomputable def Ubd (X : ι → κ → ℝ) (lp r' : ℝ → ℝ) (ξ : ι → ℝ) (hL : ι → ℝ → ℝ) (hR : κ → ℝ → ℝ)
    (A s NL NR T : ℝ) : ℝ :=
  ‖Gs X lp r' ξ hL hR 0 0‖ + (A * s * NL + NR) * T

/-- The regularity constant with sources. -/
noncomputable def Csrc (X : ι → κ → ℝ) (lp r' : ℝ → ℝ) (ξ : ι → ℝ) (hL : ι → ℝ → ℝ) (hR : κ → ℝ → ℝ)
    (A s L NL NR T : ℝ) : ℝ :=
  let U := Ubd X lp r' ξ hL hR A s NL NR T
  T ^ 3 * (A * s * NL + NR + (A * s ^ 2 + L) * U) ^ 2 + 2 * T * (A * NL + A * s * U) ^ 2 + T * U ^ 2

include H hlp hs hX hμ hL hr hr1 cL cR hNL hNR lL lR h0 hγ in
/-- **The regularity bound with sources.** -/
theorem gs_dsq {T : ℝ} (hT : 0 < T) :
    dsq T (gsD X lp r' ξ hsL hsR γ) ≤ Csrc X lp r' ξ hsL hsR A s L NL NR T := by
  have hA := H.hA
  have hG := gs_field H hlp ξ hs hX hμ hL hr hr1 cL cR hNL hNR lL lR
  have hsm := gs_smooth H hlp ξ hr1 cL cR hγ
  set U := Ubd X lp r' ξ hsL hsR A s NL NR T
  set Mt := A * s * NL + NR
  have hMt : 0 ≤ Mt := by positivity
  have hsp : ∀ t ∈ Icc 0 T, ‖Gs X lp r' ξ hsL hsR t (γ t)‖ ≤ U := fun t ht => by
    have := na_speed hG hγ ht.1
    rw [h0] at this
    exact this.trans (by
      show _ ≤ ‖Gs X lp r' ξ hsL hsR 0 0‖ + Mt * T
      linarith [mul_le_mul_of_nonneg_left ht.2 hMt])
  have hU : 0 ≤ U := by
    have := hsp 0 ⟨le_rfl, hT.le⟩
    exact (norm_nonneg _).trans this
  have cG := Gs_contDiff (X := X) H hlp ξ hr1 cL cR
  have cV := Vs_contDiff (X := X) H hlp ξ cL
  -- `‖a'‖ ≤ M_t + (As² + L)U`
  have e1 := sum_int_sq_le hT.le (fun t => fderiv ℝ (fun p : ℝ × Ew => Gs X lp r' ξ hsL hsR p.1 p.2) (t, γ t)
      ((1 : ℝ), -Gs X lp r' ξ hsL hsR t (γ t))) (gsD X lp r' ξ hsL hsR γ).a hsm.ca
    (fun t => by rw [nsq]; simp [gsD]) (c := Mt + (A * s ^ 2 + L) * U) fun t ht => by
      refine (fderiv_prod_le hMt hG.hLw (fun t t' x => hG.lipt t t' x) (fun t x y => hG.lipx t x y)
        ((cG.differentiable (by norm_num)) _) _).trans ?_
      rw [norm_neg]
      have := mul_le_mul_of_nonneg_left (hsp t ht) hG.hLw
      linarith
  -- `‖v'‖ ≤ AM_L + AsU`
  have e2 := sum_int_sq_le hT.le (fun t => fderiv ℝ (fun p : ℝ × Ew => Vs X lp ξ hsL p.1 p.2) (t, γ t)
      ((1 : ℝ), -Gs X lp r' ξ hsL hsR t (γ t))) (gsD X lp r' ξ hsL hsR γ).v2 hsm.cv2
    (fun t => by rw [nsq]; simp [gsD]) (c := A * NL + A * s * U) fun t ht => by
      refine (fderiv_prod_le (Kt := A * NL) (Kx := A * s) (by positivity) (by positivity)
        (fun t t' x => (Vs_lipt (hsL := hsL) H hlp ξ hs hX t t' x).trans (by
          have := mul_le_mul_of_nonneg_left (lL t t') hA
          linarith))
        (fun t x y => dualV_lip _ hs hX hA (H.lip) x y)
        ((cV.differentiable (by norm_num)) _) _).trans ?_
      rw [norm_neg]
      have := mul_le_mul_of_nonneg_left (hsp t ht) (mul_nonneg hA hs)
      linarith
  have e4 := sum_int_sq_le hT.le (fun t => Gs X lp r' ξ hsL hsR t (γ t)) (gsD X lp r' ξ hsL hsR γ).ρ hsm.cρ
    (fun t => by rw [nsq]; simp [gsD]) hsp
  have e3 : ∑ i, ∫ t in (0:ℝ)..T, (gsD X lp r' ξ hsL hsR γ).v1 i t * (gsD X lp r' ξ hsL hsR γ).v1 i t ≤
      T * (A * NL + A * s * U) ^ 2 := e2
  rw [dsq]
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left e1 (sq_nonneg T)) e2) e3) e4).trans
    (le_of_eq ?_)
  simp only [Csrc]
  ring

end Src

/-- **`lem:galerkin` with sources, concrete**: for `C¹` sources, Lipschitz in time, the flow with sources exists,
solves the BEN system with sources, and every Galerkin saddle with these sources is within
`(2(L+s)²/μ² + 2)·T²C/((2K−1)(2K+1))` of it in `L²(0, T)` (and the endpoint within `(L+s)²/(2μ)·T²C/(…)`),
`C = Csrc` explicit in `‖G(0, 0)‖`, `A, s, L, M_L, M_R, T`. -/
theorem galerkin_rate_src {Kg : ℕ} {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L NL NR T : ℝ} {ψ lp r' : ℝ → ℝ}
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s)
    (hX : OpB X s) (hμ : 0 < μ) (hL : 0 < L) (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L)
    (hr1 : ContDiff ℝ 1 r') {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ} (cL : ∀ i, ContDiff ℝ 1 (hsL i))
    (cR : ∀ j, ContDiff ℝ 1 (hsR j)) (hNL : 0 ≤ NL) (hNR : 0 ≤ NR)
    (lL : ∀ t t', ‖svec hsL t - svec hsL t'‖ ≤ NL * |t - t'|)
    (lR : ∀ t t', ‖svec hsR t - svec hsR t'‖ ≤ NR * |t - t'|)
    (hT : 0 < T) (hK : 1 ≤ Kg) {gR : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)}
    (hR : RPair T gR r') {yL : ι → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)} {yR : κ → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)}
    (hcL : ∀ i, (∑ j, X i j • yR j) + gL ψ T (ξ i) (yL i) +
      bLs T (hsL i) ((cL i).continuous) = 0)
    (hcR : ∀ j, (∑ i, X i j • yL i) + gR (yR j) + bRs hT (hsR j) ((cR j).continuous) = 0) :
    ∃ z : Path ι κ, FlowSrc X (fun i v => iteratedDeriv 1 ψ v + ξ i) r' hsL hsR T z ∧
      (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub z).sq t) ≤ (2 * ((L + s) ^ 2 / μ ^ 2) + 2) *
        (T ^ 2 * Csrc X lp r' ξ hsL hsR A s L NL NR T / ((2 * Kg - 1) * (2 * Kg + 1))) ∧
      ∑ j, ((cpath T yL yR).w j T - z.w j T) ^ 2 ≤ (L + s) ^ 2 / (2 * μ) *
        (T ^ 2 * Csrc X lp r' ξ hsL hsR A s L NL NR T / ((2 * Kg - 1) * (2 * Kg + 1))) := by
  obtain ⟨γ, h0, hγ⟩ := gs_exists (H.loss hlp) hlp ξ hs hX hμ.le hL.le hr hr1 cL cR hNL hNR lL lR
  have hz := gs_flowSrc (H.loss hlp) hlp ξ hr1 cL cR h0 hγ hT
  have hd := gs_smooth (H.loss hlp) hlp ξ hr1 cL cR hγ
  obtain ⟨g1, g2⟩ := galerkin_rate_path_src (Kg := Kg) hμ hL hs hT hK hX ξ hψ hr hR
    (fun i => (cL i).continuous) (fun j => (cR j).continuous) hcL hcR hz hd
  have hDK : Dapp Kg T (gsD X lp r' ξ hsL hsR γ) ≤
      T ^ 2 * Csrc X lp r' ξ hsL hsR A s L NL NR T / ((2 * Kg - 1) * (2 * Kg + 1)) := by
    have hk : (1 : ℝ) ≤ Kg := by exact_mod_cast hK
    have hden : 0 < ((2 * Kg - 1) * (2 * Kg + 1) : ℝ) := by nlinarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (gs_dsq (H.loss hlp) hlp ξ hs hX hμ.le hL.le hr hr1 cL cR hNL hNR lL lR h0 hγ hT) (sq_nonneg T)) hden.le
  exact ⟨_, hz, g1.trans (mul_le_mul_of_nonneg_left hDK (by positivity)),
    g2.trans (mul_le_mul_of_nonneg_left hDK (by positivity))⟩

end FrozenCGMT.BENRow
