/-
**`lem:galerkin` with sources, with constants in the `H¹` seminorm of the sources.**

`BEN/GradFlowSrc` bounds the regularity of the flow with sources through global Lipschitz constants of the sources. Here the
bound uses only `C¹` regularity and `∫₀ᵀ‖h'‖²`:
* `Gs_sub_le`, `Gs_time`, `Vs_time`: `‖∂_tG(t, x)‖ ≤ m(t) = As‖h^L'(t)‖ + ‖h^R'(t)‖`, `‖∂_tv(t, x)‖ ≤ A‖h^L'(t)‖`;
* `gs_speed_int`: `‖G(t, w(t))‖ ≤ U = ‖G(0, 0)‖ + ∫₀ᵀ m` on `[0, T]` (`na_speed_int`);
* `gs_dsq_h1`: `D-norm ≤ C₁ = T²∫₀ᵀ(2m² + 2((As² + L)U)²) + 2∫₀ᵀ(2A²‖h^L'‖² + 2(AsU)²) + TU²`;
* **`galerkin_rate_h1`**: for every solution `w` of the flow with sources from `0`, every Galerkin saddle with these sources is
  within `(2(L+s)²/μ² + 2)·T²C₁/((2K−1)(2K+1))` of its path in `L²(0, T)`.
No Lipschitz-in-time hypothesis is used. (For existence, `gs_exists` needs it, but every `C¹` source on `[0, T]` extends to a
globally Lipschitz `C¹` source, and only its values on `[0, T]` enter.)
-/
import FrozenCGMT.BEN.GradFlowSrc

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

/-- The derivative of a `C¹` source vector. -/
lemma svec_hasDerivAt {τ : Type*} [Fintype τ] {h : τ → ℝ → ℝ} (c : ∀ i, ContDiff ℝ 1 (h i)) (t : ℝ) :
    HasDerivAt (svec h) (svec (fun i => deriv (h i)) t) t := by
  have hp : HasDerivAt (fun τ i => h i τ) (fun i => deriv (h i) t) t :=
    hasDerivAt_pi.2 fun i => ((c i).differentiable (by norm_num) t).hasDerivAt
  have := (EuclideanSpace.equiv τ ℝ).symm.hasFDerivAt.comp_hasDerivAt t hp
  exact this

lemma svec_continuous {τ : Type*} [Fintype τ] {h : τ → ℝ → ℝ} (c : ∀ i, Continuous (h i)) :
    Continuous (svec h) := by
  have := (EuclideanSpace.equiv τ ℝ).symm.continuous.comp (continuous_pi c)
  exact this

/-- `∫₀ᵀ` of a pointwise bound. -/
lemma sum_int_sq_le' {τ : Type*} [Fintype τ] {T : ℝ} (hT : 0 ≤ T) (x : ℝ → EuclideanSpace ℝ τ)
    (f : τ → ℝ → ℝ) (hf : ∀ j, Continuous (f j)) (he : ∀ t, ∑ j, f j t ^ 2 = ‖x t‖ ^ 2) {b : ℝ → ℝ}
    (hb : Continuous b) (hxb : ∀ t ∈ Icc 0 T, ‖x t‖ ^ 2 ≤ b t) :
    ∑ j, ∫ t in (0:ℝ)..T, f j t * f j t ≤ ∫ t in (0:ℝ)..T, b t := by
  have hi : ∀ j, IntervalIntegrable (fun t => f j t * f j t) volume 0 T := fun j =>
    ((hf j).mul (hf j)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum fun j _ => hi j]
  refine intervalIntegral.integral_mono_on hT
    ((continuous_finsetSum _ fun j _ => (hf j).mul (hf j)).intervalIntegrable _ _)
    (hb.intervalIntegrable _ _) fun t ht => ?_
  have e : ∑ j, f j t * f j t = ‖x t‖ ^ 2 := by rw [← he t]; exact Finset.sum_congr rfl fun j _ => (sq _).symm
  rw [e]; exact hxb t ht

/-- The time-derivative bound `m(t) = As‖h^L'(t)‖ + ‖h^R'(t)‖`. -/
noncomputable def mfun (hL : ι → ℝ → ℝ) (hR : κ → ℝ → ℝ) (A s : ℝ) (t : ℝ) : ℝ :=
  s * A * ‖svec (fun i => deriv (hL i)) t‖ + ‖svec (fun j => deriv (hR j)) t‖

section H1

variable {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L : ℝ} {dψ lp r' : ℝ → ℝ} (H : DLossHyp lp A)
  (hlp : ∀ u, dψ (lp u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s) (hX : OpB X s)
  (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r')
  {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ} (cL : ∀ i, ContDiff ℝ 1 (hsL i)) (cR : ∀ j, ContDiff ℝ 1 (hsR j))

lemma mfun_continuous (cL : ∀ i, ContDiff ℝ 1 (hsL i)) (cR : ∀ j, ContDiff ℝ 1 (hsR j)) :
    Continuous (mfun hsL hsR A s) :=
  (continuous_const.mul (svec_continuous fun i => (cL i).continuous_deriv (by norm_num)).norm).add
    (svec_continuous fun j => (cR j).continuous_deriv (by norm_num)).norm

include H hlp hs hX in
/-- `‖G(t, x) − G(t', x)‖ ≤ As‖h^L(t) − h^L(t')‖ + ‖h^R(t) − h^R(t')‖`. -/
lemma Gs_sub_le (t t' : ℝ) (x : Ew) : ‖Gs X lp r' ξ hsL hsR t x - Gs X lp r' ξ hsL hsR t' x‖ ≤
    s * A * ‖svec hsL t - svec hsL t'‖ + ‖svec hsR t - svec hsR t'‖ := by
  have e : Gs X lp r' ξ hsL hsR t x - Gs X lp r' ξ hsL hsR t' x =
      (WithLp.toLp 2 (fun j => ∑ i, X i j * (Vs X lp ξ hsL t x - Vs X lp ξ hsL t' x) i) : Ew) +
        (svec hsR t - svec hsR t') := by
    ext j
    simp only [Gs, svec, Vs, gradF, PiLp.add_apply, PiLp.sub_apply, PiLp.toLp_apply, mul_sub,
      Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := (XTu_le hs hX _).trans (mul_le_mul_of_nonneg_left (Vs_lipt (hsL := hsL) H hlp ξ hs hX t t' x) hs)
  linarith [show s * (A * ‖svec hsL t - svec hsL t'‖) = s * A * ‖svec hsL t - svec hsL t'‖ by ring]

include H hlp hs hX hL hr in
lemma Gs_lipx (t : ℝ) (x y : Ew) : ‖Gs X lp r' ξ hsL hsR t x - Gs X lp r' ξ hsL hsR t y‖ ≤
    (A * s ^ 2 + L) * ‖x - y‖ := by
  have e : Gs X lp r' ξ hsL hsR t x - Gs X lp r' ξ hsL hsR t y =
      gradF X lp r' (xiT ξ hsL t) x - gradF X lp r' (xiT ξ hsL t) y := by simp only [Gs]; abel
  rw [e]; exact gradF_lip _ hs hX H.hA hL (H.lip) hr x y

include H hlp hμ hr in
lemma Gs_mono (t : ℝ) (x y : Ew) :
    0 ≤ ⟪Gs X lp r' ξ hsL hsR t x - Gs X lp r' ξ hsL hsR t y, x - y⟫ := by
  have e : Gs X lp r' ξ hsL hsR t x - Gs X lp r' ξ hsL hsR t y =
      gradF X lp r' (xiT ξ hsL t) x - gradF X lp r' (xiT ξ hsL t) y := by simp only [Gs]; abel
  rw [e]; exact gradF_mono (X := X) _ hμ (H.mono) hr x y

include H hlp hs hX hr1 cL cR in
/-- **The time derivative of the field**: `‖∂_tG(t, x)‖ ≤ m(t)`. -/
lemma Gs_time (t : ℝ) (x : Ew) :
    ‖fderiv ℝ (fun p : ℝ × Ew => Gs X lp r' ξ hsL hsR p.1 p.2) (t, x) ((1 : ℝ), (0 : Ew))‖ ≤
      mfun hsL hsR A s t := by
  have cG := Gs_contDiff (X := X) H hlp ξ hr1 cL cR
  have hc : HasDerivAt (fun σ : ℝ => ((σ : ℝ), x)) ((1 : ℝ), (0 : Ew)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hd : HasDerivAt (fun σ => Gs X lp r' ξ hsL hsR σ x)
      (fderiv ℝ (fun p : ℝ × Ew => Gs X lp r' ξ hsL hsR p.1 p.2) (t, x) ((1 : ℝ), (0 : Ew))) t := by
    have := ((cG.differentiable (by norm_num)) (t, x)).hasFDerivAt.comp_hasDerivAt t hc; exact this
  exact norm_deriv_le_dom hd (svec_hasDerivAt cL t) (svec_hasDerivAt cR t) (mul_nonneg hs H.hA)
    fun σ => Gs_sub_le H hlp ξ hs hX σ t x

include H hlp hs hX cL in
/-- `‖∂_tv(t, x)‖ ≤ A‖h^L'(t)‖`. -/
lemma Vs_time (t : ℝ) (x : Ew) :
    ‖fderiv ℝ (fun p : ℝ × Ew => Vs X lp ξ hsL p.1 p.2) (t, x) ((1 : ℝ), (0 : Ew))‖ ≤
      A * ‖svec (fun i => deriv (hsL i)) t‖ := by
  have cV := Vs_contDiff (X := X) H hlp ξ cL
  have hc : HasDerivAt (fun σ : ℝ => ((σ : ℝ), x)) ((1 : ℝ), (0 : Ew)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hd : HasDerivAt (fun σ => Vs X lp ξ hsL σ x)
      (fderiv ℝ (fun p : ℝ × Ew => Vs X lp ξ hsL p.1 p.2) (t, x) ((1 : ℝ), (0 : Ew))) t := by
    have := ((cV.differentiable (by norm_num)) (t, x)).hasFDerivAt.comp_hasDerivAt t hc; exact this
  have := norm_deriv_le_dom hd (svec_hasDerivAt cL t) (hasDerivAt_const t (0 : ℝ)) H.hA
    fun σ => by
      have := Vs_lipt (hsL := hsL) H hlp ξ hs hX σ t x
      simpa using this
  simpa using this

/-- The speed bound `U = ‖G(0, 0)‖ + ∫₀ᵀ m`. -/
noncomputable def Uh1 (X : ι → κ → ℝ) (lp r' : ℝ → ℝ) (ξ : ι → ℝ) (hL : ι → ℝ → ℝ) (hR : κ → ℝ → ℝ)
    (A s T : ℝ) : ℝ :=
  ‖Gs X lp r' ξ hL hR 0 0‖ + ∫ t in (0:ℝ)..T, mfun hL hR A s t

/-- The regularity constant, in the `H¹` seminorm of the sources. -/
noncomputable def C1src (X : ι → κ → ℝ) (lp r' : ℝ → ℝ) (ξ : ι → ℝ) (hL : ι → ℝ → ℝ) (hR : κ → ℝ → ℝ)
    (A s L T : ℝ) : ℝ :=
  let U := Uh1 X lp r' ξ hL hR A s T
  T ^ 2 * (∫ t in (0:ℝ)..T, 2 * mfun hL hR A s t ^ 2 + 2 * ((A * s ^ 2 + L) * U) ^ 2) +
    2 * (∫ t in (0:ℝ)..T, 2 * A ^ 2 * ‖svec (fun i => deriv (hL i)) t‖ ^ 2 + 2 * (A * s * U) ^ 2) + T * U ^ 2

variable {γ : ℝ → EuclideanSpace ℝ κ} (h0 : γ 0 = 0) (hγ : ∀ t, HasDerivAt γ (-Gs X lp r' ξ hsL hsR t (γ t)) t)

include H hlp hs hX hμ hr hr1 cL cR h0 hγ in
/-- **The speed bound with `C¹` sources.** -/
theorem gs_speed_int {T t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖Gs X lp r' ξ hsL hsR t (γ t)‖ ≤ Uh1 X lp r' ξ hsL hsR A s T := by
  have hmc := mfun_continuous (A := A) (s := s) cL cR
  have h := na_speed_int (Gs_contDiff (X := X) H hlp ξ hr1 cL cR) (Gs_mono H hlp ξ hμ hr) hγ hmc
    (fun σ => Gs_time H hlp ξ hs hX hr1 cL cR σ (γ σ)) ht.1
  rw [h0] at h
  refine h.trans (add_le_add le_rfl ?_)
  refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_ (hmc.intervalIntegrable _ _)
  exact Filter.Eventually.of_forall fun σ => (norm_nonneg _).trans (Gs_time H hlp ξ hs hX hr1 cL cR σ 0)

include H hlp hs hX hμ hL hr hr1 cL cR h0 hγ in
/-- **The regularity bound with `C¹` sources, in their `H¹` seminorm.** -/
theorem gs_dsq_h1 {T : ℝ} (hT : 0 < T) :
    dsq T (gsD X lp r' ξ hsL hsR γ) ≤ C1src X lp r' ξ hsL hsR A s L T := by
  have hA := H.hA
  have hsm := gs_smooth H hlp ξ hr1 cL cR hγ
  set U := Uh1 X lp r' ξ hsL hsR A s T
  have hsp : ∀ t ∈ Icc 0 T, ‖Gs X lp r' ξ hsL hsR t (γ t)‖ ≤ U := fun t ht =>
    gs_speed_int H hlp ξ hs hX hμ hr hr1 cL cR h0 hγ ht
  have hU : 0 ≤ U := (norm_nonneg _).trans (hsp 0 ⟨le_rfl, hT.le⟩)
  have cG := Gs_contDiff (X := X) H hlp ξ hr1 cL cR
  have cV := Vs_contDiff (X := X) H hlp ξ cL
  have hmc := mfun_continuous (A := A) (s := s) cL cR
  have cdL : Continuous fun t => ‖svec (fun i => deriv (hsL i)) t‖ :=
    (svec_continuous fun i => (cL i).continuous_deriv (by norm_num)).norm
  have sq2 : ∀ a b x : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ x → x ≤ a + b → x ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b x ha hb hx h => by
    nlinarith [sq_nonneg (a - b)]
  have hLw : 0 ≤ A * s ^ 2 + L := by positivity
  have e1 := sum_int_sq_le' hT.le (fun t => fderiv ℝ (fun p : ℝ × Ew => Gs X lp r' ξ hsL hsR p.1 p.2) (t, γ t)
      ((1 : ℝ), -Gs X lp r' ξ hsL hsR t (γ t))) (gsD X lp r' ξ hsL hsR γ).a hsm.ca
    (fun t => by rw [nsq]; simp [gsD])
    (b := fun t => 2 * mfun hsL hsR A s t ^ 2 + 2 * ((A * s ^ 2 + L) * U) ^ 2)
    ((continuous_const.mul (hmc.pow 2)).add continuous_const) fun t ht => by
      have h1 := fderiv_prod_le' hLw (fun t x y => Gs_lipx H hlp ξ hs hX hL hr t x y)
        ((cG.differentiable (by norm_num)) (t, γ t)) (-Gs X lp r' ξ hsL hsR t (γ t))
      rw [norm_neg] at h1
      have h2 := Gs_time H hlp ξ hs hX hr1 cL cR t (γ t)
      have h3 := mul_le_mul_of_nonneg_left (hsp t ht) hLw
      exact sq2 (mfun hsL hsR A s t) ((A * s ^ 2 + L) * U) _ ((norm_nonneg _).trans h2) (by positivity)
        (norm_nonneg _) (by linarith)
  have e2 := sum_int_sq_le' hT.le (fun t => fderiv ℝ (fun p : ℝ × Ew => Vs X lp ξ hsL p.1 p.2) (t, γ t)
      ((1 : ℝ), -Gs X lp r' ξ hsL hsR t (γ t))) (gsD X lp r' ξ hsL hsR γ).v2 hsm.cv2
    (fun t => by rw [nsq]; simp [gsD])
    (b := fun t => 2 * A ^ 2 * ‖svec (fun i => deriv (hsL i)) t‖ ^ 2 + 2 * (A * s * U) ^ 2)
    ((continuous_const.mul (cdL.pow 2)).add continuous_const) fun t ht => by
      have h1 := fderiv_prod_le' (mul_nonneg hA hs) (fun t x y => dualV_lip _ hs hX hA (H.lip) x y)
        ((cV.differentiable (by norm_num)) (t, γ t)) (-Gs X lp r' ξ hsL hsR t (γ t))
      rw [norm_neg] at h1
      have h2 := Vs_time H hlp ξ hs hX cL t (γ t)
      have h3 := mul_le_mul_of_nonneg_left (hsp t ht) (mul_nonneg hA hs)
      have := sq2 (A * ‖svec (fun i => deriv (hsL i)) t‖) (A * s * U)
        ‖fderiv ℝ (fun p : ℝ × Ew => Vs X lp ξ hsL p.1 p.2) (t, γ t) ((1 : ℝ), -Gs X lp r' ξ hsL hsR t (γ t))‖
        (mul_nonneg hA (norm_nonneg _)) (by positivity) (norm_nonneg _) (by linarith)
      linarith [show 2 * (A * ‖svec (fun i => deriv (hsL i)) t‖) ^ 2 =
        2 * A ^ 2 * ‖svec (fun i => deriv (hsL i)) t‖ ^ 2 by ring]
  have e4 := sum_int_sq_le hT.le (fun t => Gs X lp r' ξ hsL hsR t (γ t)) (gsD X lp r' ξ hsL hsR γ).ρ hsm.cρ
    (fun t => by rw [nsq]; simp [gsD]) hsp
  have e3 : ∑ i, ∫ t in (0:ℝ)..T, (gsD X lp r' ξ hsL hsR γ).v1 i t * (gsD X lp r' ξ hsL hsR γ).v1 i t ≤
      ∫ t in (0:ℝ)..T, 2 * A ^ 2 * ‖svec (fun i => deriv (hsL i)) t‖ ^ 2 + 2 * (A * s * U) ^ 2 := e2
  rw [dsq]
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left e1 (sq_nonneg T)) e2) e3) e4).trans
    (le_of_eq ?_)
  simp only [C1src]
  ring

end H1

/-- **`lem:galerkin` with `C¹` sources, constants in their `H¹` seminorm**: for every solution `w` of the flow with sources
from `0` (`w' = −Xᵀℓ'(Xw − ξ + h^L) − r'(w) − h^R`), its path solves the BEN system with sources, and every Galerkin
saddle with these sources is within `(2(L+s)²/μ² + 2)·T²C₁/((2K−1)(2K+1))` of it in `L²(0, T)` (and the endpoint within
`(L+s)²/(2μ)·T²C₁/(…)`), with `C₁ = C1src` depending on the sources only through `∫₀ᵀ‖h^L'‖²`, `∫₀ᵀ‖h^R'‖²` and
`h^R(0)`, `h^L(0)` (via `‖G(0, 0)‖`). -/
theorem galerkin_rate_h1 {Kg : ℕ} {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L T : ℝ} {ψ lp r' : ℝ → ℝ}
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s)
    (hX : OpB X s) (hμ : 0 < μ) (hL : 0 < L) (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L)
    (hr1 : ContDiff ℝ 1 r') {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ} (cL : ∀ i, ContDiff ℝ 1 (hsL i))
    (cR : ∀ j, ContDiff ℝ 1 (hsR j)) (hT : 0 < T) (hK : 1 ≤ Kg)
    {gR : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)}
    (hR : RPair T gR r') {yL : ι → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)} {yR : κ → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)}
    (hcL : ∀ i, (∑ j, X i j • yR j) + gL ψ T (ξ i) (yL i) + bLs T (hsL i) ((cL i).continuous) = 0)
    (hcR : ∀ j, (∑ i, X i j • yL i) + gR (yR j) + bRs hT (hsR j) ((cR j).continuous) = 0)
    {γ : ℝ → EuclideanSpace ℝ κ} (h0 : γ 0 = 0) (hγ : ∀ t, HasDerivAt γ (-Gs X lp r' ξ hsL hsR t (γ t)) t) :
    FlowSrc X (fun i v => iteratedDeriv 1 ψ v + ξ i) r' hsL hsR T (gsPath X lp r' ξ hsL hsR γ) ∧
      (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPath X lp r' ξ hsL hsR γ)).sq t) ≤
        (2 * ((L + s) ^ 2 / μ ^ 2) + 2) *
          (T ^ 2 * C1src X lp r' ξ hsL hsR A s L T / ((2 * Kg - 1) * (2 * Kg + 1))) ∧
      ∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2 ≤ (L + s) ^ 2 / (2 * μ) *
        (T ^ 2 * C1src X lp r' ξ hsL hsR A s L T / ((2 * Kg - 1) * (2 * Kg + 1))) := by
  have hz := gs_flowSrc (H.loss hlp) hlp ξ hr1 cL cR h0 hγ hT
  have hd := gs_smooth (H.loss hlp) hlp ξ hr1 cL cR hγ
  obtain ⟨g1, g2⟩ := galerkin_rate_path_src (Kg := Kg) hμ hL hs hT hK hX ξ hψ hr hR
    (fun i => (cL i).continuous) (fun j => (cR j).continuous) hcL hcR hz hd
  have hDK : Dapp Kg T (gsD X lp r' ξ hsL hsR γ) ≤
      T ^ 2 * C1src X lp r' ξ hsL hsR A s L T / ((2 * Kg - 1) * (2 * Kg + 1)) := by
    have hk : (1 : ℝ) ≤ Kg := by exact_mod_cast hK
    have hden : 0 < ((2 * Kg - 1) * (2 * Kg + 1) : ℝ) := by nlinarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (gs_dsq_h1 (H.loss hlp) hlp ξ hs hX hμ.le hL.le hr hr1 cL cR h0 hγ hT) (sq_nonneg T)) hden.le
  have hw : ∀ j, (gsPath X lp r' ξ hsL hsR γ).w j T = γ T j := fun j => gs_w (H.loss hlp) hlp ξ hr1 cL cR h0 hγ j T
  simp only [hw] at g2
  exact ⟨hz, g1.trans (mul_le_mul_of_nonneg_left hDK (by positivity)),
    g2.trans (mul_le_mul_of_nonneg_left hDK (by positivity))⟩

end FrozenCGMT.BENRow
