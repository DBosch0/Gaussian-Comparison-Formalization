/-
Paper II, `prop:rsb`, Steps 0 and 2: the Gaussian interpolation.

The Gaussian parts are linear images of one standard Gaussian vector `g` on `ℝ^{N+1}`: `Z = A g`, `Ψ_Q = B g`, with
`ABᵀ = 0` (independence of `Z` and `Ψ_Q`). So `H_t = √t Z + √(1−t) Ψ_Q + f = C_t g + f` with `C_t = √t A + √(1−t) B`,
and the covariance difference of `lem:cov` is `D = AAᵀ − BBᵀ`. The landscape `f` is fixed (the paper conditions on `f`).

* Bounds and regularity of the weights: `wt_nonneg`, `wt_le_one`, `abs_dw_le`, `contDiff_wt`, `norm_DFnest_le`,
  `Fnest_lipschitz` (`|F(H) − F(H')| ≤ ‖H − H'‖_∞`).
* `ibp_cross`: `E[(Ag)_x G(Cg + f)] = Σ_y (ACᵀ)_{xy} E[∂_yG(Cg + f)]` for bounded `C¹` `G` with bounded partials.
* **`prop_rsb`**: `t ↦ E F(H_t)` is continuous on `[0,1]` and, on `(0,1)`,
  `d/dt E F(H_t) = ½ E Σ_{x,y} D(x,y) ∂w(x)/∂H(y) = (β/2) E(⟨D(x¹,x¹)⟩ − (1+m)⟨D⟩_same + m⟨D(x¹,x²)⟩)`.
* **`prop_rsb_shell`**: if `D = nΠ − c` with `Π = 0` for pairs sharing `R`, the derivative is `(βnm/2) E⟨Π⟩_t`.
-/
import FrozenCGMT.Static.Rsb
import FrozenCGMT.Gaussian.Correlated

open Finset Real MeasureTheory Matrix
open FrozenCGMT.Gauss

set_option linter.unusedSectionVars false

noncomputable section

namespace FrozenCGMT.Static

variable {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL]
  [Nonempty IR]

section Weights

variable (β m : ℝ) (H : IL × IR → ℝ)

lemma om_le_one (R : IR) (L : IL) : om β H R L ≤ 1 := by
  rw [← om_sum β H R]; exact single_le_sum (fun L' _ => (om_pos β H R L').le) (mem_univ L)

lemma pw_le_one (R : IR) : pw β m H R ≤ 1 := by
  rw [← pw_sum β m H]; exact single_le_sum (fun R' _ => (pw_pos β m H R').le) (mem_univ R)

lemma wt_nonneg (x : IL × IR) : 0 ≤ wt β m H x := mul_nonneg (pw_pos β m H _).le (om_pos β H _ _).le

lemma wt_le_one (x : IL × IR) : wt β m H x ≤ 1 := by
  rw [wt]; exact mul_le_one₀ (pw_le_one β m H _) (om_pos β H _ _).le (om_le_one β H _ _)

lemma abs_ind_le {α : Type*} [DecidableEq α] (a b : α) : |ind a b| ≤ 1 := by
  unfold ind; split_ifs <;> simp

lemma abs_ind_sub_le {α : Type*} [DecidableEq α] (a b : α) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    |ind a b - u| ≤ 1 := by
  unfold ind; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma prod4_le {a b c d K : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hK : 0 ≤ K) : a * (K * b * c * d) ≤ K := by
  have h1 : a * b ≤ 1 := by nlinarith
  have h2 : a * b * c ≤ 1 := by nlinarith [mul_nonneg ha0 hb0]
  have h3 : a * b * c * d ≤ 1 := by nlinarith [mul_nonneg (mul_nonneg ha0 hb0) hc0]
  nlinarith

/-- `|∂w(x)/∂H(y)| ≤ |β|(1 + |m|)`. -/
lemma abs_dw_le (x y : IL × IR) : |dw β m H x y| ≤ |β| * (1 + |m|) := by
  have h1 : |om β H x.2 x.1 * (-m * β * om β H y.2 y.1 * (ind x.2 y.2 - pw β m H y.2) * pw β m H x.2)|
      ≤ |m| * |β| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (om_pos β H x.2 x.1).le,
      abs_of_nonneg (om_pos β H y.2 y.1).le, abs_of_nonneg (pw_pos β m H x.2).le]
    exact prod4_le (om_pos β H _ _).le (om_le_one β H _ _) (om_pos β H _ _).le (om_le_one β H _ _)
      (abs_nonneg _) (abs_ind_sub_le x.2 y.2 (pw_pos β m H y.2).le (pw_le_one β m H _))
      (pw_pos β m H _).le (pw_le_one β m H _) (by positivity)
  have h2 : |pw β m H x.2 * (β * ind x.2 y.2 * (ind x.1 y.1 - om β H x.2 y.1) * om β H x.2 x.1)| ≤ |β| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pw_pos β m H x.2).le,
      abs_of_nonneg (om_pos β H x.2 x.1).le]
    exact prod4_le (pw_pos β m H _).le (pw_le_one β m H _) (abs_nonneg _) (abs_ind_le _ _)
      (abs_nonneg _) (abs_ind_sub_le x.1 y.1 (om_pos β H x.2 y.1).le (om_le_one β H _ _))
      (om_pos β H _ _).le (om_le_one β H _ _) (abs_nonneg _)
  rw [dw]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ |m| * |β| + |β| := add_le_add h1 h2
    _ = _ := by ring

end Weights

section Regularity

local notation "proj" => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : IL × IR => ℝ)

lemma contDiff_lz (β : ℝ) (R : IR) : ContDiff ℝ 1 fun H : IL × IR → ℝ => lz β H R :=
  (ContDiff.sum fun L _ => (contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : IL × IR => ℝ) (L, R)).contDiff).exp).log
    fun H => (zsum_pos β H R).ne'

lemma contDiff_om (β : ℝ) (R : IR) (L : IL) : ContDiff ℝ 1 fun H : IL × IR → ℝ => om β H R L :=
  ((contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : IL × IR => ℝ) (L, R)).contDiff).sub (contDiff_lz β R)).exp

lemma contDiff_lo (β m : ℝ) : ContDiff ℝ 1 fun H : IL × IR → ℝ => lo β m H :=
  (ContDiff.sum fun R _ => (contDiff_const.mul (contDiff_lz β R)).exp).log fun H => (osum_pos β m H).ne'

lemma contDiff_pw (β m : ℝ) (R : IR) : ContDiff ℝ 1 fun H : IL × IR → ℝ => pw β m H R :=
  ((contDiff_const.mul (contDiff_lz β R)).sub (contDiff_lo β m)).exp

/-- The weights are smooth in the landscape. -/
theorem contDiff_wt (β m : ℝ) (x : IL × IR) : ContDiff ℝ 1 fun H : IL × IR → ℝ => wt β m H x :=
  (contDiff_pw β m x.2).mul (contDiff_om β x.2 x.1)

lemma fderiv_wt_single (β m : ℝ) (H : IL × IR → ℝ) (x y : IL × IR) :
    fderiv ℝ (fun H : IL × IR → ℝ => wt β m H x) H (Pi.single y 1) = dw β m H x y := by
  rw [(hasFDerivAt_wt β m H x).fderiv, Dwt_single]

/-- `‖DF‖ ≤ 1` for the sup norm: `DF = Σ_y w(y) e_yᵀ` with `w ≥ 0`, `Σ w = 1`. -/
lemma norm_DFnest_le (β m : ℝ) (H : IL × IR → ℝ) : ‖∑ y, wt β m H y • proj y‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  calc ‖∑ y, wt β m H y * v y‖ ≤ ∑ y, wt β m H y * ‖v‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
        rw [norm_mul, Real.norm_of_nonneg (wt_nonneg β m H y)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v y) (wt_nonneg β m H y)
    _ = ‖v‖ := by rw [← sum_mul, wt_sum, one_mul]

lemma DF_apply (β m : ℝ) (H v : IL × IR → ℝ) : (∑ y, wt β m H y • proj y) v = ∑ y, wt β m H y * v y := by
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- `F` is `1`-Lipschitz for the sup norm. -/
theorem Fnest_lipschitz {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) (H H' : IL × IR → ℝ) :
    |Fnest β m H' - Fnest β m H| ≤ ‖H' - H‖ := by
  have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := Set.univ) (C := 1)
    (f := fun H => Fnest β m H) (f' := fun H => ∑ y, wt β m H y • proj y)
    (fun H _ => (hasFDerivAt_Fnest β m H hβ hm).hasFDerivWithinAt) (fun H _ => norm_DFnest_le β m H)
    convex_univ (Set.mem_univ H) (Set.mem_univ H')
  simpa [Real.norm_eq_abs] using this

end Regularity

section IBP

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix as a continuous linear map (general row index). -/
abbrev Lmat' (A : Matrix ι (Fin N) ℝ) : (Fin N → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)

lemma Lmat'_apply (A : Matrix ι (Fin N) ℝ) (x : Fin N → ℝ) : Lmat' A x = A *ᵥ x := rfl

/-- `‖Ag‖_∞ ≤ (Σ |A_xc|) ‖g‖`. -/
lemma norm_mulVec_le (A : Matrix ι (Fin N) ℝ) (g : Fin N → ℝ) :
    ‖A *ᵥ g‖ ≤ (∑ x, ∑ c, |A x c|) * ‖g‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
  rw [Real.norm_eq_abs, mulVec, dotProduct, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ c, |A x c * g c| ≤ ∑ c, |A x c| * ‖g‖ := sum_le_sum fun c _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm g c) (abs_nonneg _)
    _ ≤ ∑ x', ∑ c, |A x' c| * ‖g‖ :=
        single_le_sum (f := fun x' => ∑ c, |A x' c| * ‖g‖)
          (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ x)
    _ = _ := by simp only [sum_mul]

/-- **Cross Gaussian integration by parts**: for `g` standard Gaussian and `G` bounded and `C¹` with bounded
partial derivatives, `E[(Ag)_x G(Cg + f)] = Σ_y (ACᵀ)_{xy} E[∂_yG(Cg + f)]`. -/
theorem ibp_cross (A C : Matrix ι (Fin (N + 1)) ℝ) (f : ι → ℝ) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ 1 G)
    {K0 K1 : ℝ} (hG0 : ∀ H, |G H| ≤ K0) (hG1 : ∀ H y, |fderiv ℝ G H (Pi.single y 1)| ≤ K1) (x : ι) :
    ∫ g, (A *ᵥ g) x * G (C *ᵥ g + f) ∂(gaussPi (N + 1)) =
      ∑ y, (A * Cᵀ) x y * ∫ g, fderiv ℝ G (C *ᵥ g + f) (Pi.single y 1) ∂(gaussPi (N + 1)) := by
  set Fg : (Fin (N + 1) → ℝ) → ℝ := fun g => G (C *ᵥ g + f)
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hlin : ∀ g, HasFDerivAt (fun g : Fin (N + 1) → ℝ => C *ᵥ g + f) (Lmat' C) g := fun g => by
    simpa using ((Lmat' C).hasFDerivAt (x := g)).add_const f
  have hFd : ∀ g, HasFDerivAt Fg ((fderiv ℝ G (C *ᵥ g + f)).comp (Lmat' C)) g := fun g =>
    (hGd _).hasFDerivAt.comp g (hlin g)
  have hpd : ∀ c g, pd Fg c g = ∑ y, C y c * fderiv ℝ G (C *ᵥ g + f) (Pi.single y 1) := fun c g => by
    have hv : Lmat' C (Pi.single c 1) = ∑ y, C y c • (Pi.single y 1 : ι → ℝ) := by
      ext z; simp [Lmat'_apply, mulVec_single_one, Finset.sum_apply, Pi.single_apply]
    rw [pd, (hFd g).fderiv, ContinuousLinearMap.comp_apply, hv, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hFc : ContDiff ℝ 1 Fg := hG.comp ((Lmat' C).contDiff.add contDiff_const)
  have hG1c : ∀ y, Continuous fun H => fderiv ℝ G H (Pi.single y 1) := fun y =>
    (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcont : Continuous fun g : Fin (N + 1) → ℝ => C *ᵥ g + f := (Lmat' C).continuous.add continuous_const
  have pg0 : PolyGrowth Fg := ⟨K0, 0, fun g => by simpa using hG0 _⟩
  have pg1 : ∀ c, PolyGrowth (pd Fg c) := fun c => ⟨∑ y, |C y c| * K1, 0, fun g => by
    rw [hpd, pow_zero, mul_one]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hG1 _ _) (abs_nonneg _)⟩
  have hc : ∀ c, ∫ g, g c * Fg g ∂(gaussPi (N + 1)) =
      ∑ y, C y c * ∫ g, fderiv ℝ G (C *ᵥ g + f) (Pi.single y 1) ∂(gaussPi (N + 1)) := fun c => by
    rw [gaussian_ibp c hFc pg0 (pg1 c)]
    simp_rw [hpd]
    rw [integral_finsetSum _ fun y _ => ?_]
    · simp only [integral_const_mul]
    · refine Integrable.const_mul ?_ _
      refine Integrable.of_bound ((hG1c y).comp hcont).aestronglyMeasurable K1
        (Filter.Eventually.of_forall fun g => ?_)
      rw [Real.norm_eq_abs]; exact hG1 _ _
  have ic : ∀ c, Integrable (fun g : Fin (N + 1) → ℝ => g c * Fg g) (gaussPi (N + 1)) := fun c =>
    (pg0.mul_coord c).integrable ((continuous_apply c).mul (hFc.continuous)).aestronglyMeasurable
  calc ∫ g, (A *ᵥ g) x * G (C *ᵥ g + f) ∂(gaussPi (N + 1))
      = ∫ g, ∑ c, A x c * (g c * Fg g) ∂(gaussPi (N + 1)) := by
        congr 1; funext g; simp only [mulVec, dotProduct, sum_mul, Fg]
        exact sum_congr rfl fun c _ => by ring
    _ = ∑ c, A x c * ∑ y, C y c * ∫ g, fderiv ℝ G (C *ᵥ g + f) (Pi.single y 1) ∂(gaussPi (N + 1)) := by
        rw [integral_finsetSum _ fun c _ => (ic c).const_mul _]
        simp only [integral_const_mul, hc]
    _ = _ := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [Matrix.mul_apply, sum_mul]
        exact sum_congr rfl fun c _ => by rw [transpose_apply]; ring

end IBP

section Interp

variable {N : ℕ} (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (f : IL × IR → ℝ)

local notation "γ" => gaussPi (N + 1)

/-- The interpolating landscape `H_t = √t Z + √(1−t) Ψ_Q + f` with `Z = Ag`, `Ψ_Q = Bg`. -/
def Ht (t : ℝ) (g : Fin (N + 1) → ℝ) : IL × IR → ℝ := √t • (A *ᵥ g) + √(1 - t) • (B *ᵥ g) + f

/-- Its time derivative `(2√t)⁻¹ Z − (2√(1−t))⁻¹ Ψ_Q`. -/
def dHt (t : ℝ) (g : Fin (N + 1) → ℝ) : IL × IR → ℝ :=
  (1 / (2 * √t)) • (A *ᵥ g) + (-(1 / (2 * √(1 - t)))) • (B *ᵥ g)

lemma Ht_eq (t : ℝ) (g : Fin (N + 1) → ℝ) : Ht A B f t g = (√t • A + √(1 - t) • B) *ᵥ g + f := by
  simp [Ht, add_mulVec, smul_mulVec]

lemma contMV (C : Matrix (IL × IR) (Fin (N + 1)) ℝ) : Continuous fun g : Fin (N + 1) → ℝ => C *ᵥ g :=
  (Lmat' C).continuous

lemma continuous_Ht_g (t : ℝ) : Continuous fun g => Ht A B f t g := by
  unfold Ht
  have := contMV A; have := contMV B
  fun_prop

lemma continuous_Ht_t (g : Fin (N + 1) → ℝ) : Continuous fun t => Ht A B f t g := by
  unfold Ht
  fun_prop

lemma hasDerivAt_Ht (g : Fin (N + 1) → ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun t => Ht A B f t g) (dHt A B t g) t := by
  have h1 := (hasDerivAt_sqrt ht0.ne').smul_const (A *ᵥ g)
  have h2 := ((hasDerivAt_sqrt (by linarith : 1 - t ≠ 0)).comp t ((hasDerivAt_id t).const_sub 1)).smul_const
    (B *ᵥ g)
  have := (h1.add h2).add_const f
  convert this using 1
  · funext τ; simp [Ht, Function.comp_def]
  · simp [dHt]

/-- The sup norm of a linear image, bounded by a multiple of `‖g‖`. -/
def cA (A : Matrix (IL × IR) (Fin (N + 1)) ℝ) : ℝ := ∑ x, ∑ c, |A x c|

lemma cA_nonneg : 0 ≤ cA A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

lemma polyGrowth_lin_mul (x : IL × IR) {G : (Fin (N + 1) → ℝ) → ℝ} (hG : ∀ g, |G g| ≤ 1) :
    PolyGrowth fun g => (A *ᵥ g) x * G g := ⟨cA A, 1, fun g => by
  rw [abs_mul, pow_one]
  have h1 : |(A *ᵥ g) x| ≤ cA A * ‖g‖ := by
    have := (norm_le_pi_norm (A *ᵥ g) x).trans (norm_mulVec_le A g)
    rwa [Real.norm_eq_abs] at this
  calc |(A *ᵥ g) x| * |G g| ≤ cA A * ‖g‖ * 1 :=
        mul_le_mul h1 (hG g) (abs_nonneg _) (by have := cA_nonneg A; positivity)
    _ ≤ cA A * (1 + ‖g‖) := by have := cA_nonneg A; nlinarith⟩

/-- `E[Z_x w_x(H_t)] = √t Σ_y (AAᵀ)_{xy} E ∂_y w_x(H_t)` when `ABᵀ = 0`, and the same for `Ψ_Q`. -/
lemma ibp_wt (β m : ℝ) (C : Matrix (IL × IR) (Fin (N + 1)) ℝ) {t : ℝ}
    (hC : C * (√t • A + √(1 - t) • B)ᵀ = √t • (C * Aᵀ) + √(1 - t) • (C * Bᵀ)) (x : IL × IR) :
    ∫ g, (C *ᵥ g) x * wt β m (Ht A B f t g) x ∂γ =
      ∑ y, (√t * (C * Aᵀ) x y + √(1 - t) * (C * Bᵀ) x y) *
        ∫ g, dw β m (Ht A B f t g) x y ∂γ := by
  simp_rw [Ht_eq]
  rw [ibp_cross C (√t • A + √(1 - t) • B) f (contDiff_wt β m x) (K0 := 1) (K1 := |β| * (1 + |m|))
    (fun H => by rw [abs_of_nonneg (wt_nonneg β m H x)]; exact wt_le_one β m H x)
    (fun H y => by rw [fderiv_wt_single]; exact abs_dw_le β m H x y)]
  refine sum_congr rfl fun y _ => ?_
  rw [hC]
  simp [fderiv_wt_single]

variable {β m : ℝ}

lemma integrable_dw (x y : IL × IR) (t : ℝ) : Integrable (fun g => dw β m (Ht A B f t g) x y) γ := by
  refine Integrable.of_bound (C := |β| * (1 + |m|)) ?_ (Filter.Eventually.of_forall fun g => ?_)
  · have : Continuous fun H : IL × IR → ℝ => dw β m H x y := by
      have := (contDiff_wt β m x).continuous_fderiv (by norm_num)
      simp_rw [← fderiv_wt_single]
      exact this.clm_apply continuous_const
    exact (this.comp (continuous_Ht_g A B f t)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact abs_dw_le β m _ x y

lemma integrable_lin_wt (C : Matrix (IL × IR) (Fin (N + 1)) ℝ) (x : IL × IR) (t : ℝ) :
    Integrable (fun g => (C *ᵥ g) x * wt β m (Ht A B f t g) x) γ :=
  (polyGrowth_lin_mul C x (fun g => by
    rw [abs_of_nonneg (wt_nonneg β m _ x)]; exact wt_le_one β m _ x)).integrable
    ((((continuous_apply x).comp (contMV C))).mul
      ((contDiff_wt β m x).continuous.comp (continuous_Ht_g A B f t))).aestronglyMeasurable

/-- **`prop:rsb`, Step 2**: `E[DF(H_t)·∂_tH_t] = ½ Σ_{x,y} D(x,y) E ∂w(x)/∂H(y)` with `D = AAᵀ − BBᵀ`. -/
theorem expect_deriv (hAB : A * Bᵀ = 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ g, ∑ x, wt β m (Ht A B f t g) x * dHt A B t g x ∂γ =
      1 / 2 * ∑ x, ∑ y, (A * Aᵀ - B * Bᵀ) x y * ∫ g, dw β m (Ht A B f t g) x y ∂γ := by
  have hBA : B * Aᵀ = 0 := by rw [← transpose_transpose (B * Aᵀ), transpose_mul, transpose_transpose, hAB,
    transpose_zero]
  have hst : 0 < √t := sqrt_pos.2 ht0
  have hsu : 0 < √(1 - t) := sqrt_pos.2 (by linarith)
  have hCt : ∀ C : Matrix (IL × IR) (Fin (N + 1)) ℝ,
      C * (√t • A + √(1 - t) • B)ᵀ = √t • (C * Aᵀ) + √(1 - t) • (C * Bᵀ) := fun C => by
    rw [transpose_add, transpose_smul, transpose_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  have eA := fun x => ibp_wt A B f β m A (hCt A) x
  have eB := fun x => ibp_wt A B f β m B (hCt B) x
  simp only [hAB, hBA, Matrix.zero_apply, mul_zero, add_zero, zero_add] at eA eB
  have hexp : ∀ g, ∑ x, wt β m (Ht A B f t g) x * dHt A B t g x =
      ∑ x, (1 / (2 * √t) * ((A *ᵥ g) x * wt β m (Ht A B f t g) x) -
        1 / (2 * √(1 - t)) * ((B *ᵥ g) x * wt β m (Ht A B f t g) x)) := fun g =>
    sum_congr rfl fun x _ => by simp [dHt]; ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun x _ => ?_, mul_sum]
  swap
  · exact ((integrable_lin_wt A B f A x t).const_mul _).sub ((integrable_lin_wt A B f B x t).const_mul _)
  refine sum_congr rfl fun x _ => ?_
  rw [integral_sub ((integrable_lin_wt A B f A x t).const_mul _) ((integrable_lin_wt A B f B x t).const_mul _),
    integral_const_mul, integral_const_mul, eA, eB, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.sub_apply]
  field_simp

/-- `‖dH_t‖ ≤ ((2√t)⁻¹ + (2√(1−t))⁻¹)(c_A + c_B)‖g‖`. -/
lemma norm_dHt_le (t : ℝ) (g : Fin (N + 1) → ℝ) :
    ‖dHt A B t g‖ ≤ (1 / (2 * √t) + 1 / (2 * √(1 - t))) * ((cA A + cA B) * ‖g‖) := by
  have ha : ‖A *ᵥ g‖ ≤ cA A * ‖g‖ := norm_mulVec_le A g
  have hb : ‖B *ᵥ g‖ ≤ cA B * ‖g‖ := norm_mulVec_le B g
  have h0 : 0 ≤ 1 / (2 * √t) := by positivity
  have h1 : 0 ≤ 1 / (2 * √(1 - t)) := by positivity
  calc ‖dHt A B t g‖ ≤ 1 / (2 * √t) * ‖A *ᵥ g‖ + 1 / (2 * √(1 - t)) * ‖B *ᵥ g‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1]
    _ ≤ 1 / (2 * √t) * (cA A * ‖g‖) + 1 / (2 * √(1 - t)) * (cA B * ‖g‖) := by gcongr
    _ ≤ _ := by
        have := cA_nonneg A; have := cA_nonneg B; have := norm_nonneg g
        nlinarith [mul_nonneg h0 (mul_nonneg (cA_nonneg B) (norm_nonneg g)),
          mul_nonneg h1 (mul_nonneg (cA_nonneg A) (norm_nonneg g))]

/-- `|F(H_t)| ≤ |F(f)| + (c_A + c_B)(1 + ‖g‖)` for `t ∈ [0,1]`. -/
lemma norm_Fnest_Ht_le (hβ : β ≠ 0) (hm : m ≠ 0) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (g : Fin (N + 1) → ℝ) :
    ‖Fnest β m (Ht A B f t g)‖ ≤ |Fnest β m f| + (cA A + cA B) * (1 + ‖g‖) := by
  have hl := Fnest_lipschitz hβ hm f (Ht A B f t g)
  have hst : √t ≤ 1 := sqrt_le_one.mpr ht.2
  have hsu : √(1 - t) ≤ 1 := sqrt_le_one.mpr (by linarith [ht.1])
  have hdiff : ‖Ht A B f t g - f‖ ≤ (cA A + cA B) * ‖g‖ := by
    have ha : ‖A *ᵥ g‖ ≤ cA A * ‖g‖ := norm_mulVec_le A g
    have hb : ‖B *ᵥ g‖ ≤ cA B * ‖g‖ := norm_mulVec_le B g
    rw [show Ht A B f t g - f = √t • (A *ᵥ g) + √(1 - t) • (B *ᵥ g) by simp [Ht]]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sqrt_nonneg _), Real.norm_of_nonneg (sqrt_nonneg _)]
    have := norm_nonneg (A *ᵥ g); have := norm_nonneg (B *ᵥ g)
    nlinarith [mul_le_of_le_one_left (norm_nonneg (A *ᵥ g)) hst,
      mul_le_of_le_one_left (norm_nonneg (B *ᵥ g)) hsu]
  rw [Real.norm_eq_abs]
  have := cA_nonneg A; have := cA_nonneg B; have := norm_nonneg g
  calc |Fnest β m (Ht A B f t g)| ≤ |Fnest β m f| + |Fnest β m (Ht A B f t g) - Fnest β m f| := by
        have := abs_sub_abs_le_abs_sub (Fnest β m (Ht A B f t g)) (Fnest β m f); linarith
    _ ≤ _ := by nlinarith

set_option maxHeartbeats 1000000 in
/-- **`prop:rsb`** (Steps 0–2): `t ↦ E F(H_t)` is continuous on `[0,1]`, and on `(0,1)` its derivative is
`½ Σ_{x,y} D(x,y) E ∂w(x)/∂H(y)`, with `D = AAᵀ − BBᵀ` the covariance difference of `lem:cov`. -/
theorem prop_rsb (hβ : β ≠ 0) (hm : m ≠ 0) (hAB : A * Bᵀ = 0) :
    ContinuousOn (fun t => ∫ g, Fnest β m (Ht A B f t g) ∂γ) (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t => ∫ g, Fnest β m (Ht A B f t g) ∂γ)
      (1 / 2 * ∑ x, ∑ y, (A * Aᵀ - B * Bᵀ) x y * ∫ g, dw β m (Ht A B f t g) x y ∂γ) t := by
  have hFc := continuous_Fnest (IL := IL) (IR := IR) hβ hm
  have hnorm : Integrable (fun g : Fin (N + 1) → ℝ => 1 + ‖g‖) γ := by
    simpa using integrable_one_add_norm_pow (N + 1) 1
  have hdom := fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) g => norm_Fnest_Ht_le A B f (β := β) (m := m) hβ hm t ht g
  refine ⟨continuousOn_of_dominated (bound := fun g => |Fnest β m f| + (cA A + cA B) * (1 + ‖g‖))
    (fun t _ => (hFc.comp (continuous_Ht_g A B f t)).aestronglyMeasurable)
    (fun t ht => Filter.Eventually.of_forall (hdom t ht))
    ((integrable_const _).add (hnorm.const_mul _))
    (Filter.Eventually.of_forall fun g => (hFc.comp (continuous_Ht_t A B f g)).continuousOn), ?_⟩
  intro t ht
  obtain ⟨ht0, ht1⟩ := ht
  -- differentiate under the integral on `s = (t/2, (1+t)/2)`
  set K := 1 / (2 * √(t / 2)) + 1 / (2 * √((1 - t) / 2))
  have hs : Set.Ioo (t / 2) ((1 + t) / 2) ∈ nhds t := Ioo_mem_nhds (by linarith) (by linarith)
  have hF' : ∀ τ ∈ Set.Ioo (t / 2) ((1 + t) / 2), ∀ g, HasDerivAt (fun τ => Fnest β m (Ht A B f τ g))
      (∑ x, wt β m (Ht A B f τ g) x * dHt A B τ g x) τ := fun τ hτ g => by
    have h0 : 0 < τ := by linarith [hτ.1]
    have h1 : τ < 1 := by linarith [hτ.2]
    exact ((hasFDerivAt_Fnest β m (Ht A B f τ g) hβ hm).comp_hasDerivAt τ
      (hasDerivAt_Ht A B f g h0 h1)).congr_deriv (DF_apply β m _ _)
  have hbound : ∀ τ ∈ Set.Ioo (t / 2) ((1 + t) / 2), ∀ g,
      ‖∑ x, wt β m (Ht A B f τ g) x * dHt A B τ g x‖ ≤ K * ((cA A + cA B) * (1 + ‖g‖)) := fun τ hτ g => by
    have hw : ‖∑ x, wt β m (Ht A B f τ g) x * dHt A B τ g x‖ ≤ ‖dHt A B τ g‖ := by
      have := (norm_DFnest_le β m (Ht A B f τ g))
      have h2 := ((∑ y, wt β m (Ht A B f τ g) y • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : IL × IR => ℝ) y)).le_opNorm (dHt A B τ g)
      rw [DF_apply] at h2
      exact h2.trans (by nlinarith [norm_nonneg (dHt A B τ g)])
    have hK : 1 / (2 * √τ) + 1 / (2 * √(1 - τ)) ≤ K := by
      have a1 : √(t / 2) ≤ √τ := sqrt_le_sqrt hτ.1.le
      have a2 : √((1 - t) / 2) ≤ √(1 - τ) := sqrt_le_sqrt (by linarith [hτ.2])
      have p1 : 0 < √(t / 2) := sqrt_pos.2 (by linarith)
      have p2 : 0 < √((1 - t) / 2) := sqrt_pos.2 (by linarith)
      simp only [K]
      gcongr
    have hc := add_nonneg (cA_nonneg A) (cA_nonneg B)
    refine hw.trans ((norm_dHt_le A B τ g).trans ?_)
    have : 0 ≤ (cA A + cA B) * ‖g‖ := by positivity
    calc _ ≤ K * ((cA A + cA B) * ‖g‖) := mul_le_mul_of_nonneg_right hK this
      _ ≤ _ := by
          have : 0 ≤ K := by positivity
          nlinarith
  have hmeas : ∀ τ, AEStronglyMeasurable (fun g => ∑ x, wt β m (Ht A B f τ g) x * dHt A B τ g x) γ :=
    fun τ => by
      refine (continuous_finsetSum _ fun x _ => ?_).aestronglyMeasurable
      refine ((contDiff_wt β m x).continuous.comp (continuous_Ht_g A B f τ)).mul ?_
      unfold dHt
      have := contMV A; have := contMV B
      fun_prop
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ) (x₀ := t)
    (F := fun τ g => Fnest β m (Ht A B f τ g)) (bound := fun g => K * ((cA A + cA B) * (1 + ‖g‖)))
    hs (Filter.Eventually.of_forall fun τ => (hFc.comp (continuous_Ht_g A B f τ)).aestronglyMeasurable)
    (((integrable_const (|Fnest β m f|)).add (hnorm.const_mul (cA A + cA B))).mono'
      (hFc.comp (continuous_Ht_g A B f t)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hdom t ⟨ht0.le, ht1.le⟩)))
    (F' := fun τ g => ∑ x, wt β m (Ht A B f τ g) x * dHt A B τ g x)
    (hmeas t) (Filter.Eventually.of_forall fun g τ hτ => hbound τ hτ g) ((hnorm.const_mul _).const_mul _)
    (Filter.Eventually.of_forall fun g τ hτ => hF' τ hτ g)
  rw [← expect_deriv A B f hAB ht0 ht1]
  exact key.2

lemma continuous_avgPair (β m : ℝ) (P : IL × IR → IL × IR → ℝ) :
    Continuous fun H : IL × IR → ℝ => avgPair β m H P := by
  unfold avgPair
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
  exact (((contDiff_wt β m x).continuous.mul (contDiff_wt β m y).continuous)).mul continuous_const

lemma abs_avgPair_le (β m : ℝ) (P : IL × IR → IL × IR → ℝ) (H : IL × IR → ℝ) :
    |avgPair β m H P| ≤ ∑ x, ∑ y, |P x y| := by
  unfold avgPair
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun y _ => ?_))
  rw [abs_mul, abs_mul, abs_of_nonneg (wt_nonneg β m H x), abs_of_nonneg (wt_nonneg β m H y)]
  have := wt_le_one β m H x; have := wt_le_one β m H y
  have := wt_nonneg β m H x; have := wt_nonneg β m H y
  have := abs_nonneg (P x y)
  calc wt β m H x * wt β m H y * |P x y| ≤ 1 * 1 * |P x y| := by gcongr
    _ = _ := by ring

/-- `t ↦ E⟨Π⟩_t` is continuous. -/
lemma continuous_EavgPair (P : IL × IR → IL × IR → ℝ) :
    Continuous fun t => ∫ g, avgPair β m (Ht A B f t g) P ∂γ :=
  continuous_of_dominated (bound := fun _ => ∑ x, ∑ y, |P x y|)
    (fun t => ((continuous_avgPair β m P).comp (continuous_Ht_g A B f t)).aestronglyMeasurable)
    (fun t => Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs]; exact abs_avgPair_le β m P _)
    (integrable_const _)
    (Filter.Eventually.of_forall fun g => (continuous_avgPair β m P).comp (continuous_Ht_t A B f g))

/-- **`prop:rsb`, Step 5, integrated**: if `D = AAᵀ − BBᵀ = nΠ − c` with `Π(x,y) = 0` when `x`, `y` share the outer
coordinate (`lem:cov` on the shells), then `d/dt E F(H_t) = (βnm/2) E⟨Π⟩_t`. -/
theorem prop_rsb_shell (hβ : β ≠ 0) (hm : m ≠ 0) (hAB : A * Bᵀ = 0) (n c : ℝ) (P : IL × IR → IL × IR → ℝ)
    (hD : ∀ x y, (A * Aᵀ - B * Bᵀ) x y = n * P x y - c) (hP : ∀ x y, x.2 = y.2 → P x y = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ∫ g, Fnest β m (Ht A B f t g) ∂γ)
      (β * n * m / 2 * ∫ g, avgPair β m (Ht A B f t g) P ∂γ) t := by
  refine ((prop_rsb A B f hβ hm hAB).2 t ht).congr_deriv ?_
  have hint : ∀ x y, Integrable (fun g => (n * P x y - c) * dw β m (Ht A B f t g) x y) γ :=
    fun x y => (integrable_dw A B f x y t).const_mul _
  calc 1 / 2 * ∑ x, ∑ y, (A * Aᵀ - B * Bᵀ) x y * ∫ g, dw β m (Ht A B f t g) x y ∂γ
      = ∫ g, 1 / 2 * ∑ x, ∑ y, (n * P x y - c) * dw β m (Ht A B f t g) x y ∂γ := by
        rw [integral_const_mul, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint x y]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        rw [integral_finsetSum _ fun y _ => hint x y]
        refine sum_congr rfl fun y _ => ?_
        rw [hD, integral_const_mul]
    _ = _ := by
        simp_rw [collect_shell β m _ n c P hP]
        rw [integral_const_mul]

/-- **`prop:rsb`, the identity**: `E F(H₁) − E F(H₀) = (βnm/2) ∫₀¹ E⟨Π⟩_t dt`, with `H₁ = Z + f`, `H₀ = Ψ_Q + f`. -/
theorem rsb_identity (hβ : β ≠ 0) (hm : m ≠ 0) (hAB : A * Bᵀ = 0) (n c : ℝ) (P : IL × IR → IL × IR → ℝ)
    (hD : ∀ x y, (A * Aᵀ - B * Bᵀ) x y = n * P x y - c) (hP : ∀ x y, x.2 = y.2 → P x y = 0) :
    ∫ g, Fnest β m (A *ᵥ g + f) ∂γ - ∫ g, Fnest β m (B *ᵥ g + f) ∂γ =
      β * n * m / 2 * ∫ t in (0 : ℝ)..1, ∫ g, avgPair β m (Ht A B f t g) P ∂γ := by
  have h1 : ∀ g, Ht A B f 1 g = A *ᵥ g + f := fun g => by simp [Ht]
  have h0 : ∀ g, Ht A B f 0 g = B *ᵥ g + f := fun g => by simp [Ht]
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (prop_rsb A B f hβ hm hAB).1
      (fun t ht => prop_rsb_shell A B f hβ hm hAB n c P hD hP ht)
      ((continuous_const.mul (continuous_EavgPair A B f P)).intervalIntegrable 0 1)]
  simp only [h1, h0]

/-- `V` is `1`-Lipschitz-free but continuous; `|V(H)| ≤ |F(H)| + ε` gives integrability. -/
lemma continuous_Vmm : Continuous fun H : IL × IR → ℝ => Vmm H :=
  Continuous.finset_inf'_apply _ fun R _ => Continuous.finset_sup'_apply _ fun L _ => continuous_apply (L, R)

lemma integrable_Vmm (hβ : 0 < β) (hm : 0 < m) (C : Matrix (IL × IR) (Fin (N + 1)) ℝ) :
    Integrable (fun g => Vmm (C *ᵥ g + f)) γ := by
  have hc : Continuous fun g : Fin (N + 1) → ℝ => C *ᵥ g + f := (contMV C).add continuous_const
  refine ((integrable_const (|Fnest β m f| + log (Fintype.card IR) / (β * m) + log (Fintype.card IL) / β)).add
    ((integrable_one_add_norm_pow (N + 1) 1).const_mul (cA C))).mono'
    (continuous_Vmm.comp hc).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  have hb := Fnest_bounds hβ hm (C *ᵥ g + f)
  have hl := Fnest_lipschitz hβ.ne' hm.ne' f (C *ᵥ g + f)
  have hn : ‖C *ᵥ g + f - f‖ ≤ cA C * ‖g‖ := by rw [add_sub_cancel_right]; exact norm_mulVec_le C g
  have l1 : 0 ≤ log (Fintype.card IR) / (β * m) := div_nonneg (log_natCast_nonneg _) (by positivity)
  have l2 : 0 ≤ log (Fintype.card IL) / β := div_nonneg (log_natCast_nonneg _) hβ.le
  have := cA_nonneg C; have := norm_nonneg g
  simp only [Pi.add_apply, pow_one]
  rw [Real.norm_eq_abs, abs_le]
  have := abs_le.1 hl
  have := abs_nonneg (Fnest β m f); have := le_abs_self (Fnest β m f); have := neg_abs_le (Fnest β m f)
  constructor <;> nlinarith [hb.1, hb.2]

/-- **`thm:rsb`, first display, for the Gaussian interpolation**: no hypothesis on the identity is needed. -/
theorem rsb_value_gauss (hβ : 0 < β) (hm : 0 < m) (hAB : A * Bᵀ = 0) (n c : ℝ) (P : IL × IR → IL × IR → ℝ)
    (hD : ∀ x y, (A * Aᵀ - B * Bᵀ) x y = n * P x y - c) (hP : ∀ x y, x.2 = y.2 → P x y = 0) :
    |∫ g, Vmm (A *ᵥ g + f) ∂γ - ∫ g, Vmm (B *ᵥ g + f) ∂γ -
        β * n * m / 2 * ∫ t in (0 : ℝ)..1, ∫ g, avgPair β m (Ht A B f t g) P ∂γ| ≤ epsBM IL IR β m :=
  rsb_value (μ := γ) hβ hm n _ (((contMV B).add continuous_const).aestronglyMeasurable)
    (((contMV A).add continuous_const).aestronglyMeasurable) (integrable_Vmm f hβ hm B) (integrable_Vmm f hβ hm A)
    (rsb_identity A B f hβ.ne' hm.ne' hAB n c P hD hP)

/-- **`thm:rsb` (a), for the Gaussian interpolation**: if `Π ≥ 0` (for instance `k = 1`), then `E V₀ ≤ E V₁`. -/
theorem rsb_nonneg_gauss (hm : 0 < m) (hAB : A * Bᵀ = 0) {n : ℝ} (hn : 0 ≤ n) (c : ℝ)
    (P : IL × IR → IL × IR → ℝ) (hD : ∀ x y, (A * Aᵀ - B * Bᵀ) x y = n * P x y - c)
    (hP : ∀ x y, x.2 = y.2 → P x y = 0) (hP0 : ∀ x y, 0 ≤ P x y) :
    ∫ g, Vmm (B *ᵥ g + f) ∂γ ≤ ∫ g, Vmm (A *ᵥ g + f) ∂γ := by
  refine rsb_nonneg (μ := γ) hm hn (fun β => ∫ t in (0 : ℝ)..1, ∫ g, avgPair β m (Ht A B f t g) P ∂γ)
    (fun β _ => intervalIntegral.integral_nonneg zero_le_one fun t _ => integral_nonneg fun g =>
      sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (wt_nonneg _ _ _ _)
        (wt_nonneg _ _ _ _)) (hP0 x y))
    (((contMV B).add continuous_const).aestronglyMeasurable)
    (((contMV A).add continuous_const).aestronglyMeasurable) (integrable_Vmm f zero_lt_one hm B)
    (integrable_Vmm f zero_lt_one hm A) (fun β hβ => rsb_identity A B f hβ.ne' hm.ne' hAB n c P hD hP)

end Interp

end FrozenCGMT.Static

end
