/-
Paper II, `thm:offshell`, Step 4: the expected minimum of finitely many Lipschitz functions of a Gaussian vector
(`expect_min_ge`, in `Static/OffShell`, is `expect_min_ge_three` with `c = 3`).

**Status: proved, no `sorry`.** See the README, section "Paper II".

The proof is the Maurey–Pisier argument, which gives sub-Gaussian tails with the Euclidean Lipschitz constant:
* `lintegral_exp_sub_le`: for `C¹` `F` on `ℝ^D` with `‖F'‖ ≤ K` and independent standard Gaussians `x`, `y`,
  `E exp(λ(F(y) − F(x))) ≤ exp(λ²π²K²/8)`. Write `F(y) − F(x) = ∫₀^{π/2} F'(z_θ)z'_θ dθ` with
  `(z_θ, z'_θ) = (cos θ x + sin θ y, −sin θ x + cos θ y)` (`rotP`, `Annealed/Poincare`), apply Jensen in `θ`
  (`exp_sub_le_avg`), use that `(z_θ, z'_θ)` has the law of `(x, y)` (`lintegral_rotP`), and the Gaussian moment
  generating function of the linear form `F'(x)` (`lintegral_exp_dual`).
* `lintegral_exp_centred_le`: the same for `F − EF` (Jensen in `x`, `ofReal_exp_integral_le`).
* `lintegral_exp_lip_le`: for `K`-Lipschitz `F`, by mollification (`W2/Mollify`) and `δ → 0`;
  `lintegral_exp_lip_pi`: the same for the product law `gaussPi D` on `Fin D → ℝ`.
* `expect_min_ge_three`: with `Y_j = EF_j − F_j`, `exp(λE max_j Y_j) ≤ Σ_j E exp(λY_j) ≤ |J| exp(λ²π²K²/8)`; the
  choice `λ = 3√L/(πK)`, `L = log(2|J|)`, gives `E max_j Y_j ≤ (17π/24)K√L ≤ 3K√L`.

The moment generating functions are written as lower Lebesgue integrals (`∫⁻`), so no integrability of `exp ∘ F` is
needed.
-/
import FrozenCGMT.Annealed.Poincare
import FrozenCGMT.W2.Mollify
import FrozenCGMT.Gaussian.IBP

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

noncomputable section
namespace FrozenCGMT.Static

/-- Jensen's inequality for `exp`, with the right side in `ℝ≥0∞` (so no integrability of `exp ∘ h` is needed). -/
lemma ofReal_exp_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {h : α → ℝ}
    (hh : Integrable h μ) : ENNReal.ofReal (exp (∫ x, h x ∂μ)) ≤ ∫⁻ x, ENNReal.ofReal (exp (h x)) ∂μ := by
  by_cases H : ∫⁻ x, ENNReal.ofReal (exp (h x)) ∂μ = ∞
  · rw [H]; exact le_top
  have hi : Integrable (fun x => exp (h x)) μ := by
    refine ⟨continuous_exp.comp_aestronglyMeasurable hh.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => (exp_pos _).le)]
    exact lt_top_iff_ne_top.2 H
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => (exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hh hi)

open FrozenCGMT.Annealed

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "EI" => EuclideanSpace ℝ ι

/-- `E exp(c L(y)) = exp(c² ‖L‖²/2)` for a linear form under the standard Gaussian. -/
lemma lintegral_exp_dual (L : StrongDual ℝ EI) (c : ℝ) :
    ∫⁻ y, ENNReal.ofReal (exp (c * L y)) ∂(stdGaussian EI) = ENNReal.ofReal (exp (‖L‖ ^ 2 * c ^ 2 / 2)) := by
  have hmap : (stdGaussian EI).map L = gaussianReal 0 (‖L‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  have hm : Measurable fun t : ℝ => ENNReal.ofReal (exp (c * t)) := by fun_prop
  rw [← lintegral_map hm L.continuous.measurable, hmap,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal c)
      (Filter.Eventually.of_forall fun x => (exp_pos _).le)]
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := (‖L‖ ^ 2).toNNReal)) c
  simp only [mgf, id] at this
  rw [this, Real.coe_toNNReal _ (sq_nonneg _)]
  ring_nf


/-- `E exp(c F'(x)y) ≤ exp(c²K²/2)` over independent standard Gaussians `x`, `y`, when `‖F'‖ ≤ K`. -/
lemma lintegral_exp_dirD_le {F : EI → ℝ} (hF : ContDiff ℝ 1 F) {K : ℝ} (hK : ∀ x, ‖fderiv ℝ F x‖ ≤ K) (c : ℝ) :
    ∫⁻ p, ENNReal.ofReal (exp (c * dirD F p)) ∂((stdGaussian EI).prod (stdGaussian EI)) ≤
      ENNReal.ofReal (exp (K ^ 2 * c ^ 2 / 2)) := by
  have hm : Measurable fun p : EI × EI => ENNReal.ofReal (exp (c * dirD F p)) :=
    ENNReal.measurable_ofReal.comp (continuous_exp.comp (continuous_const.mul (continuous_dirD hF))).measurable
  rw [lintegral_prod _ hm.aemeasurable]
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (exp (c * dirD F (x, y))) ∂(stdGaussian EI) ∂(stdGaussian EI)
      ≤ ∫⁻ _x, ENNReal.ofReal (exp (K ^ 2 * c ^ 2 / 2)) ∂(stdGaussian EI) := by
        refine lintegral_mono fun x => ?_
        simp only [dirD]
        rw [lintegral_exp_dual]
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
        have h0 : 0 ≤ K := (norm_nonneg _).trans (hK x)
        have : ‖fderiv ℝ F x‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hK x) 2
        have hc : 0 ≤ c ^ 2 := sq_nonneg c
        nlinarith
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- Jensen in the angle: `exp(λ(F(y) − F(x))) ≤ (2/π) ∫₀^{π/2} exp(λ(π/2) F'(z_θ) z'_θ) dθ`. -/
lemma exp_sub_le_avg {F : EI → ℝ} (hF : ContDiff ℝ 1 F) (p : EI × EI) (l : ℝ) :
    ENNReal.ofReal (exp (l * (F p.2 - F p.1))) ≤
      ENNReal.ofReal (2 / π) * ∫⁻ θ in Set.Ioc 0 (π / 2), ENNReal.ofReal (exp (l * (π / 2) * dirD F (rotP θ p))) := by
  have cr : Continuous fun θ : ℝ => rotP θ p := by unfold rotP; fun_prop
  have cθ : Continuous fun θ => dirD F (rotP θ p) := (continuous_dirD hF).comp cr
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π / 2)
    (f := fun θ => F (rotP θ p).1) (f' := fun θ => dirD F (rotP θ p)) (fun θ _ => hasDerivAt_rotP hF p θ)
    (cθ.intervalIntegrable _ _)
  have e : F p.2 - F p.1 = ∫ θ in Set.Ioc 0 (π / 2), dirD F (rotP θ p) := by
    rw [← intervalIntegral.integral_of_le (by positivity), h]; simp [rotP]
  have hvol : volume (Set.Ioc (0 : ℝ) (π / 2)) = ENNReal.ofReal (π / 2) := by simp
  set g : ℝ → ℝ := fun θ => l * (π / 2) * dirD F (rotP θ p)
  have hg : Continuous g := continuous_const.mul cθ
  have hav : l * (F p.2 - F p.1) = ⨍ θ in Set.Ioc 0 (π / 2), g θ := by
    rw [setAverage_eq, measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity), e, smul_eq_mul,
      integral_const_mul]
    field_simp
  have hJ := convexOn_exp.map_set_average_le continuous_exp.continuousOn isClosed_univ
    (μ := volume) (t := Set.Ioc (0 : ℝ) (π / 2)) (f := g) (by rw [hvol]; simp [pi_pos])
    (by rw [hvol]; simp) (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
    (hg.integrableOn_Ioc) ((continuous_exp.comp hg).integrableOn_Ioc)
  rw [hav]
  refine (ENNReal.ofReal_le_ofReal hJ).trans (le_of_eq ?_)
  rw [setAverage_eq, measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal (f := fun θ => exp (g θ))
      ((continuous_exp.comp hg).integrableOn_Ioc) (Filter.Eventually.of_forall fun x => (exp_pos _).le), inv_div]

/-- **Maurey–Pisier**, uncentred form: `E exp(λ(F(y) − F(x))) ≤ exp(λ²π²K²/8)` for `C¹` `F` with `‖F'‖ ≤ K`. -/
lemma lintegral_exp_sub_le {F : EI → ℝ} (hF : ContDiff ℝ 1 F) {K : ℝ} (hK : ∀ x, ‖fderiv ℝ F x‖ ≤ K) (l : ℝ) :
    ∫⁻ p, ENNReal.ofReal (exp (l * (F p.2 - F p.1))) ∂((stdGaussian EI).prod (stdGaussian EI)) ≤
      ENNReal.ofReal (exp (l ^ 2 * π ^ 2 * K ^ 2 / 8)) := by
  set μ := stdGaussian EI
  have hμ : μ[id] = 0 := integral_id_stdGaussian (E := EI)
  have hg : Measurable fun p : EI × EI => ENNReal.ofReal (exp (l * (π / 2) * dirD F p)) :=
    ENNReal.measurable_ofReal.comp (continuous_exp.comp (continuous_const.mul (continuous_dirD hF))).measurable
  have hmeas : Measurable fun q : (EI × EI) × ℝ => ENNReal.ofReal (exp (l * (π / 2) * dirD F (rotP q.2 q.1))) :=
    hg.comp (continuous_rotP.comp continuous_swap).measurable
  calc ∫⁻ p, ENNReal.ofReal (exp (l * (F p.2 - F p.1))) ∂(μ.prod μ)
      ≤ ∫⁻ p, (ENNReal.ofReal (2 / π) * ∫⁻ θ in Set.Ioc 0 (π / 2),
          ENNReal.ofReal (exp (l * (π / 2) * dirD F (rotP θ p)))) ∂(μ.prod μ) :=
        lintegral_mono fun p => exp_sub_le_avg hF p l
    _ = ENNReal.ofReal (2 / π) * ∫⁻ θ in Set.Ioc 0 (π / 2),
          ∫⁻ p, ENNReal.ofReal (exp (l * (π / 2) * dirD F (rotP θ p))) ∂(μ.prod μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hmeas.aemeasurable]
    _ = ENNReal.ofReal (2 / π) * ∫⁻ _ in Set.Ioc 0 (π / 2),
          ∫⁻ p, ENNReal.ofReal (exp (l * (π / 2) * dirD F p)) ∂(μ.prod μ) := by
        have hrot : ∀ θ, ∫⁻ p, ENNReal.ofReal (exp (l * (π / 2) * dirD F (rotP θ p))) ∂(μ.prod μ) =
            ∫⁻ p, ENNReal.ofReal (exp (l * (π / 2) * dirD F p)) ∂(μ.prod μ) := fun θ =>
          lintegral_rotP (E := EI) μ hμ (g := fun p => ENNReal.ofReal (exp (l * (π / 2) * dirD F p))) hg θ
        simp_rw [hrot]
    _ = ∫⁻ p, ENNReal.ofReal (exp (l * (π / 2) * dirD F p)) ∂(μ.prod μ) := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc,
          sub_zero, mul_comm _ (ENNReal.ofReal (π / 2)), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        rw [show 2 / π * (π / 2) = 1 by field_simp, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (exp (K ^ 2 * (l * (π / 2)) ^ 2 / 2)) := lintegral_exp_dirD_le hF hK _
    _ = _ := by congr 2; ring


/-- **Maurey–Pisier**, centred: `E exp(λ(F − EF)) ≤ exp(λ²π²K²/8)` for `C¹` `F` with `‖F'‖ ≤ K`. -/
lemma lintegral_exp_centred_le {F : EI → ℝ} (hF : ContDiff ℝ 1 F) {K : ℝ} (hK : ∀ x, ‖fderiv ℝ F x‖ ≤ K)
    (hFi : Integrable F (stdGaussian EI)) (l : ℝ) :
    ∫⁻ y, ENNReal.ofReal (exp (l * (F y - ∫ x, F x ∂(stdGaussian EI)))) ∂(stdGaussian EI) ≤
      ENNReal.ofReal (exp (l ^ 2 * π ^ 2 * K ^ 2 / 8)) := by
  set μ := stdGaussian EI
  have hm : Measurable fun p : EI × EI => ENNReal.ofReal (exp (l * (F p.2 - F p.1))) := by
    have := hF.continuous; fun_prop
  calc ∫⁻ y, ENNReal.ofReal (exp (l * (F y - ∫ x, F x ∂μ))) ∂μ
      ≤ ∫⁻ y, ∫⁻ x, ENNReal.ofReal (exp (l * (F y - F x))) ∂μ ∂μ := lintegral_mono fun y => by
        have e : l * (F y - ∫ x, F x ∂μ) = ∫ x, l * (F y - F x) ∂μ := by
          rw [integral_const_mul, integral_sub (integrable_const _) hFi, integral_const]; simp
        rw [e]
        exact ofReal_exp_integral_le (((integrable_const _).sub hFi).const_mul l)
    _ = ∫⁻ p, ENNReal.ofReal (exp (l * (F p.2 - F p.1))) ∂(μ.prod μ) := by
        rw [lintegral_prod _ hm.aemeasurable]
        exact (lintegral_lintegral_swap (f := fun x y => ENNReal.ofReal (exp (l * (F y - F x))))
          hm.aemeasurable).symm
    _ ≤ _ := lintegral_exp_sub_le hF hK l

lemma integrable_isLip {φ : EI → ℝ} {K : ℝ} (hK : 0 ≤ K) (hφ : FrozenCGMT.Bridge.IsLip φ K) :
    Integrable φ (stdGaussian EI) := by
  have hn : Integrable (fun x : EI => ‖x‖) (stdGaussian EI) := IsGaussian.integrable_id.norm
  refine Integrable.mono' ((integrable_const |φ 0|).add (hn.const_mul K)) (hφ.cont hK).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have := hφ x 0
  rw [sub_zero] at this
  rw [Real.norm_eq_abs]
  show |φ x| ≤ |φ 0| + K * ‖x‖
  linarith [abs_sub_abs_le_abs_sub (φ x) (φ 0)]

/-- **Maurey–Pisier** for Lipschitz functions (by mollification). -/
theorem lintegral_exp_lip_le {φ : EI → ℝ} {K : ℝ} (hK : 0 ≤ K) (hφ : FrozenCGMT.Bridge.IsLip φ K) (l : ℝ) :
    ∫⁻ y, ENNReal.ofReal (exp (l * (φ y - ∫ x, φ x ∂(stdGaussian EI)))) ∂(stdGaussian EI) ≤
      ENNReal.ofReal (exp (l ^ 2 * π ^ 2 * K ^ 2 / 8)) := by
  set μ := stdGaussian EI
  set a := l ^ 2 * π ^ 2 * K ^ 2 / 8
  have hφi := integrable_isLip hK hφ
  have hδ_bd : ∀ δ > 0, ∫⁻ y, ENNReal.ofReal (exp (l * (φ y - ∫ x, φ x ∂μ))) ∂μ ≤
      ENNReal.ofReal (exp (a + 2 * |l| * K * δ)) := fun δ hδ => by
    set ψ := FrozenCGMT.Bridge.molF φ δ
    have hψ1 : ContDiff ℝ 1 ψ := FrozenCGMT.Bridge.contDiff_molF hδ hK hφ
    have hψlip := FrozenCGMT.Bridge.molF_lip hδ hK hφ
    have hψK : ∀ x, ‖fderiv ℝ ψ x‖ ≤ K := fun x =>
      norm_fderiv_le_of_lip' ℝ hK (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact hψlip y x)
    have hψi := integrable_isLip hK hψlip
    have happ : ∀ x, |ψ x - φ x| ≤ K * δ := FrozenCGMT.Bridge.molF_approx hδ hK hφ
    have hmean : |∫ x, ψ x ∂μ - ∫ x, φ x ∂μ| ≤ K * δ := by
      rw [← integral_sub hψi hφi]
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ x, |ψ x - φ x| ∂μ ≤ ∫ _x, K * δ ∂μ := integral_mono (hψi.sub hφi).abs (integrable_const _) happ
        _ = K * δ := by simp
    have hpt : ∀ y, ENNReal.ofReal (exp (l * (φ y - ∫ x, φ x ∂μ))) ≤
        ENNReal.ofReal (exp (2 * |l| * K * δ)) * ENNReal.ofReal (exp (l * (ψ y - ∫ x, ψ x ∂μ))) := fun y => by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
      have h1 : |l * (φ y - ∫ x, φ x ∂μ) - l * (ψ y - ∫ x, ψ x ∂μ)| ≤ |l| * (2 * (K * δ)) := by
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg l)
        have e : φ y - ∫ x, φ x ∂μ - (ψ y - ∫ x, ψ x ∂μ) = -(ψ y - φ y) + (∫ x, ψ x ∂μ - ∫ x, φ x ∂μ) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]; linarith [happ y]
      linarith [(abs_le.1 h1).2]
    calc ∫⁻ y, ENNReal.ofReal (exp (l * (φ y - ∫ x, φ x ∂μ))) ∂μ
        ≤ ∫⁻ y, ENNReal.ofReal (exp (2 * |l| * K * δ)) * ENNReal.ofReal (exp (l * (ψ y - ∫ x, ψ x ∂μ))) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (exp (2 * |l| * K * δ)) * ∫⁻ y, ENNReal.ofReal (exp (l * (ψ y - ∫ x, ψ x ∂μ))) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (exp (2 * |l| * K * δ)) * ENNReal.ofReal (exp a) := by
          gcongr; exact lintegral_exp_centred_le hψ1 hψK hψi l
      _ = ENNReal.ofReal (exp (a + 2 * |l| * K * δ)) := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_comm]
  have hlim : Filter.Tendsto (fun δ : ℝ => ENNReal.ofReal (exp (a + 2 * |l| * K * δ))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (ENNReal.ofReal (exp a))) := by
    have hc : Continuous fun δ : ℝ => ENNReal.ofReal (exp (a + 2 * |l| * K * δ)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have := hc.tendsto 0
    simp only [mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => hδ_bd δ hδ)


section Pi
open FrozenCGMT.Gauss Finset

/-- **Maurey–Pisier on `ℝ^D`** (standard Gaussian vector, Euclidean Lipschitz constant `K`): `F` is integrable and
`E exp(λ(F − EF)) ≤ exp(λ²π²K²/8)`. -/
theorem lintegral_exp_lip_pi {D : ℕ} {F : (Fin D → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ g₁ g₂, |F g₁ - F g₂| ≤ K * √(∑ i : Fin D, (g₁ i - g₂ i) ^ 2)) :
    Continuous F ∧ Integrable F (gaussPi D) ∧ ∀ l : ℝ,
      ∫⁻ g, ENNReal.ofReal (exp (l * (F g - ∫ g', F g' ∂(gaussPi D)))) ∂(gaussPi D) ≤
        ENNReal.ofReal (exp (l ^ 2 * π ^ 2 * K ^ 2 / 8)) := by
  set φ : EuclideanSpace ℝ (Fin D) → ℝ := fun x => F (WithLp.ofLp x)
  have hφ : FrozenCGMT.Bridge.IsLip φ K := fun a b => by
    refine (hF _ _).trans (le_of_eq ?_)
    rw [EuclideanSpace.norm_eq]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hmap : (gaussPi D).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin D)) :=
    map_pi_eq_stdGaussian
  have hm : Measurable (WithLp.toLp 2 : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) := by fun_prop
  have hφc : Continuous φ := hφ.cont hK
  have hφi := integrable_isLip hK hφ
  rw [← hmap] at hφi
  have hFi : Integrable F (gaussPi D) := (integrable_map_measure hφc.aestronglyMeasurable hm.aemeasurable).1 hφi
  refine ⟨hφc.comp (by fun_prop : Continuous (WithLp.toLp 2 : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D))),
    hFi, fun l => ?_⟩
  have hmean : ∫ g', F g' ∂(gaussPi D) = ∫ x, φ x ∂(stdGaussian (EuclideanSpace ℝ (Fin D))) := by
    rw [← hmap, integral_map hm.aemeasurable hφc.aestronglyMeasurable]
  have hmf : Measurable fun x : EuclideanSpace ℝ (Fin D) =>
      ENNReal.ofReal (exp (l * (φ x - ∫ x, φ x ∂(stdGaussian (EuclideanSpace ℝ (Fin D)))))) :=
    ENNReal.measurable_ofReal.comp (continuous_exp.comp (continuous_const.mul
      (hφc.sub continuous_const))).measurable
  rw [hmean]
  have e : ∫⁻ g, ENNReal.ofReal (exp (l * (F g - ∫ x, φ x ∂(stdGaussian (EuclideanSpace ℝ (Fin D)))))) ∂(gaussPi D) =
      ∫⁻ x, ENNReal.ofReal (exp (l * (φ x - ∫ x, φ x ∂(stdGaussian (EuclideanSpace ℝ (Fin D))))))
        ∂((gaussPi D).map (WithLp.toLp 2)) := (lintegral_map hmf hm).symm
  rw [e, hmap]
  exact lintegral_exp_lip_le hK hφ l

/-- **`thm:offshell`, Step 4**, with `c = 3`: for `F_j` `K`-Lipschitz in the Euclidean norm, `j ∈ J` finite,
`E min_j F_j ≥ min_j E F_j − 3K√(log(2|J|))`. -/
theorem expect_min_ge_three {J : Type} [Fintype J] [Nonempty J] {N : ℕ} {K : ℝ} (F : J → (Fin (N + 1) → ℝ) → ℝ)
    (hK : 0 ≤ K) (hF : ∀ j g₁ g₂, |F j g₁ - F j g₂| ≤ K * √(∑ i : Fin (N + 1), (g₁ i - g₂ i) ^ 2)) :
    univ.inf' univ_nonempty (fun j => ∫ g, F j g ∂(gaussPi (N + 1))) - 3 * K * √(log (2 * Fintype.card J)) ≤
      ∫ g, univ.inf' univ_nonempty (fun j => F j g) ∂(gaussPi (N + 1)) := by
  set γ := gaussPi (N + 1)
  have hP := fun j => lintegral_exp_lip_pi hK (hF j)
  set m : J → ℝ := fun j => ∫ g, F j g ∂γ
  set Y : J → (Fin (N + 1) → ℝ) → ℝ := fun j g => m j - F j g
  set L := log (2 * Fintype.card J)
  have hcard : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hL : 0 < L := log_pos (by linarith)
  have hFc : ∀ j, Continuous (F j) := fun j => (hP j).1
  have hFi : ∀ j, Integrable (F j) γ := fun j => (hP j).2.1
  have hYi : ∀ j, Integrable (Y j) γ := fun j => (integrable_const _).sub (hFi j)
  set S : (Fin (N + 1) → ℝ) → ℝ := fun g => univ.sup' univ_nonempty (fun j => Y j g)
  set I : (Fin (N + 1) → ℝ) → ℝ := fun g => univ.inf' univ_nonempty (fun j => F j g)
  have hSc : Continuous S := Continuous.finset_sup'_apply univ_nonempty fun j _ => continuous_const.sub (hFc j)
  have hIc : Continuous I := Continuous.finset_inf'_apply univ_nonempty fun j _ => hFc j
  have hSi : Integrable S γ := by
    refine Integrable.mono' (integrable_finsetSum univ fun j _ => (hYi j).abs) hSc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    obtain ⟨j0, -, hj0⟩ := univ.exists_mem_eq_sup' univ_nonempty (fun j => Y j g)
    rw [Real.norm_eq_abs, show S g = Y j0 g from hj0]
    exact single_le_sum (f := fun j => |Y j g|) (fun _ _ => abs_nonneg _) (mem_univ j0)
  have hIi : Integrable I γ := by
    refine Integrable.mono' (integrable_finsetSum univ fun j _ => (hFi j).abs) hIc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    obtain ⟨j0, -, hj0⟩ := univ.exists_mem_eq_inf' univ_nonempty (fun j => F j g)
    rw [Real.norm_eq_abs, show I g = F j0 g from hj0]
    exact single_le_sum (f := fun j => |F j g|) (fun _ _ => abs_nonneg _) (mem_univ j0)
  set a := π ^ 2 * K ^ 2 / 8
  -- the exponential bound: `l E S ≤ L + l²a` for every `l > 0`
  have hexp : ∀ l > 0, l * ∫ g, S g ∂γ ≤ L + l ^ 2 * a := fun l hl => by
    have h1 : ENNReal.ofReal (exp (∫ g, l * S g ∂γ)) ≤ ∫⁻ g, ENNReal.ofReal (exp (l * S g)) ∂γ :=
      ofReal_exp_integral_le (hSi.const_mul l)
    have h2 : ∀ g, ENNReal.ofReal (exp (l * S g)) ≤ ∑ j, ENNReal.ofReal (exp (l * Y j g)) := fun g => by
      obtain ⟨j0, -, hj0⟩ := univ.exists_mem_eq_sup' univ_nonempty (fun j => Y j g)
      rw [show S g = Y j0 g from hj0]
      exact single_le_sum (f := fun j => ENNReal.ofReal (exp (l * Y j g))) (fun _ _ => zero_le) (mem_univ j0)
    have h3 : ∀ j, ∫⁻ g, ENNReal.ofReal (exp (l * Y j g)) ∂γ ≤ ENNReal.ofReal (exp (l ^ 2 * a)) := fun j => by
      have := (hP j).2.2 (-l)
      have e : ∀ g, l * Y j g = -l * (F j g - ∫ g', F j g' ∂γ) := fun g => by simp only [Y, m]; ring
      simp_rw [e]
      refine this.trans (le_of_eq ?_)
      congr 2; simp only [a]; ring
    have hmeas : ∀ j, Measurable fun g => ENNReal.ofReal (exp (l * Y j g)) := fun j =>
      ENNReal.measurable_ofReal.comp (continuous_exp.comp (continuous_const.mul
        (continuous_const.sub (hFc j)))).measurable
    have h4 : ENNReal.ofReal (exp (l * ∫ g, S g ∂γ)) ≤ ENNReal.ofReal (Fintype.card J * exp (l ^ 2 * a)) := by
      rw [← integral_const_mul]
      refine h1.trans ((lintegral_mono h2).trans ?_)
      rw [lintegral_finsetSum _ fun j _ => hmeas j]
      refine (sum_le_sum fun j _ => h3 j).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
    have h6 := log_le_log (exp_pos _) h5
    rw [log_exp, log_mul (by positivity) (exp_pos _).ne', log_exp] at h6
    have h7 : log (Fintype.card J) ≤ L := log_le_log (by positivity) (by linarith)
    linarith
  have hmax : ∫ g, S g ∂γ ≤ 3 * K * √L := by
    rcases hK.lt_or_eq with hKp | hK0
    · set u := √L
      have hu : 0 < u := sqrt_pos.2 hL
      have huL : u ^ 2 = L := sq_sqrt hL.le
      set l := 3 * u / (π * K)
      have hl : 0 < l := by positivity
      have h := hexp l hl
      have hla : l ^ 2 * a = 9 * u ^ 2 / 8 := by
        simp only [l, a]; field_simp; norm_num
      rw [hla, ← huL] at h
      have hπ : π ≤ 4 := pi_le_four
      have key : (17 / 8) * u ^ 2 ≤ 3 * K * u * l := by
        have e : 3 * K * u * l = 9 * u ^ 2 / π := by simp only [l]; field_simp; ring
        rw [e, le_div_iff₀ pi_pos]
        nlinarith [sq_nonneg u]
      have : l * ∫ g, S g ∂γ ≤ l * (3 * K * u) := by nlinarith
      exact le_of_mul_le_mul_left this hl
    · rw [← hK0]
      simp only [mul_zero, zero_mul]
      by_contra hpos
      push Not at hpos
      have h := hexp ((L + 1) / ∫ g, S g ∂γ) (by positivity)
      have ha : a = 0 := by simp only [a]; rw [← hK0]; ring
      rw [ha, mul_zero, add_zero, div_mul_cancel₀ _ hpos.ne'] at h
      linarith
  -- conclusion
  have hpt : ∀ g, univ.inf' univ_nonempty m - S g ≤ I g := fun g =>
    le_inf' _ _ fun j _ => by
      have h1 := inf'_le m (mem_univ j)
      have h2 := le_sup' (fun j => Y j g) (mem_univ j)
      simp only [Y] at h2
      linarith
  have hint : ∫ g, (univ.inf' univ_nonempty m - S g) ∂γ ≤ ∫ g, I g ∂γ :=
    integral_mono ((integrable_const _).sub hSi) hIi hpt
  rw [integral_sub (integrable_const _) hSi, integral_const] at hint
  simp only [probReal_univ, one_smul] at hint
  show univ.inf' univ_nonempty m - 3 * K * √L ≤ ∫ g, I g ∂γ
  linarith

end Pi

end FrozenCGMT.Static
