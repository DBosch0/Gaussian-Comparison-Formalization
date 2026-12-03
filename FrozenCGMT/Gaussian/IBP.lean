/-
Multivariate Gaussian integration by parts (written from scratch; Mathlib has none).

* `stein_gauss`: `E[g F(g)] = E[F'(g)]` for `g ~ N(0,1)`, with integrability against `N(0,1)`.
* `gaussPi D`: the standard Gaussian on `Fin D → ℝ` (product of `N(0,1)`). It is a Gaussian measure
  (`isGaussian_gaussPi`), so it has all moments (Fernique, `memLp_id`).
* `PolyGrowth`: `|F x| ≤ C (1 + ‖x‖)^m`. Such functions are integrable against `gaussPi D`.
* `gaussian_ibp`: for `F ∈ C¹` with `F` and `∂_i F` of polynomial growth,
  `E[x_i F(x)] = E[∂_i F(x)]`.
-/
import FrozenCGMT.Stein

open MeasureTheory ProbabilityTheory Real

namespace FrozenCGMT.Gauss

/-! ### One dimension, against the Gaussian measure -/

local notation "γ₁" => gaussianReal 0 1

lemma integrable_gauss_iff {g : ℝ → ℝ} :
    Integrable g γ₁ ↔ Integrable (fun x => φ x * g x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun x => by simp [gaussianPDF])]
  simp [toReal_gaussianPDF, φ, smul_eq_mul]

lemma integral_gauss_eq (g : ℝ → ℝ) : ∫ x, g x ∂γ₁ = ∫ x, φ x * g x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; rfl

/-- **Stein's lemma**, integrability against `N(0,1)`. -/
theorem stein_gauss {F F' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x)
    (h1 : Integrable (fun x => x * F x) γ₁) (h2 : Integrable F' γ₁) (h3 : Integrable F γ₁) :
    ∫ x, x * F x ∂γ₁ = ∫ x, F' x ∂γ₁ := by
  rw [integrable_gauss_iff] at h1 h2 h3
  refine stein_lemma hF ?_ ?_ (h3.congr (Filter.Eventually.of_forall fun x => mul_comm _ _))
  · have := h1.neg
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.neg_apply]; ring
  · refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only; ring


/-! ### The standard Gaussian on `Fin D → ℝ` -/

/-- The standard Gaussian measure on `Fin D → ℝ`. -/
noncomputable abbrev gaussPi (D : ℕ) : Measure (Fin D → ℝ) := Measure.pi fun _ => γ₁

lemma gaussPi_eq_map (D : ℕ) :
    gaussPi D = (stdGaussian (EuclideanSpace ℝ (Fin D))).map (EuclideanSpace.equiv (Fin D) ℝ) := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have : (EuclideanSpace.equiv (Fin D) ℝ) ∘ (WithLp.toLp 2) = id := by ext; rfl
  rw [this, Measure.map_id]

instance isGaussian_gaussPi (D : ℕ) : IsGaussian (gaussPi D) := by
  rw [gaussPi_eq_map]; infer_instance

/-- Polynomial growth. -/
def PolyGrowth {E : Type*} [Norm E] (F : E → ℝ) : Prop := ∃ C : ℝ, ∃ m : ℕ, ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ m

lemma one_add_pow_le (a : ℝ) (ha : 0 ≤ a) (m : ℕ) : (1 + a) ^ m ≤ 2 ^ m * (1 + a ^ m) := by
  rcases le_total a 1 with h | h
  · calc (1 + a) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ 2 ^ m * (1 + a ^ m) := by
        have : 0 ≤ a ^ m := pow_nonneg ha m
        nlinarith [pow_pos (two_pos : (0:ℝ) < 2) m]
  · calc (1 + a) ^ m ≤ (2 * a) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * a ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (1 + a ^ m) := by nlinarith [pow_pos (two_pos : (0:ℝ) < 2) m]

lemma integrable_one_add_norm_pow (D m : ℕ) :
    Integrable (fun x : Fin D → ℝ => (1 + ‖x‖) ^ m) (gaussPi D) := by
  have hm : Integrable (fun x : Fin D → ℝ => ‖x‖ ^ m) (gaussPi D) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · exact (IsGaussian.memLp_id (gaussPi D) m (by simp)).integrable_norm_pow h.ne'
  refine Integrable.mono' ((integrable_const 1).add hm |>.const_mul (2 ^ m))
    (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_add_pow_le _ (norm_nonneg x) m

lemma PolyGrowth.integrable {D : ℕ} {F : (Fin D → ℝ) → ℝ} (hF : PolyGrowth F)
    (hm : AEStronglyMeasurable F (gaussPi D)) : Integrable F (gaussPi D) := by
  obtain ⟨C, m, h⟩ := hF
  exact Integrable.mono' ((integrable_one_add_norm_pow D m).const_mul C) hm
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)

lemma PolyGrowth.mul_coord {D : ℕ} {F : (Fin D → ℝ) → ℝ} (hF : PolyGrowth F) (i : Fin D) :
    PolyGrowth (fun x => x i * F x) := by
  obtain ⟨C, m, h⟩ := hF
  refine ⟨|C|, m + 1, fun x => ?_⟩
  have hxi : |x i| ≤ 1 + ‖x‖ := by
    have := norm_le_pi_norm x i; rw [Real.norm_eq_abs] at this; linarith [norm_nonneg x]
  have h1 : 0 ≤ 1 + ‖x‖ := by positivity
  rw [abs_mul, pow_succ]
  calc |x i| * |F x| ≤ (1 + ‖x‖) * (C * (1 + ‖x‖) ^ m) :=
        mul_le_mul hxi (h x) (abs_nonneg _) h1
    _ ≤ (1 + ‖x‖) * (|C| * (1 + ‖x‖) ^ m) := by
        gcongr; exact le_abs_self C
    _ = |C| * ((1 + ‖x‖) ^ m * (1 + ‖x‖)) := by ring

/-! ### Multivariate integration by parts -/

/-- The partial derivative `∂_i F`. -/
noncomputable def pd {D : ℕ} (F : (Fin D → ℝ) → ℝ) (i : Fin D) (x : Fin D → ℝ) : ℝ :=
  fderiv ℝ F x (Pi.single i 1)

lemma insertNth_affine {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    (Fin.insertNth i t y : Fin (n + 1) → ℝ) = Fin.insertNth i 0 y + t • Pi.single i 1 := by
  ext j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · simp
  · simp [Fin.insertNth_apply_succAbove, Pi.single_apply, Fin.succAbove_ne]

lemma hasDerivAt_insertNth {n : ℕ} {F : (Fin (n + 1) → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (i : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun t => F (Fin.insertNth i t y)) (pd F i (Fin.insertNth i t y)) t := by
  have hl : HasDerivAt (fun t : ℝ => (Fin.insertNth i 0 y : Fin (n + 1) → ℝ) + t • Pi.single i 1)
      (Pi.single i 1) t := by
    simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1:ℝ) : Fin (n + 1) → ℝ)).const_add
      (Fin.insertNth i 0 y : Fin (n + 1) → ℝ)
  have := (hF _).hasFDerivAt.comp_hasDerivAt t hl
  simp only [Function.comp_def] at this
  convert this using 1
  · ext t; rw [insertNth_affine]
  · rw [insertNth_affine]; rfl

/-- **Gaussian integration by parts** on `ℝ^{n+1}`: `E[x_i F(x)] = E[∂_i F(x)]`. -/
theorem gaussian_ibp {n : ℕ} (i : Fin (n + 1)) {F : (Fin (n + 1) → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    (hg : PolyGrowth F) (hg' : PolyGrowth (pd F i)) :
    ∫ x, x i * F x ∂(gaussPi (n + 1)) = ∫ x, pd F i x ∂(gaussPi (n + 1)) := by
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hcF : Continuous F := hF.continuous
  have hcF' : Continuous (pd F i) :=
    (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp : MeasurePreserving e (gaussPi (n + 1)) ((gaussianReal 0 1).prod (gaussPi n)) :=
    measurePreserving_piFinSuccAbove (fun _ => γ₁) i
  have hsymm : ∀ z : ℝ × (Fin n → ℝ), e.symm z = Fin.insertNth i z.1 z.2 := fun z => rfl
  have he : ∀ x, (e x).1 = x i := fun x => rfl
  -- the three integrands on the product
  let g1 : ℝ × (Fin n → ℝ) → ℝ := fun z => z.1 * F (e.symm z)
  let g2 : ℝ × (Fin n → ℝ) → ℝ := fun z => pd F i (e.symm z)
  let g3 : ℝ × (Fin n → ℝ) → ℝ := fun z => F (e.symm z)
  have tr : ∀ g : ℝ × (Fin n → ℝ) → ℝ, Integrable (g ∘ e) (gaussPi (n + 1)) →
      Integrable g ((gaussianReal 0 1).prod (gaussPi n)) := fun g h =>
    (hmp.integrable_comp_emb e.measurableEmbedding).mp h
  have i1 : Integrable g1 ((gaussianReal 0 1).prod (gaussPi n)) := tr _ <| by
    refine ((hg.mul_coord i).integrable (by fun_prop)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp [g1, he]
  have i2 : Integrable g2 ((gaussianReal 0 1).prod (gaussPi n)) := tr _ <| by
    refine (hg'.integrable hcF'.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun x => ?_)
    simp [g2]
  have i3 : Integrable g3 ((gaussianReal 0 1).prod (gaussPi n)) := tr _ <| by
    refine (hg.integrable hcF.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun x => ?_)
    simp [g3]
  have L : ∫ x, x i * F x ∂(gaussPi (n + 1)) = ∫ z, g1 z ∂((gaussianReal 0 1).prod (gaussPi n)) := by
    rw [← hmp.integral_comp' g1]; simp [g1, he]
  have R : ∫ x, pd F i x ∂(gaussPi (n + 1)) = ∫ z, g2 z ∂((gaussianReal 0 1).prod (gaussPi n)) := by
    rw [← hmp.integral_comp' g2]; simp [g2]
  rw [L, R, integral_prod_symm _ i1, integral_prod_symm _ i2]
  refine integral_congr_ae ?_
  filter_upwards [i1.prod_left_ae, i2.prod_left_ae, i3.prod_left_ae] with y h1 h2 h3
  simp only [g1, g2, g3, hsymm] at h1 h2 h3 ⊢
  exact stein_gauss (hasDerivAt_insertNth hd i y) h1 h2 h3

end FrozenCGMT.Gauss
