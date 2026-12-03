/-
**Gaussian interpolation and Kahane's comparison inequality** (the analytic core of Gordon's inequality,
`lem:gedge`, `prop:Scrit`).

For `X = A g` and `Y = B h` with `g, h` independent standard Gaussians on `ℝ^{n+1}`, put
`Z_θ = sin θ · X + cos θ · Y`, so `Z_0 = Y` and `Z_{π/2} = X`. For `F ∈ C²` with `F`, `∂F`, `∂²F` of polynomial
growth, integration by parts in `g` and in `h` gives (`hasDerivAt_interp`)
  `d/dθ E F(Z_θ) = sin θ cos θ · E Σ_{a,b} (AAᵀ − BBᵀ)_{ab} ∂_a∂_b F(Z_θ)`.
Hence **Kahane's inequality** (`kahane`): if `Σ_{a,b} (AAᵀ − BBᵀ)_{ab} ∂_a∂_b F ≥ 0` everywhere, then
`E F(Y) ≤ E F(X)`; and **Gordon's comparison for smooth test functions** (`gordon_smooth`): under Gordon's covariance
conditions and the sign pattern of the mixed partials of a smoothed `min_i max_j`, `E F(X) ≤ E F(Y)`.
-/
import FrozenCGMT.Gaussian.Correlated

open MeasureTheory ProbabilityTheory Real Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

variable {n m : ℕ}

local notation "Ed" => Fin (n + 1) → ℝ
local notation "Pr" => (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)

/-- The interpolation `Z_θ = sin θ · A g + cos θ · B h`. -/
noncomputable def interpZ (A B : Matrix (Fin m) (Fin (n + 1)) ℝ) (θ : ℝ) (p : Pr) : (Fin m → ℝ) :=
  Real.sin θ • (A *ᵥ p.1) + Real.cos θ • (B *ᵥ p.2)

lemma continuous_interpZ (A B : Matrix (Fin m) (Fin (n + 1)) ℝ) (θ : ℝ) : Continuous (interpZ A B θ) := by
  unfold interpZ
  have h1 : Continuous fun p : Pr => A *ᵥ p.1 := (Lmat A).continuous.comp continuous_fst
  have h2 : Continuous fun p : Pr => B *ᵥ p.2 := (Lmat B).continuous.comp continuous_snd
  fun_prop

lemma norm_interpZ_le (A B : Matrix (Fin m) (Fin (n + 1)) ℝ) (θ : ℝ) (p : Pr) :
    ‖interpZ A B θ p‖ ≤ (‖Lmat A‖ + ‖Lmat B‖) * (1 + ‖p‖) := by
  unfold interpZ
  have hA : ‖A *ᵥ p.1‖ ≤ ‖Lmat A‖ * ‖p‖ := by
    rw [← Lmat_apply]
    exact ((Lmat A).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _))
  have hB : ‖B *ᵥ p.2‖ ≤ ‖Lmat B‖ * ‖p‖ := by
    rw [← Lmat_apply]
    exact ((Lmat B).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _))
  have hs : ‖Real.sin θ • (A *ᵥ p.1)‖ ≤ ‖A *ᵥ p.1‖ := by
    rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using abs_sin_le_one θ)
  have hc : ‖Real.cos θ • (B *ᵥ p.2)‖ ≤ ‖B *ᵥ p.2‖ := by
    rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using abs_cos_le_one θ)
  have := norm_add_le (Real.sin θ • (A *ᵥ p.1)) (Real.cos θ • (B *ᵥ p.2))
  nlinarith [norm_nonneg (Lmat A), norm_nonneg (Lmat B), norm_nonneg p]

lemma PolyGrowth.comp_interpZ {F : (Fin m → ℝ) → ℝ} (hF : PolyGrowth F) (A B : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (θ : ℝ) : PolyGrowth (fun p : Pr => F (interpZ A B θ p)) :=
  hF.comp (norm_interpZ_le A B θ)

lemma hasDerivAt_interpZ (A B : Matrix (Fin m) (Fin (n + 1)) ℝ) (θ : ℝ) (p : Pr) :
    HasDerivAt (fun θ => interpZ A B θ p)
      (Real.cos θ • (A *ᵥ p.1) - Real.sin θ • (B *ᵥ p.2)) θ := by
  unfold interpZ
  have := ((Real.hasDerivAt_sin θ).smul_const (A *ᵥ p.1)).add
    ((Real.hasDerivAt_cos θ).smul_const (B *ᵥ p.2))
  convert this using 1
  rw [neg_smul, sub_eq_add_neg]

lemma interpZ_fst (A B : Matrix (Fin m) (Fin (n + 1)) ℝ) (θ : ℝ) (x y : Ed) (t : ℝ) (i : Fin (n + 1)) :
    interpZ A B θ (x + t • Pi.single i 1, y) =
      interpZ A B θ (x, y) + t • (Real.sin θ • (A *ᵥ Pi.single i 1)) := by
  simp only [interpZ, mulVec_add, mulVec_smul]; module

lemma interpZ_snd (A B : Matrix (Fin m) (Fin (n + 1)) ℝ) (θ : ℝ) (x y : Ed) (t : ℝ) (i : Fin (n + 1)) :
    interpZ A B θ (x, y + t • Pi.single i 1) =
      interpZ A B θ (x, y) + t • (Real.cos θ • (B *ᵥ Pi.single i 1)) := by
  simp only [interpZ, mulVec_add, mulVec_smul]; module

lemma integral_comp_snd {D : ℕ} (g : (Fin D → ℝ) → ℝ) :
    ∫ p, g p.2 ∂(gaussProd D) = ∫ x, g x ∂(gaussPi D) := by
  simp [gaussProd, integral_fun_snd]

/-- The contracted Hessian `Σ_{a,b} (AAᵀ − BBᵀ)_{ab} ∂_a∂_b F(z)`, with `(AAᵀ)_{ab} = Σ_i A_{ai} A_{bi}`. -/
noncomputable def hessC (A B : Matrix (Fin m) (Fin (n + 1)) ℝ) (F : (Fin m → ℝ) → ℝ) (z : (Fin m → ℝ)) : ℝ :=
  ∑ a, ∑ b, (∑ i, (A a i * A b i - B a i * B b i)) * pd (pd F a) b z

lemma hessC_eq (A B : Matrix (Fin m) (Fin (n + 1)) ℝ) (F : (Fin m → ℝ) → ℝ) (z : Fin m → ℝ) :
    hessC A B F z = ∑ a, ∑ b, ((A * Aᵀ) a b - (B * Bᵀ) a b) * pd (pd F a) b z := by
  unfold hessC
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  rfl

section Interp

variable {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (h0 : PolyGrowth F)
  (h1 : ∀ a, PolyGrowth (pd F a)) (h2 : ∀ a b, PolyGrowth (pd (pd F a) b))
  (A B : Matrix (Fin m) (Fin (n + 1)) ℝ)

include hF h0 h1 h2 in
/-- **The Gaussian interpolation identity**:
`d/dθ E F(Z_θ) = sin θ cos θ · E Σ_{a,b} (AAᵀ − BBᵀ)_{ab} ∂_a∂_b F(Z_θ)`. -/
theorem hasDerivAt_interp (θ : ℝ) :
    HasDerivAt (fun θ => ∫ p, F (interpZ A B θ p) ∂(gaussProd (n + 1)))
      (Real.sin θ * Real.cos θ * ∫ p, hessC A B F (interpZ A B θ p) ∂(gaussProd (n + 1))) θ := by
  -- regularity
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hpcd : ∀ a, ContDiff ℝ 1 (pd F a) := fun a =>
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hpd : ∀ a, Differentiable ℝ (pd F a) := fun a => (hpcd a).differentiable (by norm_num)
  have hpc : ∀ a, Continuous (pd F a) := fun a => (hpcd a).continuous
  have hp2c : ∀ a b, Continuous (pd (pd F a) b) := fun a b =>
    ((hpcd a).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hZc := continuous_interpZ A B
  set ν := gaussProd (n + 1)
  let H : Fin m → ℝ → Pr → ℝ := fun a θ p => pd F a (interpZ A B θ p)
  let Kf : Fin m → Fin m → ℝ → Pr → ℝ := fun a b θ p => pd (pd F a) b (interpZ A B θ p)
  let F' : ℝ → Pr → ℝ := fun θ p =>
    ∑ a, (Real.cos θ * (A *ᵥ p.1) a - Real.sin θ * (B *ᵥ p.2) a) * H a θ p
  have gH : ∀ a θ, PolyGrowth (H a θ) := fun a θ => (h1 a).comp_interpZ A B θ
  have gK : ∀ a b θ, PolyGrowth (Kf a b θ) := fun a b θ => (h2 a b).comp_interpZ A B θ
  have cH : ∀ a θ, Continuous (H a θ) := fun a θ => (hpc a).comp (hZc θ)
  have cK : ∀ a b θ, Continuous (Kf a b θ) := fun a b θ => (hp2c a b).comp (hZc θ)
  have iK : ∀ a b θ, Integrable (Kf a b θ) ν := fun a b θ => integrable_gp (gK a b θ) (cK a b θ)
  have iH1 : ∀ a i θ, Integrable (fun p : Pr => p.1 i * H a θ p) ν := fun a i θ =>
    integrable_gp ((polyGrowth_fst_coord i).mul (gH a θ)) (by have := cH a θ; fun_prop)
  have iH2 : ∀ a i θ, Integrable (fun p : Pr => p.2 i * H a θ p) ν := fun a i θ =>
    integrable_gp ((polyGrowth_snd_coord i).mul (gH a θ)) (by have := cH a θ; fun_prop)
  -- pointwise derivative
  have dpt : ∀ p : Pr, ∀ θ, HasDerivAt (fun θ => F (interpZ A B θ p)) (F' θ p) θ := by
    intro p θ
    have := (hd _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_interpZ A B θ p)
    refine this.congr_deriv ?_
    rw [fderiv_apply_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, H]
  -- domination
  choose C mm hC using h1
  set Kz := ‖Lmat A‖ + ‖Lmat B‖
  have hZb : ∀ a θ p, |H a θ p| ≤ C a * (1 + Kz * (1 + ‖p‖)) ^ mm a := fun a θ p => by
    refine (hC a _).trans (mul_le_mul_of_nonneg_left ?_ (PolyGrowth.C_nonneg (hC a)))
    exact pow_le_pow_left₀ (by positivity) (by linarith [norm_interpZ_le A B θ p]) _
  have hmv : ∀ (M : Matrix (Fin m) (Fin (n + 1)) ℝ) (v : Ed) a, |(M *ᵥ v) a| ≤ ∑ i, |M a i| * |v i| :=
    fun M v a => by
      simp only [mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      simp [abs_mul]
  let bd : Pr → ℝ := fun p => ∑ a, ((∑ i, |A a i| * |p.1 i|) + (∑ i, |B a i| * |p.2 i|)) *
    (C a * (1 + Kz * (1 + ‖p‖)) ^ mm a)
  have ibd : Integrable bd ν := by
    refine integrable_gp (PolyGrowth.sum _ fun a => ?_) (by fun_prop)
    refine ((PolyGrowth.sum _ fun i => ((polyGrowth_fst_coord i).abs).const_mul _).add
      (PolyGrowth.sum _ fun i => ((polyGrowth_snd_coord i).abs).const_mul _)).mul
      (PolyGrowth.const_mul (PolyGrowth.pow ?_ _) _)
    exact (polyGrowth_const 1).add (((polyGrowth_const 1).add polyGrowth_norm).const_mul Kz)
  have hbd : ∀ θ p, ‖F' θ p‖ ≤ bd p := by
    intro θ p
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    have s1 := abs_sin_le_one θ; have c1 := abs_cos_le_one θ
    rw [abs_mul]
    refine mul_le_mul ?_ (hZb a θ p) (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e1 := hmv A p.1 a; have e2 := hmv B p.2 a
    have := mul_le_mul c1 e1 (abs_nonneg _) zero_le_one
    have := mul_le_mul s1 e2 (abs_nonneg _) zero_le_one
    linarith
  have hF'm : ∀ θ, AEStronglyMeasurable (F' θ) ν := fun θ => by
    have hA : Continuous fun p : Pr => A *ᵥ p.1 := (Lmat A).continuous.comp continuous_fst
    have hB : Continuous fun p : Pr => B *ᵥ p.2 := (Lmat B).continuous.comp continuous_snd
    refine (continuous_finsetSum _ fun a _ => ?_).aestronglyMeasurable
    have := cH a θ
    exact ((continuous_const.mul ((continuous_apply a).comp hA)).sub
      (continuous_const.mul ((continuous_apply a).comp hB))).mul this
  have dh : HasDerivAt (fun θ => ∫ p, F (interpZ A B θ p) ∂ν) (∫ p, F' θ p ∂ν) θ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun θ => (hd.continuous.comp (hZc θ)).aestronglyMeasurable)
      (integrable_gp (h0.comp_interpZ A B θ) (hd.continuous.comp (hZc θ)))
      (hF'm θ) (Filter.Eventually.of_forall fun p θ _ => hbd θ p) ibd
      (Filter.Eventually.of_forall fun p θ _ => dpt p θ)).2
  -- integration by parts
  have dpd : ∀ a (z v : (Fin m → ℝ)), fderiv ℝ (pd F a) z v = ∑ b, v b * pd (pd F a) b z :=
    fun a z v => fderiv_apply_eq_sum z v
  have IB1 : ∀ a i, ∫ p, p.1 i * H a θ p ∂ν =
      Real.sin θ * ∑ b, A b i * ∫ p, Kf a b θ p ∂ν := by
    intro a i
    rw [Finset.mul_sum]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun b _ => ((iK a b θ).const_mul _).const_mul _]
    refine ibp_fst i (H := H a θ) (Hi := fun p => ∑ b, Real.sin θ * (A b i * Kf a b θ p))
      (fun y => ?_) (fun x y => ?_) (gH a θ)
      (PolyGrowth.sum _ fun b => ((gK a b θ).const_mul _).const_mul _) (cH a θ)
      (continuous_finsetSum _ fun b _ => by have := cK a b θ; fun_prop)
    · simp only [H, interpZ]
      exact (hpcd a).comp (by
        have h1 : ContDiff ℝ 1 fun x : Ed => A *ᵥ x := (Lmat A).contDiff
        exact (h1.const_smul _).add contDiff_const)
    · have B' := hasDerivAt_line (hpd a (interpZ A B θ (x, y))) (Real.sin θ • (A *ᵥ Pi.single i 1))
      convert B' using 1
      · funext t; simp only [H, interpZ_fst]
      · rw [dpd]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Kf, Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply]
        ring
  have IB2 : ∀ a i, ∫ p, p.2 i * H a θ p ∂ν =
      Real.cos θ * ∑ b, B b i * ∫ p, Kf a b θ p ∂ν := by
    intro a i
    rw [Finset.mul_sum]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun b _ => ((iK a b θ).const_mul _).const_mul _]
    refine ibp_snd i (H := H a θ) (Hi := fun p => ∑ b, Real.cos θ * (B b i * Kf a b θ p))
      (fun x => ?_) (fun x y => ?_) (gH a θ)
      (PolyGrowth.sum _ fun b => ((gK a b θ).const_mul _).const_mul _) (cH a θ)
      (continuous_finsetSum _ fun b _ => by have := cK a b θ; fun_prop)
    · simp only [H, interpZ]
      exact (hpcd a).comp (by
        have h1 : ContDiff ℝ 1 fun y : Ed => B *ᵥ y := (Lmat B).contDiff
        exact contDiff_const.add (h1.const_smul _))
    · have B' := hasDerivAt_line (hpd a (interpZ A B θ (x, y))) (Real.cos θ • (B *ᵥ Pi.single i 1))
      convert B' using 1
      · funext t; simp only [H, interpZ_snd]
      · rw [dpd]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Kf, Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply]
        ring
  -- assemble
  convert dh using 1
  have eF' : ∀ p, F' θ p = ∑ a, ∑ i, (Real.cos θ * A a i * (p.1 i * H a θ p) -
      Real.sin θ * B a i * (p.2 i * H a θ p)) := fun p => by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have iT : ∀ a i, Integrable (fun p : Pr => Real.cos θ * A a i * (p.1 i * H a θ p) -
      Real.sin θ * B a i * (p.2 i * H a θ p)) ν := fun a i =>
    ((iH1 a i θ).const_mul _).sub ((iH2 a i θ).const_mul _)
  rw [integral_congr_ae (Filter.Eventually.of_forall eF'),
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => iT a i]
  have eH : ∀ p, hessC A B F (interpZ A B θ p) =
      ∑ a, ∑ b, (∑ i, (A a i * A b i - B a i * B b i)) * Kf a b θ p := fun p => rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall eH),
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (iK a b θ).const_mul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun i _ => iT a i,
    integral_finsetSum _ fun b _ => (iK a b θ).const_mul _, Finset.mul_sum]
  have eT : ∀ i, ∫ p, (Real.cos θ * A a i * (p.1 i * H a θ p) - Real.sin θ * B a i * (p.2 i * H a θ p)) ∂ν =
      ∑ b, Real.sin θ * Real.cos θ * ((A a i * A b i - B a i * B b i) * ∫ p, Kf a b θ p ∂ν) := fun i => by
    rw [integral_sub ((iH1 a i θ).const_mul _) ((iH2 a i θ).const_mul _), integral_const_mul,
      integral_const_mul, IB1, IB2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have eK : ∀ b, ∫ p, (∑ i, (A a i * A b i - B a i * B b i)) * Kf a b θ p ∂ν =
      (∑ i, (A a i * A b i - B a i * B b i)) * ∫ p, Kf a b θ p ∂ν := fun b => integral_const_mul _ _
  rw [Finset.sum_congr rfl fun i _ => eT i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eK, ← Finset.mul_sum, Finset.sum_mul]

include hF h0 h1 h2 in
/-- **Kahane's comparison inequality.** If `Σ_{a,b} (AAᵀ − BBᵀ)_{ab} ∂_a∂_b F ≥ 0` everywhere, then
`E F(B h) ≤ E F(A g)` for `g, h` standard Gaussian. -/
theorem kahane (hsign : ∀ z, 0 ≤ hessC A B F z) :
    ∫ x, F (B *ᵥ x) ∂(gaussPi (n + 1)) ≤ ∫ x, F (A *ᵥ x) ∂(gaussPi (n + 1)) := by
  set h : ℝ → ℝ := fun θ => ∫ p, F (interpZ A B θ p) ∂(gaussProd (n + 1))
  have dh := hasDerivAt_interp hF h0 h1 h2 A B
  have hc : Continuous fun z => hessC A B F z := by
    have hpcd : ∀ a, ContDiff ℝ 1 (pd F a) := fun a =>
      (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    unfold hessC
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_const.mul (((hpcd a).continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have mono : MonotoneOn h (Set.Icc 0 (π / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (π / 2))
      (fun θ _ => (dh θ).continuousAt.continuousWithinAt)
      (fun θ _ => (dh θ).hasDerivWithinAt) fun θ hθ => ?_
    rw [interior_Icc] at hθ
    have hs : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
    have hco : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
    exact mul_nonneg (mul_nonneg hs hco) (integral_nonneg fun p => hsign _)
  have key := mono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity : (0:ℝ) ≤ π / 2)
  have e0 : h 0 = ∫ x, F (B *ᵥ x) ∂(gaussPi (n + 1)) := by
    simp only [h, interpZ, Real.sin_zero, Real.cos_zero, zero_smul, one_smul, zero_add]
    exact integral_comp_snd (fun x => F (B *ᵥ x))
  have e1 : h (π / 2) = ∫ x, F (A *ᵥ x) ∂(gaussPi (n + 1)) := by
    simp only [h, interpZ, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_smul, one_smul, add_zero]
    exact integral_comp_fst (fun x => F (A *ᵥ x))
  rw [← e0, ← e1]; exact key

include hF h0 h1 h2 in
/-- **Gordon's comparison for smooth test functions.** Index the coordinates by `a : Fin m` with a row label
`r a`. Let `X = A g`, `Y = B g` with equal variances, `E X_a X_b ≥ E Y_a Y_b` for distinct `a, b` in the same row
and `E X_a X_b ≤ E Y_a Y_b` for `a, b` in different rows (Gordon's conditions). If `∂_a∂_b F ≤ 0` for distinct
`a, b` in the same row and `∂_a∂_b F ≥ 0` for different rows (the sign pattern of a smoothed `min_i max_j`),
then `E F(X) ≤ E F(Y)`. -/
theorem gordon_smooth {ι : Type*} (r : Fin m → ι)
    (hdiag : ∀ a, ∑ i, A a i * A a i = ∑ i, B a i * B a i)
    (hsame : ∀ a b, a ≠ b → r a = r b → ∑ i, B a i * B b i ≤ ∑ i, A a i * A b i)
    (hdiff : ∀ a b, r a ≠ r b → ∑ i, A a i * A b i ≤ ∑ i, B a i * B b i)
    (hFs : ∀ z a b, a ≠ b → r a = r b → pd (pd F a) b z ≤ 0)
    (hFd : ∀ z a b, r a ≠ r b → 0 ≤ pd (pd F a) b z) :
    ∫ x, F (A *ᵥ x) ∂(gaussPi (n + 1)) ≤ ∫ x, F (B *ᵥ x) ∂(gaussPi (n + 1)) := by
  refine kahane hF h0 h1 h2 B A fun z => ?_
  unfold hessC
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  rw [Finset.sum_sub_distrib]
  by_cases hab : a = b
  · subst hab; rw [hdiag a, sub_self, zero_mul]
  by_cases hr : r a = r b
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hsame a b hab hr]) (hFs z a b hab hr)
  · exact mul_nonneg (by linarith [hdiff a b hr]) (hFd z a b hr)

end Interp

end FrozenCGMT.Gauss
