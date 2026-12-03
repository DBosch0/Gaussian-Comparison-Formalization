/-
Gaussian Poincaré inequality on `ℝ^D` (written from scratch), by rotation interpolation:
`h(θ) = E[F(X) F(cos θ X + sin θ Y)]` for independent standard `X, Y`. Integration by parts in `X` and
in `Y` gives `h'(θ) = -sin θ E[∇F(X)·∇F(Z_θ)]`, so
`Var F = h(0) - h(π/2) = ∫₀^{π/2} sin θ E[∇F(X)·∇F(Z_θ)] dθ ≤ E‖∇F‖²`
by Cauchy–Schwarz, because `Z_θ` is again standard Gaussian (rotation invariance).

Hypotheses: `F ∈ C²` with `F`, `∂_a F`, `∂_a∂_b F` of polynomial growth. Every use in Paper I is
of this kind, since `x_s` is `C³`. The textbook statement (`C¹`) is not needed.
-/
import FrozenCGMT.Gaussian.IBP

open MeasureTheory ProbabilityTheory Real

namespace FrozenCGMT.Gauss

/-! ### Polynomial growth: algebra -/

section PG

variable {E : Type*} [SeminormedAddCommGroup E]

lemma PolyGrowth.C_nonneg {F : E → ℝ} {C : ℝ} {m : ℕ} (h : ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ m) :
    0 ≤ C := by
  have := (abs_nonneg _).trans (h 0)
  simpa using this

lemma PolyGrowth.mono_pow {F : E → ℝ} {C : ℝ} {m m' : ℕ} (hm : m ≤ m')
    (h : ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ m) : ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ m' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [norm_nonneg x]) hm) (PolyGrowth.C_nonneg h))

lemma PolyGrowth.add {F G : E → ℝ} (hF : PolyGrowth F) (hG : PolyGrowth G) :
    PolyGrowth (fun x => F x + G x) := by
  obtain ⟨C, m, h⟩ := hF; obtain ⟨C', m', h'⟩ := hG
  refine ⟨C + C', max m m', fun x => ?_⟩
  have a := PolyGrowth.mono_pow (le_max_left m m') h x
  have b := PolyGrowth.mono_pow (le_max_right m m') h' x
  calc |F x + G x| ≤ |F x| + |G x| := abs_add_le _ _
    _ ≤ _ := by linarith

lemma PolyGrowth.mul {F G : E → ℝ} (hF : PolyGrowth F) (hG : PolyGrowth G) :
    PolyGrowth (fun x => F x * G x) := by
  obtain ⟨C, m, h⟩ := hF; obtain ⟨C', m', h'⟩ := hG
  refine ⟨C * C', m + m', fun x => ?_⟩
  rw [abs_mul, pow_add]
  calc |F x| * |G x| ≤ (C * (1 + ‖x‖) ^ m) * (C' * (1 + ‖x‖) ^ m') :=
        mul_le_mul (h x) (h' x) (abs_nonneg _) (le_trans (abs_nonneg _) (h x))
    _ = _ := by ring

lemma PolyGrowth.const_mul {F : E → ℝ} (hF : PolyGrowth F) (c : ℝ) :
    PolyGrowth (fun x => c * F x) := by
  obtain ⟨C, m, h⟩ := hF
  refine ⟨|c| * C, m, fun x => ?_⟩
  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg c)

lemma PolyGrowth.sum {ι : Type*} (s : Finset ι) {F : ι → E → ℝ} (hF : ∀ i, PolyGrowth (F i)) :
    PolyGrowth (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, fun x => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a).add ih

lemma polyGrowth_norm : PolyGrowth (fun x : E => ‖x‖) :=
  ⟨1, 1, fun x => by rw [abs_of_nonneg (norm_nonneg x)]; simp⟩

/-- Composition with a map of linear growth `‖g x‖ ≤ K(1+‖x‖)`. -/
lemma PolyGrowth.comp {E' : Type*} [SeminormedAddCommGroup E'] {F : E' → ℝ} (hF : PolyGrowth F)
    {g : E → E'} {K : ℝ} (hg : ∀ x, ‖g x‖ ≤ K * (1 + ‖x‖)) : PolyGrowth (fun x => F (g x)) := by
  obtain ⟨C, m, h⟩ := hF
  have hC := PolyGrowth.C_nonneg h
  refine ⟨C * (1 + |K|) ^ m, m, fun x => ?_⟩
  have h1 : 1 + ‖g x‖ ≤ (1 + |K|) * (1 + ‖x‖) := by
    have := hg x
    have : K * (1 + ‖x‖) ≤ |K| * (1 + ‖x‖) :=
      mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    nlinarith [norm_nonneg x, abs_nonneg K]
  calc |F (g x)| ≤ C * (1 + ‖g x‖) ^ m := h _
    _ ≤ C * ((1 + |K|) * (1 + ‖x‖)) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 m) hC
    _ = _ := by rw [mul_pow]; ring

end PG

/-! ### The product Gaussian `ν = μ ⊗ μ` -/

/-- Two independent standard Gaussians on `ℝ^D`. -/
noncomputable abbrev gaussProd (D : ℕ) : Measure ((Fin D → ℝ) × (Fin D → ℝ)) :=
  (gaussPi D).prod (gaussPi D)

section Prod

variable {D : ℕ}

local notation "μD" => gaussPi D
local notation "Pr" => (Fin D → ℝ) × (Fin D → ℝ)

lemma one_add_norm_prod_le (p : Pr) : 1 + ‖p‖ ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) := by
  rw [Prod.norm_def]
  have := norm_nonneg p.1; have := norm_nonneg p.2
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

lemma integrable_one_add_norm_pow_prod (m : ℕ) :
    Integrable (fun p : Pr => (1 + ‖p‖) ^ m) ((gaussPi D).prod (gaussPi D)) := by
  have hi := (integrable_one_add_norm_pow D m).mul_prod (integrable_one_add_norm_pow D m)
  refine Integrable.mono' hi (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (one_add_norm_prod_le p) m

lemma PolyGrowth.integrable_prod {F : Pr → ℝ} (hF : PolyGrowth F)
    (hm : AEStronglyMeasurable F ((gaussPi D).prod (gaussPi D))) : Integrable F ((gaussPi D).prod (gaussPi D)) := by
  obtain ⟨C, m, h⟩ := hF
  exact Integrable.mono' ((integrable_one_add_norm_pow_prod m).const_mul C) hm
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)

/-- Slices of a polynomially growing function. -/
lemma PolyGrowth.slice_fst {F : Pr → ℝ} (hF : PolyGrowth F) (y : Fin D → ℝ) :
    PolyGrowth (fun x => F (x, y)) := by
  obtain ⟨C, m, h⟩ := hF
  have hC := PolyGrowth.C_nonneg h
  refine ⟨C * (1 + ‖y‖) ^ m, m, fun x => ?_⟩
  calc |F (x, y)| ≤ C * (1 + ‖(x, y)‖) ^ m := h _
    _ ≤ C * ((1 + ‖x‖) * (1 + ‖y‖)) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (one_add_norm_prod_le _) m) hC
    _ = _ := by rw [mul_pow]; ring

lemma PolyGrowth.slice_snd {F : Pr → ℝ} (hF : PolyGrowth F) (x : Fin D → ℝ) :
    PolyGrowth (fun y => F (x, y)) := by
  obtain ⟨C, m, h⟩ := hF
  have hC := PolyGrowth.C_nonneg h
  refine ⟨C * (1 + ‖x‖) ^ m, m, fun y => ?_⟩
  calc |F (x, y)| ≤ C * (1 + ‖(x, y)‖) ^ m := h _
    _ ≤ C * ((1 + ‖x‖) * (1 + ‖y‖)) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (one_add_norm_prod_le _) m) hC
    _ = _ := by rw [mul_pow]; ring

end Prod


/-! ### Directional derivatives and partial derivatives -/

section Dir

variable {D : ℕ}

lemma hasDerivAt_line {G : (Fin D → ℝ) → ℝ} (hG : DifferentiableAt ℝ G z) (v : Fin D → ℝ) :
    HasDerivAt (fun t : ℝ => G (z + t • v)) (fderiv ℝ G z v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have := (by simpa using hG : DifferentiableAt ℝ G (z + (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) hl
  simpa [Function.comp_def] using this

lemma pd_eq_of_hasDerivAt {G : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ} (hG : DifferentiableAt ℝ G x)
    (i : Fin D) {c : ℝ} (h : HasDerivAt (fun t : ℝ => G (x + t • Pi.single i 1)) c 0) :
    pd G i x = c :=
  (hasDerivAt_line hG _).unique h

lemma fderiv_apply_eq_sum {G : (Fin D → ℝ) → ℝ} (z v : Fin D → ℝ) :
    fderiv ℝ G z v = ∑ a, v a * pd G a z := by
  conv_lhs => rw [show v = ∑ a, v a • (Pi.single a (1:ℝ) : Fin D → ℝ) by
    ext j; simp [Pi.single_apply]]
  simp [map_sum, map_smul, pd, smul_eq_mul]

end Dir

/-! ### Integration by parts in each block of `μ ⊗ μ` -/

section IBPProd

variable {n : ℕ}

local notation "Pr" => (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)

lemma polyGrowth_fst_coord (i : Fin (n + 1)) : PolyGrowth (fun p : Pr => p.1 i) :=
  ⟨1, 1, fun p => by
    have h1 := norm_le_pi_norm p.1 i; have h2 := norm_fst_le p
    rw [Real.norm_eq_abs] at h1; simp; linarith⟩

lemma polyGrowth_snd_coord (i : Fin (n + 1)) : PolyGrowth (fun p : Pr => p.2 i) :=
  ⟨1, 1, fun p => by
    have h1 := norm_le_pi_norm p.2 i; have h2 := norm_snd_le p
    rw [Real.norm_eq_abs] at h1; simp; linarith⟩

/-- IBP in the first block: `E[X_i H(X,Y)] = E[H_i(X,Y)]` where `H_i` is the `X_i`-derivative. -/
theorem ibp_fst (i : Fin (n + 1)) {H Hi : Pr → ℝ}
    (hH : ∀ y, ContDiff ℝ 1 (fun x => H (x, y)))
    (hpd : ∀ x y, HasDerivAt (fun t : ℝ => H (x + t • Pi.single i 1, y)) (Hi (x, y)) 0)
    (hg : PolyGrowth H) (hgi : PolyGrowth Hi) (hc : Continuous H) (hci : Continuous Hi) :
    ∫ p, p.1 i * H p ∂(gaussProd (n + 1)) = ∫ p, Hi p ∂(gaussProd (n + 1)) := by
  have i1 : Integrable (fun p : Pr => p.1 i * H p) (gaussProd (n + 1)) :=
    ((polyGrowth_fst_coord i).mul hg).integrable_prod (by fun_prop)
  have i2 : Integrable Hi (gaussProd (n + 1)) := hgi.integrable_prod hci.aestronglyMeasurable
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hpdy : pd (fun x => H (x, y)) i = fun x => Hi (x, y) := by
    funext x
    exact pd_eq_of_hasDerivAt (((hH y).differentiable (by norm_num)) x) i (hpd x y)
  have := gaussian_ibp i (hH y) (hg.slice_fst y) (by rw [hpdy]; exact hgi.slice_fst y)
  rw [hpdy] at this
  exact this

/-- IBP in the second block. -/
theorem ibp_snd (i : Fin (n + 1)) {H Hi : Pr → ℝ}
    (hH : ∀ x, ContDiff ℝ 1 (fun y => H (x, y)))
    (hpd : ∀ x y, HasDerivAt (fun t : ℝ => H (x, y + t • Pi.single i 1)) (Hi (x, y)) 0)
    (hg : PolyGrowth H) (hgi : PolyGrowth Hi) (hc : Continuous H) (hci : Continuous Hi) :
    ∫ p, p.2 i * H p ∂(gaussProd (n + 1)) = ∫ p, Hi p ∂(gaussProd (n + 1)) := by
  have i1 : Integrable (fun p : Pr => p.2 i * H p) (gaussProd (n + 1)) :=
    ((polyGrowth_snd_coord i).mul hg).integrable_prod (by fun_prop)
  have i2 : Integrable Hi (gaussProd (n + 1)) := hgi.integrable_prod hci.aestronglyMeasurable
  rw [integral_prod _ i1, integral_prod _ i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hpdx : pd (fun y => H (x, y)) i = fun y => Hi (x, y) := by
    funext y
    exact pd_eq_of_hasDerivAt (((hH x).differentiable (by norm_num)) y) i (hpd x y)
  have := gaussian_ibp i (hH x) (hg.slice_snd x) (by rw [hpdx]; exact hgi.slice_snd x)
  rw [hpdx] at this
  exact this

end IBPProd


/-! ### More growth lemmas -/

section PG2

variable {E : Type*} [SeminormedAddCommGroup E]

lemma polyGrowth_of_abs_le_norm {f : E → ℝ} (h : ∀ x, |f x| ≤ ‖x‖) : PolyGrowth f :=
  ⟨1, 1, fun x => by have := h x; simp; linarith⟩

lemma PolyGrowth.abs {f : E → ℝ} (h : PolyGrowth f) : PolyGrowth (fun x => |f x|) := by
  obtain ⟨C, m, h⟩ := h; exact ⟨C, m, fun x => by rw [abs_abs]; exact h x⟩

lemma polyGrowth_const (c : ℝ) : PolyGrowth (fun _ : E => c) := ⟨|c|, 0, fun x => by simp⟩

/-- Composition with a map of polynomial growth `‖g x‖ ≤ K(1+‖x‖)^k`. -/
lemma PolyGrowth.comp' {E' : Type*} [SeminormedAddCommGroup E'] {F : E' → ℝ} (hF : PolyGrowth F)
    {g : E → E'} {K : ℝ} {k : ℕ} (hg : ∀ x, ‖g x‖ ≤ K * (1 + ‖x‖) ^ k) :
    PolyGrowth (fun x => F (g x)) := by
  obtain ⟨C, m, h⟩ := hF
  have hC := PolyGrowth.C_nonneg h
  refine ⟨C * (1 + |K|) ^ m, k * m, fun x => ?_⟩
  have hk1 : 1 ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg x])
  have h1 : 1 + ‖g x‖ ≤ (1 + |K|) * (1 + ‖x‖) ^ k := by
    have := hg x
    have : K * (1 + ‖x‖) ^ k ≤ |K| * (1 + ‖x‖) ^ k :=
      mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    nlinarith [abs_nonneg K]
  calc |F (g x)| ≤ C * (1 + ‖g x‖) ^ m := h _
    _ ≤ C * ((1 + |K|) * (1 + ‖x‖) ^ k) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 m) hC
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

end PG2

/-! ### Marginals of `μ ⊗ μ` -/

section Marg

variable {D : ℕ}

lemma integral_id_gaussPi : ∫ x, x ∂(gaussPi D) = 0 := by
  rw [gaussPi_eq_map, integral_map (by fun_prop) (by fun_prop)]
  have := (EuclideanSpace.equiv (Fin D) ℝ : EuclideanSpace ℝ (Fin D) →L[ℝ] (Fin D → ℝ)).integral_comp_id_comm
    (μ := stdGaussian (EuclideanSpace ℝ (Fin D))) IsGaussian.integrable_id
  simp only [ContinuousLinearEquiv.coe_coe] at this
  rw [this, integral_id_stdGaussian, map_zero]

lemma integral_comp_fst (g : (Fin D → ℝ) → ℝ) :
    ∫ p, g p.1 ∂(gaussProd D) = ∫ x, g x ∂(gaussPi D) := by
  simp [gaussProd, integral_fun_fst]

/-- `cos θ X + sin θ Y` is again standard Gaussian. -/
lemma integral_comp_rot (g : (Fin D → ℝ) → ℝ) (hg : Continuous g) (θ : ℝ) :
    ∫ p, g (Real.cos θ • p.1 + Real.sin θ • p.2) ∂(gaussProd D) = ∫ x, g x ∂(gaussPi D) := by
  have hrot := IsGaussian.map_rotation_eq_self (μ := gaussPi D) integral_id_gaussPi θ
  have : ∫ p, g (Real.cos θ • p.1 + Real.sin θ • p.2) ∂(gaussProd D) =
      ∫ q, g q.1 ∂((gaussProd D).map (ContinuousLinearMap.rotation θ)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    rfl
  rw [this, gaussProd, hrot, integral_comp_fst]

end Marg


/-! ### The Poincaré inequality -/

section Poinc

variable {n : ℕ}

local notation "Ed" => Fin (n + 1) → ℝ
local notation "Pr" => (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)

/-- The rotated point `cos θ X + sin θ Y`. -/
noncomputable def rotZ (θ : ℝ) (p : Pr) : Ed := Real.cos θ • p.1 + Real.sin θ • p.2

@[fun_prop] lemma continuous_rotZ (θ : ℝ) : Continuous (fun p : Pr => rotZ θ p) := by
  unfold rotZ; fun_prop

lemma norm_rotZ_le (θ : ℝ) (p : Pr) : ‖rotZ θ p‖ ≤ 2 * ‖p‖ := by
  unfold rotZ
  have h1 := norm_fst_le p; have h2 := norm_snd_le p
  have c := abs_cos_le_one θ; have s := abs_sin_le_one θ
  calc ‖Real.cos θ • p.1 + Real.sin θ • p.2‖ ≤ |Real.cos θ| * ‖p.1‖ + |Real.sin θ| * ‖p.2‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul]; simp
    _ ≤ 1 * ‖p‖ + 1 * ‖p‖ := by gcongr
    _ = 2 * ‖p‖ := by ring

lemma hasDerivAt_rotZ (θ : ℝ) (p : Pr) :
    HasDerivAt (fun θ => rotZ θ p) (-Real.sin θ • p.1 + Real.cos θ • p.2) θ := by
  unfold rotZ
  have := ((hasDerivAt_cos θ).smul_const p.1).add ((hasDerivAt_sin θ).smul_const p.2)
  convert this using 1

lemma PolyGrowth.comp_fst {f : Ed → ℝ} (h : PolyGrowth f) : PolyGrowth (fun p : Pr => f p.1) :=
  h.comp (K := 1) fun p => by have := norm_fst_le p; linarith

lemma PolyGrowth.comp_snd {f : Ed → ℝ} (h : PolyGrowth f) : PolyGrowth (fun p : Pr => f p.2) :=
  h.comp (K := 1) fun p => by have := norm_snd_le p; linarith

lemma PolyGrowth.comp_rotZ {f : Ed → ℝ} (h : PolyGrowth f) (θ : ℝ) :
    PolyGrowth (fun p : Pr => f (rotZ θ p)) :=
  h.comp (K := 2) fun p => by have := norm_rotZ_le θ p; linarith [norm_nonneg p]

lemma PolyGrowth.pow {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ} (h : PolyGrowth f) (m : ℕ) :
    PolyGrowth (fun x => f x ^ m) := by
  induction m with
  | zero => simpa using polyGrowth_const (E := E) 1
  | succ m ih => simpa [pow_succ] using ih.mul h

lemma integrable_gp {f : Pr → ℝ} (h : PolyGrowth f) (hc : Continuous f) :
    Integrable f (gaussProd (n + 1)) := h.integrable_prod hc.aestronglyMeasurable

/-- **Gaussian Poincaré inequality** on `ℝ^{n+1}`: `E[F²] - E[F]² ≤ Σ_a E[(∂_a F)²]`. -/
theorem gaussian_poincare {F : Ed → ℝ} (hF : ContDiff ℝ 2 F) (h0 : PolyGrowth F)
    (h1 : ∀ a, PolyGrowth (pd F a)) (h2 : ∀ a b, PolyGrowth (pd (pd F a) b)) :
    ∫ x, F x ^ 2 ∂(gaussPi (n + 1)) - (∫ x, F x ∂(gaussPi (n + 1))) ^ 2 ≤
      ∑ a, ∫ x, pd F a x ^ 2 ∂(gaussPi (n + 1)) := by
  -- regularity
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hc : Continuous F := hF.continuous
  have hpcd : ∀ a, ContDiff ℝ 1 (pd F a) := fun a =>
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hpd : ∀ a, Differentiable ℝ (pd F a) := fun a => (hpcd a).differentiable (by norm_num)
  have hpc : ∀ a, Continuous (pd F a) := fun a => (hpcd a).continuous
  have hp2c : ∀ a b, Continuous (pd (pd F a) b) := fun a b =>
    ((hpcd a).continuous_fderiv (by norm_num)).clm_apply continuous_const
  -- the interpolation
  set ν := gaussProd (n + 1)
  let h : ℝ → ℝ := fun θ => ∫ p, F p.1 * F (rotZ θ p) ∂ν
  let H : Fin (n + 1) → ℝ → Pr → ℝ := fun a θ p => F p.1 * pd F a (rotZ θ p)
  let J : Fin (n + 1) → ℝ → Pr → ℝ := fun a θ p => pd F a p.1 * pd F a (rotZ θ p)
  let K : Fin (n + 1) → ℝ → Pr → ℝ := fun a θ p => F p.1 * pd (pd F a) a (rotZ θ p)
  let F' : ℝ → Pr → ℝ := fun θ p =>
    ∑ a, (-Real.sin θ * (p.1 a * H a θ p) + Real.cos θ * (p.2 a * H a θ p))
  have gH : ∀ a θ, PolyGrowth (H a θ) := fun a θ => h0.comp_fst.mul ((h1 a).comp_rotZ θ)
  have gJ : ∀ a θ, PolyGrowth (J a θ) := fun a θ => (h1 a).comp_fst.mul ((h1 a).comp_rotZ θ)
  have gK : ∀ a θ, PolyGrowth (K a θ) := fun a θ => h0.comp_fst.mul ((h2 a a).comp_rotZ θ)
  have cH : ∀ a θ, Continuous (H a θ) := fun a θ => by
    have := hpc a; simp only [H]; fun_prop
  have cJ : ∀ a θ, Continuous (J a θ) := fun a θ => by
    have := hpc a; simp only [J]; fun_prop
  have cK : ∀ a θ, Continuous (K a θ) := fun a θ => by
    have := hp2c a a; simp only [K]; fun_prop
  have iH1 : ∀ a θ, Integrable (fun p : Pr => p.1 a * H a θ p) ν := fun a θ =>
    integrable_gp ((polyGrowth_fst_coord a).mul (gH a θ)) (by have := cH a θ; fun_prop)
  have iH2 : ∀ a θ, Integrable (fun p : Pr => p.2 a * H a θ p) ν := fun a θ =>
    integrable_gp ((polyGrowth_snd_coord a).mul (gH a θ)) (by have := cH a θ; fun_prop)
  have iJ : ∀ a θ, Integrable (J a θ) ν := fun a θ => integrable_gp (gJ a θ) (cJ a θ)
  have iK : ∀ a θ, Integrable (K a θ) ν := fun a θ => integrable_gp (gK a θ) (cK a θ)
  -- pointwise derivative in θ
  have dpt : ∀ p : Pr, ∀ θ, HasDerivAt (fun θ => F p.1 * F (rotZ θ p)) (F' θ p) θ := by
    intro p θ
    have := ((hd _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_rotZ θ p)).const_mul (F p.1)
    convert this using 1
    · rfl
    show ∑ a, (-Real.sin θ * (p.1 a * (F p.1 * pd F a (rotZ θ p))) +
      Real.cos θ * (p.2 a * (F p.1 * pd F a (rotZ θ p)))) =
      F p.1 * fderiv ℝ F (rotZ θ p) (-Real.sin θ • p.1 + Real.cos θ • p.2)
    rw [fderiv_apply_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  -- uniform bound for the derivative
  have g1 := h1
  choose C m hC using h1
  have hZb : ∀ a θ p, |pd F a (rotZ θ p)| ≤ C a * (1 + 2 * ‖p‖) ^ m a := fun a θ p => by
    refine (hC a _).trans (mul_le_mul_of_nonneg_left ?_ (PolyGrowth.C_nonneg (hC a)))
    exact pow_le_pow_left₀ (by positivity) (by linarith [norm_rotZ_le θ p]) _
  let bd : Pr → ℝ := fun p =>
    ∑ a, (|p.1 a| + |p.2 a|) * (|F p.1| * (C a * (1 + 2 * ‖p‖) ^ m a))
  have ibd : Integrable bd ν := by
    refine integrable_gp (PolyGrowth.sum _ fun a => ?_) (by fun_prop)
    refine (((polyGrowth_fst_coord a).abs).add (polyGrowth_snd_coord a).abs).mul
      (h0.comp_fst.abs.mul (PolyGrowth.const_mul (PolyGrowth.pow ?_ _) _))
    exact (polyGrowth_const 1).add (polyGrowth_norm.const_mul 2)
  have hbd : ∀ θ p, ‖F' θ p‖ ≤ bd p := by
    intro θ p
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    have hHa : |H a θ p| ≤ |F p.1| * (C a * (1 + 2 * ‖p‖) ^ m a) := by
      simp only [H]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hZb a θ p) (abs_nonneg _)
    have s1 := abs_sin_le_one θ; have c1 := abs_cos_le_one θ
    calc |-Real.sin θ * (p.1 a * H a θ p) + Real.cos θ * (p.2 a * H a θ p)|
        ≤ |Real.sin θ| * (|p.1 a| * |H a θ p|) + |Real.cos θ| * (|p.2 a| * |H a θ p|) := by
          refine (abs_add_le _ _).trans ?_; simp only [abs_mul, abs_neg]; rfl
      _ ≤ 1 * (|p.1 a| * |H a θ p|) + 1 * (|p.2 a| * |H a θ p|) := by gcongr
      _ = (|p.1 a| + |p.2 a|) * |H a θ p| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hHa (by positivity)
  -- derivative of h
  have dh : ∀ θ, HasDerivAt h (∫ p, F' θ p ∂ν) θ := by
    intro θ
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun θ => (by fun_prop : Continuous
        (fun p : Pr => F p.1 * F (rotZ θ p))).aestronglyMeasurable)
      (integrable_gp (h0.comp_fst.mul (h0.comp_rotZ θ)) (by fun_prop))
      (?_ : AEStronglyMeasurable (F' θ) ν)
      (Filter.Eventually.of_forall fun p θ _ => hbd θ p) ibd
      (Filter.Eventually.of_forall fun p θ _ => dpt p θ)).2
    exact (integrable_gp (PolyGrowth.sum _ fun a =>
      (((polyGrowth_fst_coord a).mul (gH a θ)).const_mul _).add
        (((polyGrowth_snd_coord a).mul (gH a θ)).const_mul _))
      (continuous_finsetSum _ fun a _ => by have := cH a θ; fun_prop)).aestronglyMeasurable
  -- the derivative after integration by parts
  have rx : ∀ θ (x y : Ed) (t : ℝ) (v : Ed),
      rotZ θ (x + t • v, y) = rotZ θ (x, y) + t • (Real.cos θ • v) := by
    intro θ x y t v; simp only [rotZ]; module
  have ry : ∀ θ (x y : Ed) (t : ℝ) (v : Ed),
      rotZ θ (x, y + t • v) = rotZ θ (x, y) + t • (Real.sin θ • v) := by
    intro θ x y t v; simp only [rotZ]; module
  have dpd : ∀ a (z : Ed) (c : ℝ), fderiv ℝ (pd F a) z (c • Pi.single a 1) = c * pd (pd F a) a z :=
    fun a z c => by rw [map_smul, smul_eq_mul]; rfl
  have IB1 : ∀ a θ, ∫ p, p.1 a * H a θ p ∂ν = ∫ p, J a θ p ∂ν + Real.cos θ * ∫ p, K a θ p ∂ν := by
    intro a θ
    rw [← integral_const_mul, ← integral_add (iJ a θ) ((iK a θ).const_mul _)]
    refine ibp_fst a (H := H a θ) (Hi := fun p => J a θ p + Real.cos θ * K a θ p)
      (fun y => ?_) (fun x y => ?_) (gH a θ) ((gJ a θ).add ((gK a θ).const_mul _)) (cH a θ)
      (by have := cJ a θ; have := cK a θ; fun_prop)
    · simp only [H, rotZ]; exact hF1.mul ((hpcd a).comp (by fun_prop))
    · have A := hasDerivAt_line (hd x) (Pi.single a 1)
      have B := hasDerivAt_line (hpd a (rotZ θ (x, y))) (Real.cos θ • Pi.single a 1)
      convert A.mul B using 1
      · funext t; simp only [H, rx]; rfl
      · simp only [J, K, dpd, zero_smul, add_zero]; rw [show fderiv ℝ F x (Pi.single a 1) = pd F a x
          from rfl]; ring
  have IB2 : ∀ a θ, ∫ p, p.2 a * H a θ p ∂ν = Real.sin θ * ∫ p, K a θ p ∂ν := by
    intro a θ
    rw [← integral_const_mul]
    refine ibp_snd a (H := H a θ) (Hi := fun p => Real.sin θ * K a θ p)
      (fun x => ?_) (fun x y => ?_) (gH a θ) ((gK a θ).const_mul _) (cH a θ)
      (by have := cK a θ; fun_prop)
    · simp only [H, rotZ]; exact contDiff_const.mul ((hpcd a).comp (by fun_prop))
    · have B := hasDerivAt_line (hpd a (rotZ θ (x, y))) (Real.sin θ • Pi.single a 1)
      convert B.const_mul (F x) using 1
      · funext t; simp only [H, ry]
      · simp only [K, dpd]; ring
  have dF' : ∀ θ, ∫ p, F' θ p ∂ν = -Real.sin θ * ∑ a, ∫ p, J a θ p ∂ν := by
    intro θ
    have := integral_finsetSum (μ := ν) Finset.univ
      (f := fun a p => -Real.sin θ * (p.1 a * H a θ p) + Real.cos θ * (p.2 a * H a θ p))
      fun a _ => ((iH1 a θ).const_mul _).add ((iH2 a θ).const_mul _)
    rw [show (∫ p, F' θ p ∂ν) = _ from this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_add ((iH1 a θ).const_mul _) ((iH2 a θ).const_mul _), integral_const_mul,
      integral_const_mul, IB1, IB2]
    ring
  -- the bound on the derivative
  set S := ∑ a, ∫ x, pd F a x ^ 2 ∂(gaussPi (n + 1))
  have GS : ∀ θ, ∑ a, ∫ p, J a θ p ∂ν ≤ S := by
    intro θ
    refine Finset.sum_le_sum fun a _ => ?_
    have i1 : Integrable (fun p : Pr => pd F a p.1 ^ 2) ν :=
      integrable_gp ((g1 a).comp_fst.pow 2) (by have := hpc a; fun_prop)
    have i2 : Integrable (fun p : Pr => pd F a (rotZ θ p) ^ 2) ν :=
      integrable_gp (((g1 a).comp_rotZ θ).pow 2) (by have := hpc a; fun_prop)
    calc ∫ p, J a θ p ∂ν ≤ ∫ p, (pd F a p.1 ^ 2 + pd F a (rotZ θ p) ^ 2) / 2 ∂ν := by
          refine integral_mono (iJ a θ) ((i1.add i2).div_const 2) fun p => ?_
          simp only [J]; nlinarith [sq_nonneg (pd F a p.1 - pd F a (rotZ θ p))]
      _ = _ := by
          rw [integral_div, integral_add i1 i2,
            integral_comp_fst (fun x => pd F a x ^ 2),
            show ∫ p, pd F a (rotZ θ p) ^ 2 ∂ν = _ from
              integral_comp_rot (fun x => pd F a x ^ 2) (by have := hpc a; fun_prop) θ]
          ring
  -- monotonicity of h θ - S cos θ on [0, π/2]
  have dk : ∀ θ, HasDerivAt (fun θ => h θ - S * Real.cos θ)
      (∫ p, F' θ p ∂ν - S * -Real.sin θ) θ := fun θ =>
    (dh θ).sub ((hasDerivAt_cos θ).const_mul S)
  have mono : MonotoneOn (fun θ => h θ - S * Real.cos θ) (Set.Icc 0 (π / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (π / 2))
      (fun θ _ => (dk θ).continuousAt.continuousWithinAt)
      (fun θ _ => (dk θ).hasDerivWithinAt) fun θ hθ => ?_
    rw [interior_Icc] at hθ
    have hs : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
    rw [dF']
    nlinarith [GS θ]
  have key := mono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity : (0:ℝ) ≤ π / 2)
  have h0' : h 0 = ∫ x, F x ^ 2 ∂(gaussPi (n + 1)) := by
    simp only [h, rotZ, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    simpa [pow_two] using integral_comp_fst (fun x => F x * F x)
  have hpi : h (π / 2) = (∫ x, F x ∂(gaussPi (n + 1))) ^ 2 := by
    simp only [h, rotZ, Real.cos_pi_div_two, Real.sin_pi_div_two, one_smul, zero_smul, zero_add]
    rw [pow_two]; exact integral_prod_mul F F
  simp only [Real.cos_zero, Real.cos_pi_div_two, mul_one, mul_zero, sub_zero] at key
  rw [h0', hpi] at key
  linarith

end Poinc

end FrozenCGMT.Gauss
