/-
**`thm:convex`, class (b), for smooth convex parametric losses `ℓ(z; y)`** with labels in a finite-dimensional real
normed space `Y`.

Class (b) uses `cor:obs-smooth` at fixed `(ε, δ, K)`, and its variance part needs the row-input regularity of (A1):
the row gradient `∇_ℓ f^L(ℓ; y)` is `C¹` jointly and `‖∂_y ∇_ℓ f^L‖ ≤ C` (`RowC1`). For a parametric loss the label
enters the BEN rows through the Legendre conjugate `ψ_δ(y, ·)` of `ℓ_δ(·; y) = ℓ(·; y) + (δ/2) z²`, so this needs
regularity of `ℓ` in `y` (`GenLossY`): `ℓ'(z; y)` is `C¹` jointly in `(y, z)` and `‖∂_y ℓ'(z; y)‖ ≤ C_y`.
* `contDiff_psiGenD_deriv1`: `(y, v) ↦ ψ_δ'(y, v)` is `C¹`, as the second component of the inverse of the
  `C¹` homeomorphism `(y, z) ↦ (y, ℓ_δ'(z; y))` (`Homeomorph.contDiff_symm`).
* `abs_psiGenD_deriv1_sub_le`: `|ψ_δ'(y, v) − ψ_δ'(y', v)| ≤ (C_y/δ) ‖y − y'‖`, by `δ`-strong monotonicity.
* `rowC1_gen`: the parametric `L`-rows satisfy `RowC1`.
* `ClassBGen`, `ClassBGen.fix`: class (b) at fixed `(ε, δ, K)` for Gaussian labels in `Y`.
* **`convexGen_b`**: `thm:convex` class (b) for parametric losses.
* `genLossY_glmLogLoss`: the logistic GLM loss `log(1 + e^z) − y z` satisfies `GenLossY` with `C_y = 1`.
-/
import FrozenCGMT.Convex.GenLossCtY
import FrozenCGMT.Convex.ClassB

open MeasureTheory RealInnerProductSpace Filter Topology Set ProbabilityTheory FrozenCGMT.Bridge FrozenCGMT.BENP
open FrozenCGMT.Gauss FrozenCGMT.Annealed
open scoped ENNReal NNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- **Regularity of the loss in the label**: `ℓ'(z; y)` is `C¹` jointly in `(y, z)`, with `‖∂_y ℓ'(z; y)‖ ≤ C_y`. -/
structure GenLossY (ℓ : Y → ℝ → ℝ) (Cy : ℝ) : Prop where
  cd : ContDiff ℝ 1 fun p : Y × ℝ => iteratedDeriv 1 (ℓ p.1) p.2
  hy : ∀ y z, ‖fderiv ℝ (fun y => iteratedDeriv 1 (ℓ y) z) y‖ ≤ Cy

section Conj

variable {ℓ : Y → ℝ → ℝ} {A B₃ B₄ Cy : ℝ} (Hl : GenLossHyp ℓ A B₃ B₄) (Hy : GenLossY ℓ Cy) {δ : ℝ} (hδ : 0 < δ)

include Hl in
/-- `ℓ_δ'(z; y) = ℓ'(z; y) + δ z`. -/
lemma regl_deriv1 (y : Y) (z : ℝ) :
    iteratedDeriv 1 (regl (ℓ y) δ) z = iteratedDeriv 1 (ℓ y) z + δ * z := by
  rw [(Hl.pt y).reg1 δ]

/-- The homeomorphism `(y, z) ↦ (y, ℓ_δ'(z; y))` of `Y × ℝ`; its inverse is `(y, v) ↦ (y, ψ_δ'(y, v))`. -/
noncomputable def homeoL : (Y × ℝ) ≃ₜ (Y × ℝ) where
  toFun p := (p.1, iteratedDeriv 1 (ℓ p.1) p.2 + δ * p.2)
  invFun q := (q.1, iteratedDeriv 1 (psiGenD Hl hδ q.1) q.2)
  left_inv p := by
    refine Prod.ext rfl ?_
    show iteratedDeriv 1 (psiGenD Hl hδ p.1) (iteratedDeriv 1 (ℓ p.1) p.2 + δ * p.2) = p.2
    rw [← regl_deriv1 Hl]; exact psiGenD_inv Hl hδ p.1 p.2
  right_inv q := by
    refine Prod.ext rfl ?_
    show iteratedDeriv 1 (ℓ q.1) (iteratedDeriv 1 (psiGenD Hl hδ q.1) q.2) +
      δ * iteratedDeriv 1 (psiGenD Hl hδ q.1) q.2 = q.2
    rw [← regl_deriv1 Hl]; exact psiGenD_right_inv Hl hδ q.1 q.2
  continuous_toFun := continuous_fst.prodMk (Hl.c1.add (continuous_const.mul continuous_snd))
  continuous_invFun := continuous_fst.prodMk (continuous_psiGenD_deriv1 Hl hδ)

include Hy in
/-- **`(y, v) ↦ ψ_δ'(y, v)` is `C¹`.** -/
theorem contDiff_psiGenD_deriv1 :
    ContDiff ℝ 1 fun p : Y × ℝ => iteratedDeriv 1 (psiGenD Hl hδ p.1) p.2 := by
  set F : Y × ℝ → ℝ := fun p => iteratedDeriv 1 (ℓ p.1) p.2 + δ * p.2 with hFd
  have hF : ContDiff ℝ 1 F := Hy.cd.add (contDiff_const.mul contDiff_snd)
  have hΦ : ContDiff ℝ 1 (homeoL Hl hδ : Y × ℝ → Y × ℝ) := contDiff_fst.prodMk hF
  have hFd' : ∀ a, HasFDerivAt F (fderiv ℝ F a) a := fun a =>
    (hF.differentiable (by norm_num) a).hasFDerivAt
  set L : (Y × ℝ) → (Y × ℝ) →L[ℝ] (Y × ℝ) := fun a => (ContinuousLinearMap.fst ℝ Y ℝ).prod (fderiv ℝ F a)
  have hL : ∀ a, HasFDerivAt (homeoL Hl hδ : Y × ℝ → Y × ℝ) (L a) a := fun a =>
    (hasFDerivAt_fst).prodMk (hFd' a)
  -- `L a` is injective: its `z`-slope is `ℓ''(z; y) + δ > 0`
  have hinj : ∀ a, Function.Injective (L a) := fun a => by
    refine (injective_iff_map_eq_zero (L a)).2 fun x hx => ?_
    have hx1 : x.1 = 0 := congrArg Prod.fst hx
    have hx2 : fderiv ℝ F a x = 0 := congrArg Prod.snd hx
    have hline : HasDerivAt (fun z : ℝ => ((a.1, z) : Y × ℝ)) ((0 : Y), (1 : ℝ)) a.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h1 : HasDerivAt (fun z => F (a.1, z)) (fderiv ℝ F a ((0 : Y), (1 : ℝ))) a.2 :=
      (hFd' (a.1, a.2)).comp_hasDerivAt a.2 hline
    have e1 : (fun z => F (a.1, z)) = iteratedDeriv 1 (regl (ℓ a.1) δ) := funext fun z => by
      rw [regl_deriv1 Hl]
    have h2 : HasDerivAt (fun z => F (a.1, z)) (iteratedDeriv 2 (ℓ a.1) a.2 + δ) a.2 := by
      rw [e1]
      have := ((Hl.pt a.1).reg hδ).hd 1 (by norm_num) a.2
      rwa [(Hl.pt a.1).reg2 δ] at this
    have hs : fderiv ℝ F a ((0 : Y), (1 : ℝ)) = iteratedDeriv 2 (ℓ a.1) a.2 + δ := h1.unique h2
    have hpos : 0 < iteratedDeriv 2 (ℓ a.1) a.2 + δ := by linarith [(Hl.pt a.1).lo a.2]
    have ex : x = x.2 • ((0 : Y), (1 : ℝ)) := Prod.ext (by simp [hx1]) (by simp)
    rw [ex, map_smul, hs, smul_eq_mul] at hx2
    have hx2' : x.2 = 0 := by
      rcases mul_eq_zero.1 hx2 with h | h
      · exact h
      · linarith
    exact Prod.ext hx1 hx2'
  set E : (Y × ℝ) → (Y × ℝ) ≃L[ℝ] (Y × ℝ) := fun a =>
    (LinearEquiv.ofInjectiveEndo (L a).toLinearMap (hinj a)).toContinuousLinearEquiv
  have hE : ∀ a, HasFDerivAt (homeoL Hl hδ : Y × ℝ → Y × ℝ) ((E a : (Y × ℝ) →L[ℝ] (Y × ℝ))) a := fun a => by
    have e : ((E a : (Y × ℝ) →L[ℝ] (Y × ℝ))) = L a := by ext x <;> rfl
    rw [e]; exact hL a
  have hs := (homeoL Hl hδ).contDiff_symm hE hΦ
  exact contDiff_snd.comp hs

omit [FiniteDimensional ℝ Y] in
private lemma lip_aux {δ c d u : ℝ} (hδ : 0 < δ) (h : δ * u ^ 2 ≤ d * u) (hd : |d| ≤ c) : |u| ≤ c / δ := by
  rw [le_div_iff₀ hδ]
  by_cases h0 : u = 0
  · rw [h0, abs_zero, zero_mul]; exact (abs_nonneg d).trans hd
  · have hp : 0 < |u| := abs_pos.2 h0
    have h1 : δ * |u| * |u| ≤ c * |u| := by
      calc δ * |u| * |u| = δ * u ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
        _ ≤ d * u := h
        _ ≤ |d * u| := le_abs_self _
        _ = |d| * |u| := abs_mul _ _
        _ ≤ c * |u| := mul_le_mul_of_nonneg_right hd hp.le
    have := le_of_mul_le_mul_right h1 hp
    linarith

include Hy hδ in
private lemma lip_core (y y' : Y) (z z' v : ℝ) (hz : iteratedDeriv 1 (ℓ y) z + δ * z = v)
    (hz' : iteratedDeriv 1 (ℓ y') z' + δ * z' = v)
    (hmono : δ * (z - z') ^ 2 ≤
      (iteratedDeriv 1 (ℓ y') z + δ * z - (iteratedDeriv 1 (ℓ y') z' + δ * z')) * (z - z')) :
    |z - z'| ≤ Cy / δ * ‖y - y'‖ := by
  have hdy : Differentiable ℝ fun u : Y => iteratedDeriv 1 (ℓ u) z :=
    (Hy.cd.differentiable (by norm_num)).comp (differentiable_id.prodMk (differentiable_const z))
  have hmv : ‖iteratedDeriv 1 (ℓ y') z - iteratedDeriv 1 (ℓ y) z‖ ≤ Cy * ‖y' - y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun u : Y => iteratedDeriv 1 (ℓ u) z)
      (s := univ) (C := Cy) (fun u _ => hdy u) (fun u _ => Hy.hy u z) convex_univ (mem_univ y) (mem_univ y')
  rw [Real.norm_eq_abs, ← norm_neg (y' - y), neg_sub] at hmv
  have e : iteratedDeriv 1 (ℓ y') z + δ * z - (iteratedDeriv 1 (ℓ y') z' + δ * z') =
      iteratedDeriv 1 (ℓ y') z - iteratedDeriv 1 (ℓ y) z := by linarith
  rw [e] at hmono
  rw [div_mul_eq_mul_div]
  exact lip_aux hδ hmono hmv

include Hy in
/-- **`ψ_δ'` is `C_y/δ`-Lipschitz in the label.** -/
theorem abs_psiGenD_deriv1_sub_le (y y' : Y) (v : ℝ) :
    |iteratedDeriv 1 (psiGenD Hl hδ y) v - iteratedDeriv 1 (psiGenD Hl hδ y') v| ≤ Cy / δ * ‖y - y'‖ := by
  have hz : iteratedDeriv 1 (ℓ y) (iteratedDeriv 1 (psiGenD Hl hδ y) v) +
      δ * iteratedDeriv 1 (psiGenD Hl hδ y) v = v := by
    rw [← regl_deriv1 Hl]; exact psiGenD_right_inv Hl hδ y v
  have hz' : iteratedDeriv 1 (ℓ y') (iteratedDeriv 1 (psiGenD Hl hδ y') v) +
      δ * iteratedDeriv 1 (psiGenD Hl hδ y') v = v := by
    rw [← regl_deriv1 Hl]; exact psiGenD_right_inv Hl hδ y' v
  have hmono := ((Hl.pt y').reg hδ).ml.mono (iteratedDeriv 1 (psiGenD Hl hδ y) v)
    (iteratedDeriv 1 (psiGenD Hl hδ y') v)
  rw [one_div_one_div, regl_deriv1 Hl, regl_deriv1 Hl] at hmono
  exact lip_core Hy hδ y y' _ _ _ hz hz' hmono

end Conj

/-! ### The row-input regularity of the parametric `L`-rows -/

section Row

variable {Kg : ℕ}

local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

variable {ℓ : Y → ℝ → ℝ} {A B₃ B₄ Cy : ℝ} (Hl : GenLossHyp ℓ A B₃ B₄) (Hy : GenLossY ℓ Cy) {δ : ℝ} (hδ : 0 < δ)
  (T : ℝ)

lemma gL_eq_G (y : Y) (x : EB) :
    gL (psiGenD Hl hδ y) T 0 x = T • (G (iteratedDeriv 1 (psiGenD Hl hδ y)) (Phi T Sum.inr) (Phi T Sum.inr) x -
      G (iteratedDeriv 1 (psiGenD Hl hδ y)) (Phi T Sum.inl) (Phi T Sum.inl) x) := by
  simp [gL, Dk]

include Hy in
lemma contDiff_G_gen (ι : Fin Kg → Fin Kg ⊕ Fin Kg) :
    ContDiff ℝ 1 fun p : Y × EB => G (iteratedDeriv 1 (psiGenD Hl hδ p.1)) (Phi T ι) (Phi T ι) p.2 := by
  have hg := contDiff_psiGenD_deriv1 Hl Hy hδ
  have hf : ContDiff ℝ 1 (fun q : (Y × EB) × ℝ =>
      iteratedDeriv 1 (psiGenD Hl hδ q.1.1) ⟪Phi T ι q.2, q.1.2⟫ • Phi T ι q.2) :=
    (hg.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (((contDiff_Phi T ι).comp contDiff_snd).inner ℝ (contDiff_snd.comp contDiff_fst)))).smul
      ((contDiff_Phi T ι).comp contDiff_snd)
  exact hf.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)

include Hy in
lemma norm_G_sub_le (ι : Fin Kg → Fin Kg ⊕ Fin Kg) {M : ℝ} (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖Phi T ι t‖ ≤ M)
    (y y' : Y) (x : EB) :
    ‖G (iteratedDeriv 1 (psiGenD Hl hδ y)) (Phi T ι) (Phi T ι) x -
      G (iteratedDeriv 1 (psiGenD Hl hδ y')) (Phi T ι) (Phi T ι) x‖ ≤ Cy / δ * ‖y - y'‖ * M := by
  have hc : ∀ u : Y, Continuous (iteratedDeriv 1 (psiGenD Hl hδ u)) := fun u =>
    (psiGenD_hyp Hl hδ u).cont 1 (by norm_num)
  have hi : ∀ u : Y, IntervalIntegrable (fun t => iteratedDeriv 1 (psiGenD Hl hδ u) ⟪Phi T ι t, x⟫ • Phi T ι t)
      volume 0 1 := fun u =>
    (((hc u).comp ((continuous_Phi T ι).inner continuous_const)).smul (continuous_Phi T ι)).intervalIntegrable _ _
  unfold G
  rw [← intervalIntegral.integral_sub (hi y) (hi y')]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (C := Cy / δ * ‖y - y'‖ * M)
    (f := fun t => iteratedDeriv 1 (psiGenD Hl hδ y) ⟪Phi T ι t, x⟫ • Phi T ι t -
      iteratedDeriv 1 (psiGenD Hl hδ y') ⟪Phi T ι t, x⟫ • Phi T ι t) (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (abs_psiGenD_deriv1_sub_le Hl Hy hδ y y' _) (hM t (Ioc_subset_Icc_self ht))
        (norm_nonneg _) (by
          have hCy : 0 ≤ Cy := (norm_nonneg _).trans (Hy.hy y 0)
          positivity))
  simpa using this

include Hy in
/-- **(A1) row-input regularity for the parametric `L`-rows.** -/
theorem rowC1_gen (hT : 0 ≤ T) : ∃ C, 0 ≤ C ∧ ∀ S : RowSide Y (Fin Kg ⊕ Fin Kg),
    S.g = (fun y => gL (psiGenD Hl hδ y) T 0) → RowC1 S C := by
  have hCy : 0 ≤ Cy := (norm_nonneg _).trans (Hy.hy 0 0)
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_Phi (Kg := Kg) T Sum.inr).continuousOn (s := Icc (0:ℝ) 1))
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_Phi (Kg := Kg) T Sum.inl).continuousOn (s := Icc (0:ℝ) 1))
  set M := max (max M1 M2) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hMr : ∀ t ∈ Icc (0:ℝ) 1, ‖Phi (Kg := Kg) T Sum.inr t‖ ≤ M := fun t ht =>
    (hM1 t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hMl : ∀ t ∈ Icc (0:ℝ) 1, ‖Phi (Kg := Kg) T Sum.inl t‖ ≤ M := fun t ht =>
    (hM2 t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨T * (2 * (Cy / δ * M)), by positivity, fun S hG => ⟨?_, fun ξ x => ?_⟩⟩
  · have e : (fun p : Y × EB => S.g p.1 p.2) = fun p => T • (G (iteratedDeriv 1 (psiGenD Hl hδ p.1))
        (Phi T Sum.inr) (Phi T Sum.inr) p.2 - G (iteratedDeriv 1 (psiGenD Hl hδ p.1))
        (Phi T Sum.inl) (Phi T Sum.inl) p.2) := funext fun p => by rw [hG]; exact gL_eq_G Hl hδ T p.1 p.2
    rw [e]
    exact ((contDiff_G_gen Hl Hy hδ T Sum.inr).sub (contDiff_G_gen Hl Hy hδ T Sum.inl)).const_smul T
  · refine norm_fderiv_le_of_lip' ℝ (by positivity) (Eventually.of_forall fun ξ' => ?_)
    rw [hG]
    simp only
    rw [gL_eq_G Hl hδ T, gL_eq_G Hl hδ T, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hT, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hT
    have e : ∀ a b c d : EB, (a - b) - (c - d) = (a - c) - (b - d) := fun a b c d => by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_G_sub_le Hl Hy hδ T Sum.inr hMr ξ' ξ x
    have h2 := norm_G_sub_le Hl Hy hδ T Sum.inl hMl ξ' ξ x
    nlinarith [norm_nonneg (ξ' - ξ)]

end Row

/-! ### Class (b) at fixed `(ε, δ, K)` -/

section Fix

variable [MeasurableSpace Y] [BorelSpace Y]
variable {ψ : Y → ℝ → ℝ} {r' : ℝ → ℝ} {T α : ℝ} {PL : Measure Y} {N M : ℕ → ℕ}

/-- **The hypotheses of class (b) at fixed `(ε, δ, K)`**, for the parametric Galerkin problems `D` at dimension
`K + 1`: the composition of `ζ` with the Galerkin parametrisation satisfies the hypotheses of `cor:obs-smooth`,
including the gradient bound in the labels, and its decoupled expectation converges to `L`. -/
structure ClassBGen [IsGaussian PL] (D : GalFamGen ψ r' T α PL N M) (hT : 0 < T)
    (ζ : ∀ n, (Fin (N n) → Y) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ) (K : ℕ) (L : ℝ) where
  cζ : ℝ
  hcζ : 0 ≤ cζ
  q : ℕ
  o : ∀ n, (Fin (N n) → Y) × (Fin (M n) → Unit) →
    Frozen.Obs (EuclideanSpace ℝ ((Fin (N n) ⊕ Fin (M n)) × (Fin (K + 1) ⊕ Fin (K + 1))))
  comp : ∀ n w x, (o n w).Φ x = ζ n w.1 (fun i => rdLL hT (rowL (Sum.inl i) x))
    (fun j => rdRR hT (rowL (Sum.inr j) x))
  meas : ∀ n, MeasObs (o n)
  norm : ∀ n, ObsNormA (o n) (D.Q K n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q
  normW : ∀ n, ObsW (o n) (D.Q K n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q
  zero : ∀ n, ∃ (c : ℝ) (m : ℕ), ∀ w, |(o n w).Φ 0| ≤ c * (1 + ‖w‖) ^ m
  lim : Tendsto (fun n => ∫ p, (o n p.1).Φ ((((D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0 : Y) () n).m p.1).X
    (Frozen.Core.thS 0 p.2)) ∂(PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ()) _)) atTop (𝓝 L)

/-- **Class (b) at fixed `(ε, δ, K)`** for parametric losses: given the row-input regularity `RowC1` of the
`L`-rows, `ζ` at the Galerkin saddle converges in probability to the limit of its decoupled expectations. -/
theorem ClassBGen.fix [IsGaussian PL] {D : GalFamGen ψ r' T α PL N M} {hT : 0 < T}
    {ζ : ∀ n, (Fin (N n) → Y) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ} {K : ℕ} {L : ℝ}
    (B : ClassBGen D hT ζ K L) {Cξ : ℝ} (hL : RowC1 (D.FL K) Cξ) (hCξ : 0 ≤ Cξ)
    (hM : Tendsto M atTop atTop) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
      {ω | τ < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) L})
      atTop (𝓝 0) := by
  have : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  have : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hR : RowC1 (D.FR K) Cξ := rowC1_unit ((D.H K).regR.hc ()) hCξ
  obtain ⟨C, hC⟩ := PopSol.obs_smooth_paper (D.S K) (D.H K) hL hR (D.Q K) (D.same K) (0 : Y) () B.hcζ B.q
  set F := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0 : Y) () with hF
  set m0 : ℕ → ℝ := fun n => ∫ p, (B.o n p.1).Φ (((F n).m p.1).X (Frozen.Core.thS 0 p.2))
    ∂(PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ()) _) with hm0
  have hlim : Tendsto m0 atTop (𝓝 L) := B.lim
  set r : ℕ → ℝ := fun n => Real.sqrt (Fintype.card (Fin (N n))) with hr
  have hrt : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.comp (D.card_tendsto hM)
  have ht : Tendsto (fun n => τ / 2 * r n - C) atTop atTop :=
    tendsto_atTop_add_const_right _ (-C) (hrt.const_mul_atTop (half_pos hτ))
  have hb : Tendsto (fun n => C / (τ / 2 * r n - C) ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp ht).const_div_atTop C
  have hb' : Tendsto (fun n => (ENNReal.ofReal (C / (τ / 2 * r n - C) ^ 2)).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((ENNReal.continuous_ofReal.tendsto' 0 0 ENNReal.ofReal_zero).comp hb)
    rw [ENNReal.toReal_zero] at h
    exact h
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hb'
  filter_upwards [ht.eventually (eventually_gt_atTop 0), hrt.eventually (eventually_gt_atTop 0),
    (Metric.tendsto_nhds.1 hlim) (τ / 2) (half_pos hτ)] with n htn hrn hmn
  have h3 := ((hC n (B.o n) (B.meas n) (B.norm n) (B.zero n) 1 ⟨zero_le_one, le_rfl⟩).2 (B.normW n)).2.2 _ htn
  set Z : ((Fin (N n) → Y) × (Fin (M n) → Unit)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => (B.o n ω.1).Φ (sad ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) ω) with hZd
  have hZ : Continuous Z :=
    (B.normW n).hC1.continuous.comp (continuous_fst.prodMk (GalFam.continuous_sad _ _))
  have hinv : ∀ ω, Z (Sm (Tm ω)) = Z ω := fun ω => by
    have e1 : (Sm (Tm (K := Fin (K + 1) ⊕ Fin (K + 1)) ω)).1 = ω.1 := Prod.ext rfl (funext fun _ => rfl)
    simp only [hZd, sad_inv, e1]
  have htr := transfer PL hZ hinv (m0 n) (τ / 2)
  have er : (C + (τ / 2 * r n - C)) / r n = τ / 2 := by field_simp; ring
  have h3' : (PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ())
      (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)))) {ω | τ / 2 ≤ |Z ω - m0 n|} ≤
      ENNReal.ofReal (C / (τ / 2 * r n - C) ^ 2) := by
    have h4 : (PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ())
      (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))))
        {ω | (C + (τ / 2 * r n - C)) / r n ≤ |Z ω - m0 n|} ≤ ENNReal.ofReal (C / (τ / 2 * r n - C) ^ 2) := h3
    rwa [er] at h4
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono fun ω hω => ?_).trans (htr.trans_le h3'))
  have hω' : τ < |Z (Sm ω) - L| := by
    have h : τ < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) L := hω
    have eZ : Z (Sm ω) = ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j) :=
      B.comp n _ _
    rwa [Real.dist_eq, ← eZ] at h
  show τ / 2 ≤ |Z (Sm ω) - m0 n|
  have h1 := abs_sub_le (Z (Sm ω)) (m0 n) L
  rw [Real.dist_eq] at hmn
  linarith

end Fix

/-! ### `thm:convex`, class (b), for parametric losses -/

section Main

variable [MeasurableSpace Y] [BorelSpace Y]
variable {ℓ : Y → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ Cy : ℝ} (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
  {T α : ℝ} {PL : Measure Y} [IsGaussian PL] {N M : ℕ → ℕ}

include Hr in
/-- **`thm:convex`, class (b), for smooth convex parametric losses `ℓ(z; y)`** with Gaussian labels in a
finite-dimensional space `Y`, under the label regularity `GenLossY` (which gives the row-input part of (A1) for the
regularised problems): `ζ_n` at the gradient flow converges in probability to `lim_{ε,δ→0} lim_{K→∞}` of the limits
of its decoupled expectations, and all the limits exist. -/
theorem convexGen_b (Hy : GenLossY ℓ Cy) (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (hgp4 : Integrable (fun ξ : Y => (iteratedDeriv 1 (ℓ ξ) 0) ^ 4) PL)
    (D : CvxFamGen Hl r T α PL N M)
    (ζ : ∀ n, (Fin (N n) → Y) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ) (hζ : UCObs ζ)
    (Lim : Idx → ℕ → ℝ) (hB : ∀ e K, Nonempty (ClassBGen (D e) hT ζ K (Lim e K)))
    (γ : ∀ n, ΩcY (Fin (N n)) (Fin (M n)) Y → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGFGen ℓ r (Xm ω) ω.1 (γ n ω)) :
    ∃ (Le : Idx → ℝ) (ℓ0 : ℝ), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ0) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cont_vGen Hl (X := Xm ω) ω.1
            (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt)))
          (trR hT (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt))) ℓ0}) atTop (𝓝 0) := by
  have hm4 : Integrable (fun ξ : Y => ‖ξ‖ ^ 4) PL :=
    (IsGaussian.memLp_id PL ((4 : ℕ) : ℝ≥0∞) (by simp)).integrable_norm_pow (by norm_num)
  refine convexGen_core Hl Hr hT hM hm4 hgp4 D ζ hζ Lim (fun e K τ hτ => ?_) γ hγ
  obtain ⟨C, hC0, hC⟩ := rowC1_gen Hl Hy e.hδ T hT.le (Kg := K + 1)
  exact (hB e K).some.fix (hC _ ((D e).hgL K)) hC0 hM hτ

end Main

/-! ### Example: the logistic GLM loss -/

/-- **The GLM logistic loss `log(1 + e^z) − y z` satisfies `GenLossY` with `C_y = 1`** (`∂_y ℓ' = −1`). -/
theorem genLossY_glmLogLoss : GenLossY glmLogLoss 1 where
  cd := by
    have e : (fun p : ℝ × ℝ => iteratedDeriv 1 (glmLogLoss p.1) p.2) =
        fun p => -iteratedDeriv 1 logistic (-p.2) - p.1 := funext fun p => by rw [glmLogLoss_deriv1]
    rw [e]
    exact ((logistic_lossHyp.cd1.comp contDiff_snd.neg).neg).sub contDiff_fst
  hy y z := by
    refine norm_fderiv_le_of_lip' ℝ zero_le_one (Eventually.of_forall fun y' => ?_)
    simp only [glmLogLoss_deriv1, Real.norm_eq_abs, one_mul]
    rw [show -iteratedDeriv 1 logistic (-z) - y' - (-iteratedDeriv 1 logistic (-z) - y) = -(y' - y) by ring, abs_neg]

end FrozenCGMT.BENRow
