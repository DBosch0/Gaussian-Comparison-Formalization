/-
**`thm:longtime`(i) for the concrete gradient descent.** On `ℝ^p` (Euclidean) with data `x` (the matrix `G`,
`X = sG`, `s = 1/√p`), per-row losses `ℓ_i` with `ℓ_i' = ℓ1 i`, `ℓ_i'' = ℓ2 i`, and regulariser `r` with `r' = r1`,
`r'' = r2`:

* `Fc`: `∇Φ(w) = Σ_i s ℓ_i'(z_i) G_i + Σ_j r'(w_j) e_j`, `z_i = s⟨G_i, w⟩`
  (`Φ(w) = Σ_i ℓ_i((Xw)_i) + Σ_j r(w_j)`, `hasFDerivAt_Φc`);
* `DFc`: `∇²Φ(w) = Σ_i s²ℓ_i''(z_i) G_iG_iᵀ + Σ_j r''(w_j) e_je_jᵀ` (`hasFDerivAt_Fc`, `continuous_DFc`, `DFc_sym`);
* `DFc_quad`: `⟨∇²Φ(w)v, v⟩ = Q(ℓ''(z), r''(w), v)` (the identity behind (S));
* `DFc_upper`: if `‖Gv‖ ≤ R√p` for unit `v`, then `⟨∇²Φ(w)v, v⟩ ≤ (d₁R² + Λ)‖v‖²`.

`longtime_concrete`: under `n/p → α ≥ 1`, `d₀ ≤ ℓ'' ≤ d₁`, the hypotheses of `prop:Scrit` and
`η(d₁(√α+2)² + Λ) ≤ 1`, if `‖∇Φ(w_{T₀})‖ ≤ μϱ√p` with probability → 1 (from `g_{T₀} → g^DMFT_{T₀} < μϱ`, which needs
`thm:nonconvex`), then the conclusions of `thm:longtime`(i) hold with probability → 1. The upper bound on the
Hessian comes from `opnorm_tail` (`‖X‖ ≤ √α + 2` with probability → 1).
-/
import FrozenCGMT.LongTime.Prob
import FrozenCGMT.Gaussian.OpNorm

open MeasureTheory ProbabilityTheory Real Finset Filter Topology Metric
open scoped InnerProductSpace RealInnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.LongTime

open FrozenCGMT.Gauss

section Model

variable {n p : ℕ} (x : Fin (n * p + p + n + 1) → ℝ) (s : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin p)

/-- The row `G_i` as a vector. -/
noncomputable def grow (i : Fin n) : E := WithLp.toLp 2 fun j => x (iG i j)

/-- The basis vector `e_j`. -/
noncomputable abbrev ebas (j : Fin p) : E := EuclideanSpace.single j 1

lemma inner_grow (i : Fin n) (w : E) : ⟪grow x i, w⟫ = ∑ j, x (iG i j) * w j := by
  simp only [grow, PiLp.inner_apply, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma inner_ebas (j : Fin p) (w : E) : ⟪ebas j, w⟫ = w j := by
  simp [ebas, EuclideanSpace.inner_single_left]

variable (ℓ1 ℓ2 : Fin n → ℝ → ℝ) (r1 r2 : ℝ → ℝ)

/-- `z_i(w) = s⟨G_i, w⟩ = (Xw)_i`. -/
noncomputable def zc (i : Fin n) (w : E) : ℝ := s * ⟪grow x i, w⟫

/-- The gradient `∇Φ`. -/
noncomputable def Fc (w : E) : E :=
  ∑ i, (s * ℓ1 i (zc x s i w)) • grow x i + ∑ j, r1 (w j) • ebas j

/-- The Hessian `∇²Φ`. -/
noncomputable def DFc (w : E) : E →L[ℝ] E :=
  ∑ i, (s ^ 2 * ℓ2 i (zc x s i w)) • (innerSL ℝ (grow x i)).smulRight (grow x i) +
    ∑ j, r2 (w j) • (innerSL ℝ (ebas j)).smulRight (ebas j)

lemma DFc_apply (w v : E) : DFc x s ℓ2 r2 w v =
    ∑ i, (s ^ 2 * ℓ2 i (zc x s i w) * ⟪grow x i, v⟫) • grow x i + ∑ j, (r2 (w j) * ⟪ebas j, v⟫) • ebas j := by
  simp only [DFc, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

lemma DFc_inner (w u v : E) : ⟪DFc x s ℓ2 r2 w u, v⟫ =
    ∑ i, s ^ 2 * ℓ2 i (zc x s i w) * ⟪grow x i, u⟫ * ⟪grow x i, v⟫ + ∑ j, r2 (w j) * u j * v j := by
  rw [DFc_apply, inner_add_left, sum_inner, sum_inner]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, inner_ebas, inner_ebas]

lemma DFc_sym (w u v : E) : ⟪DFc x s ℓ2 r2 w u, v⟫ = ⟪u, DFc x s ℓ2 r2 w v⟫ := by
  rw [show ⟪u, DFc x s ℓ2 r2 w v⟫ = ⟪DFc x s ℓ2 r2 w v, u⟫ from real_inner_comm _ _, DFc_inner, DFc_inner]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

/-- **The Hessian identity** behind (S). -/
lemma DFc_quad (w v : E) : ⟪DFc x s ℓ2 r2 w v, v⟫ =
    quadH s (fun i => ℓ2 i (zc x s i w)) (fun j => r2 (w j)) x (fun j => v j) := by
  rw [DFc_inner]
  unfold quadH
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_grow]
    have : ∑ j, s * x (iG i j) * v j = s * ∑ j, x (iG i j) * v j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  · exact Finset.sum_congr rfl fun j _ => by ring

variable {ℓ1 ℓ2 r1 r2}

lemma hasFDerivAt_zc (i : Fin n) (w : E) : HasFDerivAt (zc x s i) (s • innerSL ℝ (grow x i)) w := by
  have := ((innerSL ℝ (grow x i)).hasFDerivAt (x := w)).const_mul s
  exact this

lemma hasFDerivAt_coord (j : Fin p) (w : E) : HasFDerivAt (fun w : E => w j) (innerSL ℝ (ebas j)) w := by
  have := (innerSL ℝ (ebas j)).hasFDerivAt (x := w)
  have e : (fun w : E => w j) = fun w => innerSL ℝ (ebas j) w := by
    funext w'; rw [innerSL_apply_apply, inner_ebas]
  rw [e]; exact this

lemma continuous_coord (j : Fin p) : Continuous fun w : E => w j :=
  continuous_iff_continuousAt.2 fun w => (hasFDerivAt_coord j w).continuousAt

lemma continuous_zc (i : Fin n) : Continuous (zc x s i) :=
  continuous_iff_continuousAt.2 fun w => (hasFDerivAt_zc x s i w).continuousAt

/-- **`∇²Φ` is the derivative of `∇Φ`.** -/
theorem hasFDerivAt_Fc (hℓ : ∀ i t, HasDerivAt (ℓ1 i) (ℓ2 i t) t) (hr : ∀ t, HasDerivAt r1 (r2 t) t) (w : E) :
    HasFDerivAt (Fc x s ℓ1 r1) (DFc x s ℓ2 r2 w) w := by
  have h1 : ∀ i ∈ (univ : Finset (Fin n)), HasFDerivAt (fun w => (s * ℓ1 i (zc x s i w)) • grow x i)
      ((s ^ 2 * ℓ2 i (zc x s i w)) • (innerSL ℝ (grow x i)).smulRight (grow x i)) w := by
    intro i _
    have hc : HasFDerivAt (fun w => s * ℓ1 i (zc x s i w))
        (s • ℓ2 i (zc x s i w) • s • innerSL ℝ (grow x i)) w :=
      ((hℓ i _).comp_hasFDerivAt w (hasFDerivAt_zc x s i w)).const_mul s
    refine (hc.smul_const (grow x i)).congr_fderiv ?_
    ext1 v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul,
      innerSL_apply_apply, smul_eq_mul]
    congr 1; ring
  have h2 : ∀ j ∈ (univ : Finset (Fin p)), HasFDerivAt (fun w : E => r1 (w j) • ebas j)
      (r2 (w j) • (innerSL ℝ (ebas j)).smulRight (ebas j)) w := by
    intro j _
    have hc : HasFDerivAt (fun w : E => r1 (w j)) (r2 (w j) • innerSL ℝ (ebas j)) w :=
      (hr (w j)).comp_hasFDerivAt w (hasFDerivAt_coord j w)
    refine (hc.smul_const (ebas j)).congr_fderiv ?_
    ext1 v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul,
      innerSL_apply_apply, smul_eq_mul]
  have := (HasFDerivAt.sum h1).add (HasFDerivAt.sum h2)
  have e : Fc x s ℓ1 r1 = fun y => (∑ i ∈ univ, fun w => (s * ℓ1 i (zc x s i w)) • grow x i) y +
      (∑ j ∈ univ, fun w : E => r1 (w j) • ebas j) y := by
    funext y; simp only [Fc, Finset.sum_apply]
  rw [e]; exact this

theorem continuous_DFc (hℓc : ∀ i, Continuous (ℓ2 i)) (hrc : Continuous r2) : Continuous (DFc x s ℓ2 r2) := by
  unfold DFc
  refine (continuous_finsetSum _ fun i _ => ?_).add (continuous_finsetSum _ fun j _ => ?_)
  · have : Continuous fun w : E => s ^ 2 * ℓ2 i (zc x s i w) :=
      continuous_const.mul ((hℓc i).comp (continuous_zc x s i))
    exact this.smul continuous_const
  · have : Continuous fun w : E => r2 (w j) := hrc.comp (continuous_coord j)
    exact this.smul continuous_const

/-- `Φ = Σ ℓ_i(z_i) + Σ r(w_j)` has gradient `Fc`. -/
theorem hasFDerivAt_Φc {ℓ0 : Fin n → ℝ → ℝ} {r0 : ℝ → ℝ} (hℓ0 : ∀ i t, HasDerivAt (ℓ0 i) (ℓ1 i t) t)
    (hr0 : ∀ t, HasDerivAt r0 (r1 t) t) (w : E) :
    HasFDerivAt (fun w : E => ∑ i, ℓ0 i (zc x s i w) + ∑ j, r0 (w j)) (innerSL ℝ (Fc x s ℓ1 r1 w)) w := by
  have h1 : ∀ i ∈ (univ : Finset (Fin n)), HasFDerivAt (fun w => ℓ0 i (zc x s i w))
      (ℓ1 i (zc x s i w) • s • innerSL ℝ (grow x i)) w := fun i _ =>
    (hℓ0 i _).comp_hasFDerivAt w (hasFDerivAt_zc x s i w)
  have h2 : ∀ j ∈ (univ : Finset (Fin p)), HasFDerivAt (fun w : E => r0 (w j))
      (r1 (w j) • innerSL ℝ (ebas j)) w := fun j _ => (hr0 (w j)).comp_hasFDerivAt w (hasFDerivAt_coord j w)
  have := (HasFDerivAt.sum h1).add (HasFDerivAt.sum h2)
  have e : (fun w : E => ∑ i, ℓ0 i (zc x s i w) + ∑ j, r0 (w j)) = fun y =>
      (∑ i ∈ univ, fun w => ℓ0 i (zc x s i w)) y + (∑ j ∈ univ, fun w : E => r0 (w j)) y := by
    funext y; simp only [Finset.sum_apply]
  rw [e]
  refine this.congr_fderiv ?_
  ext1 v
  simp only [innerSL_apply_apply, Fc, sum_inner, inner_add_left, real_inner_smul_left,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Upper bound** on the operator-norm event. -/
lemma DFc_upper {d1 Λ R : ℝ} (hp : 0 < p) (hd1 : 0 ≤ d1) (hℓ : ∀ i t, ℓ2 i t ≤ d1) (hΛ : ∀ t, r2 t ≤ Λ)
    (hs : s = 1 / √p) (hG : ∀ v ∈ Sph p, enrm (Gv x v) ≤ R * √p) (w v : E) :
    ⟪DFc x s ℓ2 r2 w v, v⟫ ≤ (d1 * R ^ 2 + Λ) * ‖v‖ ^ 2 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  -- `Σ_i ⟪G_i, v⟫² = ‖Gv‖² ≤ R²p‖v‖²`
  have hGv : ∑ i, ⟪grow x i, v⟫ ^ 2 ≤ R ^ 2 * p * ‖v‖ ^ 2 := by
    have e : ∑ i, ⟪grow x i, v⟫ ^ 2 = enrm (Gv x (fun j => v j)) ^ 2 := by
      rw [enrm_sq]; exact Finset.sum_congr rfl fun i _ => by rw [inner_grow]; rfl
    rw [e]
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · have : v = 0 := norm_eq_zero.1 h0.symm
      subst this
      have : Gv x (fun j => (0 : E) j) = 0 := by ext i; simp [Gv]
      rw [this]; simp [enrm]
    · set u : Fin p → ℝ := (‖v‖)⁻¹ • fun j => v j
      have hu : u ∈ Sph p := by
        show enrm u = 1
        rw [enrm_smul, enrm_eq_norm, abs_inv, abs_norm, inv_mul_cancel₀ h0.ne']
      have hlin : Gv x (fun j => v j) = ‖v‖ • Gv x u := by
        ext i; simp only [Gv, u, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by field_simp
      rw [hlin, enrm_smul, abs_norm, mul_pow]
      have := hG u hu
      have h2 : enrm (Gv x u) ^ 2 ≤ (R * √p) ^ 2 := pow_le_pow_left₀ (enrm_nonneg _) this 2
      rw [mul_pow, Real.sq_sqrt hp'.le] at h2
      nlinarith [sq_nonneg ‖v‖]
  rw [DFc_inner]
  have hs2 : s ^ 2 = 1 / p := by rw [hs, div_pow, Real.sq_sqrt hp'.le]; ring
  have t1 : ∑ i, s ^ 2 * ℓ2 i (zc x s i w) * ⟪grow x i, v⟫ * ⟪grow x i, v⟫ ≤
      s ^ 2 * d1 * ∑ i, ⟪grow x i, v⟫ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hℓ i (zc x s i w)
    have h0 : 0 ≤ s ^ 2 * ⟪grow x i, v⟫ ^ 2 := by positivity
    calc s ^ 2 * ℓ2 i (zc x s i w) * ⟪grow x i, v⟫ * ⟪grow x i, v⟫
        = (s ^ 2 * ⟪grow x i, v⟫ ^ 2) * ℓ2 i (zc x s i w) := by ring
      _ ≤ (s ^ 2 * ⟪grow x i, v⟫ ^ 2) * d1 := mul_le_mul_of_nonneg_left this h0
      _ = s ^ 2 * d1 * ⟪grow x i, v⟫ ^ 2 := by ring
  have t2 : ∑ j, r2 (w j) * v j * v j ≤ Λ * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := hΛ (w j)
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v j)]
  have t3 : s ^ 2 * d1 * ∑ i, ⟪grow x i, v⟫ ^ 2 ≤ d1 * R ^ 2 * ‖v‖ ^ 2 := by
    rw [hs2]
    calc 1 / (p:ℝ) * d1 * ∑ i, ⟪grow x i, v⟫ ^ 2 ≤ 1 / p * d1 * (R ^ 2 * p * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hGv (by positivity)
      _ = d1 * R ^ 2 * ‖v‖ ^ 2 := by field_simp
  nlinarith

end Model

/-- **`thm:longtime`(i) for gradient descent on `Φ = Σℓ_i((Xw)_i) + Σr(w_j)`, with probability → 1.** -/
theorem longtime_concrete (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (nseq : ℕ → ℕ)
    {α d0 d1 μ a Λ L3 δ δ' ε' ϱ η : ℝ} (hα : 1 ≤ α) (hd0 : 0 < d0)
    (hr : Tendsto (fun p : ℕ => (nseq p : ℝ) / p) atTop (𝓝 α))
    (ℓ1 ℓ2 : ∀ p, (Fin (nseq p * p + p + nseq p + 1) → ℝ) → Fin (nseq p) → ℝ → ℝ)
    (hℓ : ∀ p x i t, HasDerivAt (ℓ1 p x i) (ℓ2 p x i t) t) (hℓc : ∀ p x i, Continuous (ℓ2 p x i))
    (hd01 : d0 ≤ d1) (hℓ0 : ∀ p x i t, d0 ≤ ℓ2 p x i t) (hℓ1 : ∀ p x i t, ℓ2 p x i t ≤ d1)
    {r1 r2 : ℝ → ℝ} (hrd : ∀ t, HasDerivAt r1 (r2 t) t)
    (hrc : Continuous r2) (hL3 : 0 ≤ L3) (hL : ∀ s t, |r2 s - r2 t| ≤ L3 * |s - t|)
    (ha : ∀ t, -a ≤ r2 t) (hΛ : ∀ t, r2 t ≤ Λ) (hδ : 0 < δ) (hδ' : 0 < δ') (hε' : 0 < ε')
    (hc : (μ : EReal) < AOstar d0 α (-a)
      (Mcoup (flatMeasure (ρ.map r2) a (L3 * δ + δ') (by positivity : 0 ≤ (ϱ / δ) ^ 2 + ε'))))
    (hμ : 0 < μ) (hμL : μ ≤ d1 * (√α + 2) ^ 2 + Λ) (hη : 0 < η) (hηL : η * (d1 * (√α + 2) ^ 2 + Λ) ≤ 1)
    (w0 : ∀ p, (Fin (nseq p * p + p + nseq p + 1) → ℝ) → EuclideanSpace ℝ (Fin p))
    (hW : ∀ φ : ℝ → ℝ, Continuous φ → (∀ t, 0 ≤ φ t ∧ φ t ≤ 1) → ∀ ε > 0,
      Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
        {x | ε < |(p : ℝ)⁻¹ * ∑ j, φ (w0 p x j) - ∫ t, φ t ∂ρ|}) atTop (𝓝 0))
    (hG : Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ¬ ‖Fc x (1 / √p) (ℓ1 p x) r1 (w0 p x)‖ ≤ μ * (ϱ * √p)}) atTop (𝓝 0))
    (w : ∀ p, (Fin (nseq p * p + p + nseq p + 1) → ℝ) → ℕ → EuclideanSpace ℝ (Fin p))
    (hw0 : ∀ p x, w p x 0 = w0 p x)
    (hstep : ∀ p x t, w p x (t + 1) = w p x t - η • Fc x (1 / √p) (ℓ1 p x) r1 (w p x t)) :
    Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ¬ GDConcl (Fc x (1 / √p) (ℓ1 p x) r1) (DFc x (1 / √p) (ℓ2 p x) r2) (w0 p x) (ϱ * √p) μ η
        (w p x)}) atTop (𝓝 0) := by
  have hd1 : 0 ≤ d1 := hd0.le.trans hd01
  have hU : Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ¬ ∀ w ∈ closedBall (w0 p x) (ϱ * √p), ∀ v,
        ⟪DFc x (1 / √p) (ℓ2 p x) r2 w v, v⟫ ≤ (d1 * (√α + 2) ^ 2 + Λ) * ‖v‖ ^ 2}) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
      ((Filter.eventually_gt_atTop 0).mono fun p hp => measureReal_mono fun x hx => ?_)
      (opnorm_tail nseq (by linarith) hr one_pos)
    by_contra hc
    refine hx fun w _ v => DFc_upper x _ hp hd1 (hℓ1 p x) hΛ rfl (fun u hu => ?_) w v
    by_contra h'
    refine hc ⟨u, hu, ?_⟩
    have : √α + 1 + 1 = √α + 2 := by ring
    rw [this]; exact lt_of_not_ge h'
  exact longtime_i_scrit ρ nseq hα hd0 hr hrc hL3 hL ha hΛ hδ hδ' hε' hc hμ hμL hη hηL
    (fun p x => Fc x (1 / √p) (ℓ1 p x) r1) (fun p x => DFc x (1 / √p) (ℓ2 p x) r2)
    (fun p x w => hasFDerivAt_Fc x _ (hℓ p x) hrd w) (fun p x => continuous_DFc x _ (hℓc p x) hrc)
    (fun p x w u v => DFc_sym x _ _ _ w u v)
    (fun p x w v => ⟨fun i => ℓ2 p x i (zc x (1 / √p) i w), fun i => hℓ0 p x i _, DFc_quad x _ _ _ w v⟩)
    w0 hW hU hG w hw0 hstep

end FrozenCGMT.LongTime
