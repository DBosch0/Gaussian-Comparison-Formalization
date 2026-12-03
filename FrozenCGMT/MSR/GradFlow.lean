/-
**Continuous-time limit of non-convex gradient descent** (`rem:gd-ct`).

Let `γ' = -∇Φ(γ)`, `γ(0) = w₀`, for `Φ(w) = Σ_i ℓ((Xw)_i; y_i) + Σ_j r(w_j)` without convexity, and fix times
`τ_1, …, τ_m ∈ [0, 𝒯]`. Let `L_k` be the DMFT law of `(w_{⌊τ_i/η_k⌋})_i` for gradient descent with `k + 1` steps of size
`η_k = 𝒯/(k+1)`. Then (`gradflow_limit`)
* `L_k` converges in `W₂` to a law `L_∞`, with `W₂(L_k, L_∞) ≤ C/(k+1)`;
* the empirical law of `(γ_j(τ_1), …, γ_j(τ_m))_j` converges to `L_∞` in probability, for test functions of quadratic
  growth. In particular the correlations `p⁻¹γ(τ_a)·γ(τ_b)` converge (`gradflow_corr`).

The Euler error is `O(η)` uniformly in `n`: on the event `‖X‖ ≤ √α + 2`, `∇Φ` is Lipschitz (`gΦ_lip`), and
`p^{-1/2}‖∇Φ(w₀)‖` is bounded in probability (`grad0_bdd`). The limits in `n` and `k` are exchanged by
`W2.longtime_zeta`.
-/
import FrozenCGMT.MSR.LongTimeGD
import FrozenCGMT.LongTime.Euler
import FrozenCGMT.BEN.Flow

open Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology
open FrozenCGMT.LongTime FrozenCGMT.Bridge
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

/-- A symmetric operator with `|⟨Hv, v⟩| ≤ L‖v‖²` has norm at most `L`. -/
lemma norm_le_of_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : E →L[ℝ] E}
    (hs : ∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫) {L : ℝ} (hL : 0 ≤ L) (h : ∀ v, |⟪H v, v⟫| ≤ L * ‖v‖ ^ 2) : ‖H‖ ≤ L := by
  refine H.opNorm_le_bound hL fun u => ?_
  by_cases h0 : H u = 0
  · rw [h0, norm_zero]; positivity
  have hp : 0 < ‖H u‖ := norm_pos_iff.2 h0
  set c := ‖u‖ / ‖H u‖
  set v := c • H u
  have hv : ‖v‖ = ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [c]; field_simp
  have e1 : ⟪H u, v⟫ = ‖u‖ * ‖H u‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [c]; field_simp
  have e2 : 4 * ⟪H u, v⟫ = ⟪H (u + v), u + v⟫ - ⟪H (u - v), u - v⟫ := by
    have : ⟪H v, u⟫ = ⟪H u, v⟫ := by rw [hs, real_inner_comm]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, this]
    ring
  have h1 := (abs_le.1 (h (u + v))).2
  have h2 := (abs_le.1 (h (u - v))).1
  have h3 := parallelogram_law_with_norm ℝ u v
  have hu : 0 < ‖u‖ := norm_pos_iff.2 fun hu => h0 (by rw [hu, map_zero])
  have h4 : 4 * (‖u‖ * ‖H u‖) ≤ 4 * (L * ‖u‖ ^ 2) := by
    rw [← e1, e2]
    rw [hv] at h3
    have : L * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) = L * (2 * (‖u‖ ^ 2 + ‖u‖ ^ 2)) := by rw [h3]
    linarith
  have h5 : ‖u‖ * ‖H u‖ ≤ ‖u‖ * (L * ‖u‖) := by nlinarith
  exact le_of_mul_le_mul_left h5 hu

namespace GDPop

/-- The same problem with another step size. -/
noncomputable def withη (D : GDPop) (η : ℝ) : GDPop := { D with G := { D.G with η := η } }

variable (D : GDPop)

/-- The Lipschitz constant of `∇Φ` on the event `‖X‖ ≤ √α + 2`. -/
noncomputable def lipC : ℝ := |D.G.C| * (√D.α + 2) ^ 2 + |D.G.C| + 1

lemma lipC_pos : 0 < D.lipC := by unfold lipC; positivity

lemma abs_dlp (y t : ℝ) : |deriv (D.G.lp y) t| ≤ |D.G.C| := by
  rw [← iteratedDeriv_one]; exact (D.G.bl y 1 (by simp) t).trans (le_abs_self _)

lemma abs_drp (t : ℝ) : |deriv D.G.rp t| ≤ |D.G.C| := by
  rw [← iteratedDeriv_one]; exact (D.G.br 1 (by simp) t).trans (le_abs_self _)

/-- **`∇Φ` is Lipschitz when `‖X‖ ≤ √α + 2`.** -/
theorem gΦ_lip {n p : ℕ} (hp : 0 < p) (ω : Ωg (Fin n) (Fin p))
    (hX : ∀ v ∈ Sph p, enrm (Gv (xg ω.2) v) ≤ (√D.α + 2) * √p) (x y : EuclideanSpace ℝ (Fin p)) :
    ‖D.gΦ ω x - D.gΦ ω y‖ ≤ D.lipC * ‖x - y‖ := by
  have hH : ∀ w, ‖D.hΦ ω w‖ ≤ D.lipC := fun w => by
    refine norm_le_of_quad (fun u v => DFc_sym _ _ _ _ w u v) D.lipC_pos.le fun v => ?_
    show |⟪D.hΦ ω w v, v⟫| ≤ _
    have h1 := DFc_upper (ℓ2 := fun i => deriv (D.G.lp (ω.1.1 i))) (r2 := deriv D.G.rp) (xg ω.2) _ hp
      (abs_nonneg D.G.C) (fun i t => (abs_le.1 (D.abs_dlp _ t)).2) (fun t => (abs_le.1 (D.abs_drp t)).2) rfl hX w v
    have h2 := DFc_upper (ℓ2 := fun i t => -deriv (D.G.lp (ω.1.1 i)) t) (r2 := fun t => -deriv D.G.rp t)
      (xg ω.2) _ hp (abs_nonneg D.G.C) (fun i t => by linarith [(abs_le.1 (D.abs_dlp (ω.1.1 i) t)).1])
      (Λ := |D.G.C|) (fun t => by linarith [(abs_le.1 (D.abs_drp t)).1]) rfl hX w v
    have e : ⟪DFc (xg ω.2) (1 / √p) (fun i t => -deriv (D.G.lp (ω.1.1 i)) t) (fun t => -deriv D.G.rp t) w v, v⟫ =
        -⟪D.hΦ ω w v, v⟫ := by
      rw [hΦ, DFc_inner, DFc_inner, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    rw [e] at h2
    have h1' : ⟪D.hΦ ω w v, v⟫ ≤ (|D.G.C| * (√D.α + 2) ^ 2 + |D.G.C|) * ‖v‖ ^ 2 := h1
    have h3 : (|D.G.C| * (√D.α + 2) ^ 2 + |D.G.C|) * ‖v‖ ^ 2 ≤ D.lipC * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by unfold lipC; linarith) (sq_nonneg _)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w _ => (D.hasFDerivAt_gΦ ω w).hasFDerivWithinAt) (fun w _ => hH w) convex_univ (Set.mem_univ y)
    (Set.mem_univ x)

/-- `-∇Φ` is `C¹` and globally Lipschitz for every `X`, so **the gradient flow exists**. -/
theorem flow_exists {n p : ℕ} (hp : 0 < p) (ω : Ωg (Fin n) (Fin p)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin p), γ 0 = D.wv ω 0 ∧ IsFlow (fun w => -D.gΦ ω w) γ := by
  -- a bound on `‖Gv‖` over the sphere
  set R := √(∑ i, ∑ j, xg ω.2 (iG i j) ^ 2) with hR
  have hG : ∀ v ∈ Sph p, enrm (Gv (xg ω.2) v) ≤ R := fun v hv => by
    have hv1 : ∑ j, v j ^ 2 = 1 := by
      have h := enrm_sq v
      rw [show enrm v = 1 from hv] at h
      simpa using h.symm
    refine Real.le_sqrt_of_sq_le ?_
    rw [enrm_sq]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => xg ω.2 (iG i j)) v
    rw [hv1, mul_one] at h
    exact h
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hp' : 0 < √(p:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp)
  -- `gΦ_lip` for a larger `α`
  set D' : GDPop := { D with α := (R / √p) ^ 2, hα := sq_nonneg _ }
  have hX : ∀ v ∈ Sph p, enrm (Gv (xg ω.2) v) ≤ (√D'.α + 2) * √p := fun v hv => by
    refine (hG v hv).trans ?_
    show R ≤ (√((R / √p) ^ 2) + 2) * √p
    rw [Real.sqrt_sq (by positivity), add_mul, div_mul_cancel₀ _ hp'.ne']
    linarith
  have hl := D'.gΦ_lip hp ω hX
  have hlip : LipschitzWith D'.lipC.toNNReal fun w => -D.gΦ ω w := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ D'.lipC_pos.le, dist_eq_norm, dist_eq_norm, neg_sub_neg, norm_sub_rev]
    exact hl x y
  have hc : ContDiff ℝ 1 (D.gΦ ω) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun w => (D.hasFDerivAt_gΦ ω w).differentiableAt, ?_⟩
    rw [show fderiv ℝ (D.gΦ ω) = D.hΦ ω from funext fun w => (D.hasFDerivAt_gΦ ω w).fderiv]
    exact D.continuous_hΦ ω
  obtain ⟨γ, h0, h⟩ := FrozenCGMT.BENP.flow_exists hlip hc.neg (D.wv ω 0)
  exact ⟨γ, h0, IsFlow.of_hasDerivAt h⟩

/-- The sizes `p = q_k → ∞` with `n = αp` (any `α > 0`). -/
structure SizesP (q : ℕ → ℕ) : Prop where
  hα : 0 < D.α
  pos : ∀ k, 0 < q k
  lim : Tendsto q atTop atTop
  hn : ∀ k, (D.Nn (q k) : ℝ) = D.α * q k

variable {D} {q : ℕ → ℕ}

lemma SizesQ.sizesP (Z : D.SizesQ q) : D.SizesP q := ⟨zero_lt_one.trans_le Z.hα, Z.pos, Z.lim, Z.hn⟩

lemma SizesP.grow (Z : D.SizesP q) : D.Grow (fun k => Fin (D.Nn (q k))) (fun k => Fin (q k)) where
  hα := Z.hα
  hnp k := by simpa using Z.hn k
  hn := by
    simp only [Fintype.card_fin, Z.hn]
    exact (tendsto_natCast_atTop_atTop.comp Z.lim).const_mul_atTop Z.hα

lemma SizesP.neκ (Z : D.SizesP q) (k : ℕ) : Nonempty (Fin (q k)) := ⟨⟨0, Z.pos k⟩⟩

lemma SizesP.neι (Z : D.SizesP q) (k : ℕ) : Nonempty (Fin (D.Nn (q k))) := by
  refine ⟨⟨0, ?_⟩⟩
  have h : (0:ℝ) < D.Nn (q k) := by
    rw [Z.hn]
    exact mul_pos Z.hα (by exact_mod_cast Z.pos k)
  exact_mod_cast h

lemma SizesP.withη (Z : D.SizesP q) (η : ℝ) : (D.withη η).SizesP q := ⟨Z.hα, Z.pos, Z.lim, Z.hn⟩

/-- **`‖X‖ ≤ √α + 2` with probability tending to one.** -/
theorem opnorm_event (Z : D.SizesP q) :
    Tendsto (fun k => (D.Pq q k).real {ω | ¬ ∀ v ∈ Sph (q k), enrm (Gv (xg ω.2) v) ≤ (√D.α + 2) * √(q k)})
      atTop (𝓝 0) := by
  have hr : Tendsto (fun p : ℕ => (D.Nn p : ℝ) / p) atTop (𝓝 D.α) :=
    (tendsto_nat_ceil_mul_div_atTop Z.hα.le).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_)
    ((opnorm_tail D.Nn Z.hα hr one_pos).comp Z.lim)
  set B : Set (Fin (D.Nn (q k) * q k + q k + D.Nn (q k) + 1) → ℝ) :=
    {x | ∃ v ∈ Sph (q k), (√D.α + 1 + 1) * √(q k) < enrm (Gv x v)}
  have hB : ∀ x x', (∀ i j, x (iG i j) = x' (iG i j)) → x ∈ B → x' ∈ B := by
    rintro x x' h ⟨v, h1, h2⟩
    have e : Gv x v = Gv x' v := by funext i; simp only [Gv, h]
    exact ⟨v, h1, by rwa [← e]⟩
  refine le_trans (measureReal_mono fun ω hω => ?_) (D.pg_le_gauss B hB)
  by_contra hc
  refine hω fun u hu => ?_
  by_contra h'
  refine hc ⟨u, hu, ?_⟩
  rw [show √D.α + 1 + 1 = √D.α + 2 by ring]
  exact lt_of_not_ge h'

variable (D) in
/-- A bound on `p^{-1/2}‖∇Φ(w₀)‖`, from the DMFT law of one gradient step of size 1. -/
noncomputable def g0C : ℝ := √(∫ y, (y 1 - y 0) ^ 2 ∂((D.withη 1).dmft 1) + 1)

/-- **`p^{-1/2}‖∇Φ(w₀)‖` is bounded in probability.** -/
theorem grad0_bdd (Z : D.SizesP q) :
    Tendsto (fun k => (D.Pq q k).real {ω | ¬ ‖D.gΦ ω (D.wv ω 0)‖ ≤ D.g0C * √(q k)}) atTop (𝓝 0) := by
  have := Z.neκ
  have := Z.neι
  set D1 := D.withη 1
  have : ∀ k, Nonempty (Fin (D1.Nn (q k))) := (Z.withη 1).neι
  have hb : ∀ y : EuclideanSpace ℝ (Fin (1 + 1)), |(y 1 - y 0) ^ 2| ≤ 4 * (1 + ‖y‖ ^ 2) := fun y => by
    have h1 : |y 1| ≤ ‖y‖ := PiLp.norm_apply_le y _
    have h2 : |y 0| ≤ ‖y‖ := PiLp.norm_apply_le y _
    have h3 : |y 1 - y 0| ≤ 2 * ‖y‖ := (abs_sub _ _).trans (by linarith)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) h3 2]
  have h := (traj_weak (D := D1) (M := 1) (Z.withη 1).grow one_pos).2 (fun y => (y 1 - y 0) ^ 2) 4
    (by fun_prop) (by norm_num) hb 1 one_pos
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h'
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun ω hω => ?_)) h'
  have hp : (0:ℝ) < q k := by exact_mod_cast Z.pos k
  set I := ∫ y, (y 1 - y 0) ^ 2 ∂(D1.dmft 1)
  have hI : 0 ≤ I := integral_nonneg fun y => sq_nonneg _
  have hω' : D.g0C * √(q k) < ‖D.gΦ ω (D.wv ω 0)‖ := lt_of_not_ge hω
  have h1 := pow_lt_pow_left₀ hω' (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero
  rw [mul_pow, Real.sq_sqrt hp.le, g0C, Real.sq_sqrt (by positivity)] at h1
  have e : ∫ y, (y 1 - y 0) ^ 2 ∂(empM fun j : Fin (q k) => D1.tv 1 ω j) =
      (q k : ℝ)⁻¹ * ‖D.gΦ ω (D.wv ω 0)‖ ^ 2 := by
    rw [integral_empM, Fintype.card_fin, EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : D1.wt ω 1 j = D1.wt ω 0 j - 1 * D1.gΦ ω (D1.wv ω 0) j :=
      congrArg (fun v : EuclideanSpace ℝ (Fin (q k)) => v j) (D1.wv_succ ω 0)
    show (D1.wt ω 1 j - D1.wt ω 0 j) ^ 2 = ‖D1.gΦ ω (D1.wv ω 0) j‖ ^ 2
    rw [h2, Real.norm_eq_abs, sq_abs]; ring
  have hgoal : 1 ≤ |(q k : ℝ)⁻¹ * ‖D.gΦ ω (D.wv ω 0)‖ ^ 2 - I| → ω ∈ {ω : Ωg (Fin (D.Nn (q k))) (Fin (q k)) |
      1 ≤ |∫ y, (y 1 - y 0) ^ 2 ∂(empM fun j : Fin (q k) => D1.tv 1 ω j) - I|} := fun h3 => by
    show 1 ≤ |_ - I|
    rw [e]; exact h3
  refine hgoal (le_trans ?_ (le_abs_self _))
  have h3 : I + 1 ≤ (q k : ℝ)⁻¹ * ‖D.gΦ ω (D.wv ω 0)‖ ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀ hp]; exact h1.le
  linarith

/-! ### The laws at fixed times -/

section Times

variable {m : ℕ} (𝒯 : ℝ) (τ : Fin m → ℝ)

/-- The step size `𝒯/(k+1)`. -/
noncomputable def ηk (k : ℕ) : ℝ := 𝒯 / (k + 1)

/-- The grid index of the time `τ_i`. -/
noncomputable def ix (k : ℕ) (i : Fin m) : ℕ := ⌊τ i / ηk 𝒯 k⌋₊

lemma ix_le (h𝒯 : 0 < 𝒯) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯) (k : ℕ) (i : Fin m) : ix 𝒯 τ k i < k + 1 + 1 := by
  have h1 : τ i / ηk 𝒯 k ≤ ((k + 1 : ℕ) : ℝ) := by
    rw [ηk, div_div_eq_mul_div, div_le_iff₀ h𝒯]
    push_cast
    nlinarith [(hτ i).2, Nat.cast_nonneg (α := ℝ) k]
  exact Nat.lt_succ_of_le (Nat.floor_le_of_le h1)

variable (h𝒯 : 0 < 𝒯) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯)

/-- The values of a discrete trajectory at the grid times. -/
noncomputable def sel (k : ℕ) (y : EuclideanSpace ℝ (Fin (k + 1 + 1))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => y ⟨ix 𝒯 τ k i, ix_le 𝒯 τ h𝒯 hτ k i⟩

lemma continuous_sel (k : ℕ) : Continuous (sel 𝒯 τ h𝒯 hτ k) := by unfold sel; fun_prop

lemma norm_sel_sq (k : ℕ) (y : EuclideanSpace ℝ (Fin (k + 1 + 1))) :
    ‖sel 𝒯 τ h𝒯 hτ k y‖ ^ 2 ≤ m * ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (PiLp.norm_apply_le y ⟨ix 𝒯 τ k i, ix_le 𝒯 τ h𝒯 hτ k i⟩) 2).trans (le_of_eq ?_)
  simp

variable (D) in
/-- **The DMFT law at the times `τ`**, for gradient descent with `k + 1` steps of size `𝒯/(k+1)`. -/
noncomputable def lawη (k : ℕ) : Measure (EuclideanSpace ℝ (Fin m)) :=
  ((D.withη (ηk 𝒯 k)).dmft (k + 1)).map (sel 𝒯 τ h𝒯 hτ k)

instance lawη_prob (k : ℕ) : IsProbabilityMeasure (D.lawη 𝒯 τ h𝒯 hτ k) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_sel 𝒯 τ h𝒯 hτ k).measurable.aemeasurable).2 inferInstance

lemma integrable_sq_lawη (k : ℕ) : Integrable (fun x => ‖x‖ ^ 2) (D.lawη 𝒯 τ h𝒯 hτ k) := by
  have hs := continuous_sel 𝒯 τ h𝒯 hτ k
  unfold lawη
  rw [integrable_map_measure (by fun_prop) hs.measurable.aemeasurable]
  have hc : Continuous fun y => ‖sel 𝒯 τ h𝒯 hτ k y‖ ^ 2 := hs.norm.pow 2
  refine (((D.withη (ηk 𝒯 k)).integrable_sq_dmft (k + 1)).const_mul (m:ℝ)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact norm_sel_sq 𝒯 τ h𝒯 hτ k y

variable (D) in
/-- The empirical law of gradient descent at the grid times. -/
noncomputable def empη {n p : ℕ} (k : ℕ) (ω : Ωg (Fin n) (Fin p)) : Measure (EuclideanSpace ℝ (Fin m)) :=
  empM fun j : Fin p => WithLp.toLp 2 fun i => (D.withη (ηk 𝒯 k)).wt ω (ix 𝒯 τ k i) j

/-- The empirical law of a path at the times `τ`. -/
noncomputable def empγ {p : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin p)) : Measure (EuclideanSpace ℝ (Fin m)) :=
  empM fun j : Fin p => WithLp.toLp 2 fun i => γ (τ i) j

/-- The diagonal coupling. -/
lemma W2_times_le {n p : ℕ} (hp : 0 < p) (ω : Ωg (Fin n) (Fin p)) (γ : ℝ → EuclideanSpace ℝ (Fin p)) (k : ℕ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖(D.withη (ηk 𝒯 k)).wv ω (ix 𝒯 τ k i) - γ (τ i)‖ ≤ c * √p) :
    W2.W2 (D.empη 𝒯 τ k ω) (empγ τ γ) ≤ ENNReal.ofReal (√m * c) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  set u : Fin m → EuclideanSpace ℝ (Fin p) := fun i => (D.withη (ηk 𝒯 k)).wv ω (ix 𝒯 τ k i)
  have h1 := W2.W2sq_emp_le
    (fun j : Fin p => (WithLp.toLp 2 fun i => u i j : EuclideanSpace ℝ (Fin m)))
    (fun j : Fin p => WithLp.toLp 2 fun i => γ (τ i) j)
  have e : ∀ j : Fin p, ‖(WithLp.toLp 2 fun i => u i j : EuclideanSpace ℝ (Fin m)) -
      WithLp.toLp 2 fun i => γ (τ i) j‖ₑ ^ 2 = ENNReal.ofReal (∑ i, (u i - γ (τ i)) j ^ 2) := fun j => by
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [sq_abs]
  simp only [e] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _, Finset.sum_comm] at h1
  have e2 : ∀ i, ∑ j, (u i - γ (τ i)) j ^ 2 = ‖u i - γ (τ i)‖ ^ 2 := fun i => by
    rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
  have h2 : ∑ i, ∑ j, (u i - γ (τ i)) j ^ 2 ≤ (√m * c) ^ 2 * p := by
    calc ∑ i, ∑ j, (u i - γ (τ i)) j ^ 2 ≤ ∑ _i : Fin m, c ^ 2 * p := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [e2]
          have := pow_le_pow_left₀ (norm_nonneg _) (h i) 2
          rwa [mul_pow, Real.sq_sqrt hp'.le] at this
      _ = (√m * c) ^ 2 * p := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; simp; ring
  have h3 : W2.W2sq (D.empη 𝒯 τ k ω) (empγ τ γ) ≤ ENNReal.ofReal (√m * c) ^ 2 := by
    refine h1.trans ?_
    rw [Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hp',
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_eq_div, div_le_iff₀ hp']
    exact h2
  have h4 := ENNReal.rpow_le_rpow h3 (by norm_num : (0:ℝ) ≤ 1 / 2)
  rwa [W2.sqrt_sq_enn] at h4

variable (D) in
/-- The constant of the Euler error. -/
noncomputable def eulC : ℝ :=
  (D.lipC * 𝒯 * Real.exp (D.lipC * 𝒯) + 1) * Real.exp (D.lipC * 𝒯) * D.g0C * 𝒯

/-- The empirical law at the grid times converges in `W₂` to the DMFT law. -/
theorem times_w2 (Z : D.SizesP q) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun l => D.Pq q l {ω | ENNReal.ofReal ε ≤ W2.W2sq (D.empη 𝒯 τ k ω) (D.lawη 𝒯 τ h𝒯 hτ k)})
      atTop (𝓝 0) := by
  have := Z.neκ
  have := Z.neι
  have : ∀ l, Nonempty (Fin ((D.withη (ηk 𝒯 k)).Nn (q l))) := (Z.withη _).neι
  have hs := continuous_sel 𝒯 τ h𝒯 hτ k
  refine W2.w2_of_convP (fun l ω => empM_prob _) (fun l ω => integrable_empM _ _)
    (integrable_sq_lawη 𝒯 τ h𝒯 hτ k) (fun f hf hb t ht => ?_) ε hε
  have h := (traj_weak (D := D.withη (ηk 𝒯 k)) (M := k + 1) (Z.withη _).grow (Nat.succ_pos k)).2
    (fun y => f (sel 𝒯 τ h𝒯 hτ k y)) (1 + m) (hf.comp hs) (by positivity) (fun y => (hb _).trans (by
      have := norm_sel_sq 𝒯 τ h𝒯 hτ k y
      nlinarith [sq_nonneg ‖y‖, Nat.cast_nonneg (α := ℝ) m])) t ht
  refine h.congr fun l => ?_
  have e : ∫ x, f x ∂(D.lawη 𝒯 τ h𝒯 hτ k) =
      ∫ y, f (sel 𝒯 τ h𝒯 hτ k y) ∂((D.withη (ηk 𝒯 k)).dmft (k + 1)) :=
    integral_map hs.measurable.aemeasurable hf.aestronglyMeasurable
  simp only [empη, integral_empM, e]
  rfl

include h𝒯 in
/-- **The Euler error is `O(η)` uniformly in `n`**, with probability tending to one. -/
theorem euler_unif (Z : D.SizesP q) (hτ : ∀ i, τ i ∈ Set.Icc 0 𝒯)
    (γ : ∀ l, Ωg (Fin (D.Nn (q l))) (Fin (q l)) → ℝ → EuclideanSpace ℝ (Fin (q l)))
    (h0 : ∀ l ω, γ l ω 0 = D.wv ω 0) (hγ : ∀ l ω, IsFlow (fun w => -D.gΦ ω w) (γ l ω)) (k : ℕ) :
    Tendsto (fun l => (D.Pq q l).real {ω | ¬ W2.W2 (D.empη 𝒯 τ k ω) (empγ τ (γ l ω)) ≤
      ENNReal.ofReal (√m * (D.eulC 𝒯 / (k + 1)))}) atTop (𝓝 0) := by
  have hs := (opnorm_event Z).add (grad0_bdd Z)
  rw [add_zero] at hs
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun l => ?_) hs
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_contra hn
  simp only [Set.mem_union, not_or] at hn
  have hX := not_not.1 hn.1
  have hg := not_not.1 hn.2
  have hη : 0 < ηk 𝒯 k := by unfold ηk; positivity
  have hg0 : 0 ≤ D.g0C := Real.sqrt_nonneg _
  have hL := D.lipC_pos
  refine hω (W2_times_le 𝒯 τ (Z.pos l) ω _ k (by unfold eulC; positivity) fun i => ?_)
  have hE := euler_at (v := fun w => -D.gΦ ω w) (γ := γ l ω) (T := 𝒯) hL
    (fun x y => by
      rw [neg_sub_neg, norm_sub_rev]
      exact D.gΦ_lip (Z.pos l) ω hX x y) (hγ l ω) hη
    (u := fun t => (D.withη (ηk 𝒯 k)).wv ω t) (h0 l ω).symm
    (fun t => by
      have h := (D.withη (ηk 𝒯 k)).wv_succ ω t
      show (D.withη (ηk 𝒯 k)).wv ω (t + 1) = _
      rw [h, smul_neg, ← sub_eq_add_neg]
      rfl) (hτ i)
  refine hE.trans ?_
  rw [norm_neg, h0 l ω]
  calc (D.lipC * 𝒯 * Real.exp (D.lipC * 𝒯) + 1) * Real.exp (D.lipC * 𝒯) * ‖D.gΦ ω (D.wv ω 0)‖ * ηk 𝒯 k
      ≤ (D.lipC * 𝒯 * Real.exp (D.lipC * 𝒯) + 1) * Real.exp (D.lipC * 𝒯) * (D.g0C * √(q l)) * ηk 𝒯 k := by
        gcongr
    _ = D.eulC 𝒯 / (k + 1) * √(q l) := by unfold eulC ηk; ring

/-- **Non-convex gradient flow (`rem:gd-ct`).** Let `γ` be the gradient flow from `w₀` (it exists: `flow_exists`). There
is a law `L_∞` on `ℝ^m` with
* `W₂(L_k, L_∞) ≤ √m C/(k+1)`, where `L_k` is the DMFT law of gradient descent with `k + 1` steps;
* for continuous `ζ` of quadratic growth, `p⁻¹Σ_j ζ(γ_j(τ_1), …, γ_j(τ_m)) → ∫ζ dL_∞` in probability as `n → ∞`, and
  `∫ζ dL_k → ∫ζ dL_∞` as `k → ∞`. -/
theorem gradflow_limit (Z : D.SizesP q)
    (γ : ∀ l, Ωg (Fin (D.Nn (q l))) (Fin (q l)) → ℝ → EuclideanSpace ℝ (Fin (q l)))
    (h0 : ∀ l ω, γ l ω 0 = D.wv ω 0) (hγ : ∀ l ω, IsFlow (fun w => -D.gΦ ω w) (γ l ω)) :
    ∃ Linf : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)),
      (∀ k, W2.W2 (D.lawη 𝒯 τ h𝒯 hτ k) Linf ≤ ENNReal.ofReal (√m * (D.eulC 𝒯 / (k + 1)))) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun l => (D.Pq q l).real {ω | ε < W2.W2 (empγ τ (γ l ω)) Linf})
        atTop (𝓝 0)) ∧
      ∀ (ζ : EuclideanSpace ℝ (Fin m) → ℝ), Continuous ζ → ∀ C : ℝ, 0 ≤ C → (∀ x, |ζ x| ≤ C * (1 + ‖x‖ ^ 2)) →
        W2.ConvP (D.Pq q) (fun l ω => empγ τ (γ l ω)) (Linf : Measure _) ζ ∧
        Tendsto (fun k => ∫ x, ζ x ∂(D.lawη 𝒯 τ h𝒯 hτ k)) atTop (𝓝 (∫ x, ζ x ∂(Linf : Measure _))) := by
  have := Z.neκ
  have := Z.neι
  have hL := D.lipC_pos
  have hg0 : 0 ≤ D.g0C := Real.sqrt_nonneg _
  have hC : 0 ≤ D.eulC 𝒯 := by unfold eulC; positivity
  set c : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (√m * (D.eulC 𝒯 / (k + 1))) with hcd
  have hcA : Antitone c := fun k k' hk => ENNReal.ofReal_le_ofReal (by
    have : (k:ℝ) ≤ k' := by exact_mod_cast hk
    gcongr)
  have hc : Tendsto c atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (((tendsto_const_div_atTop_nhds_zero_nat (D.eulC 𝒯)).comp
      (tendsto_add_atTop_nat 1)).const_mul √m)
    rw [mul_zero, ENNReal.ofReal_zero] at h
    refine h.congr fun k => ?_
    simp [hcd]
  have hPr : ∀ k l (ω : Ωg (Fin (D.Nn (q l))) (Fin (q l))), IsProbabilityMeasure (D.empη 𝒯 τ k ω) :=
    fun k l ω => empM_prob _
  have hPi : ∀ l (ω : Ωg (Fin (D.Nn (q l))) (Fin (q l))), IsProbabilityMeasure (empγ τ (γ l ω)) :=
    fun l ω => empM_prob _
  have h1 := euler_unif 𝒯 τ h𝒯 Z hτ γ h0 hγ
  have h2 : ∀ k, ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun l => (D.Pq q l).real
      {ω | ε < W2.W2 (D.empη 𝒯 τ k ω) (D.lawη 𝒯 τ h𝒯 hτ k)}) atTop (𝓝 0) := fun k =>
    W2_of_W2sq (times_w2 𝒯 τ h𝒯 hτ Z k)
  obtain ⟨Linf, hb, hζ⟩ := W2.longtime_zeta (D.Pq q) (fun k l ω => D.empη 𝒯 τ k ω) (fun l ω => empγ τ (γ l ω))
    hPr hPi (fun k l ω => lint_of_int (integrable_empM _ _)) (fun l ω => lint_of_int (integrable_empM _ _))
    (fun k => D.lawη 𝒯 τ h𝒯 hτ k) c hcA ENNReal.ofReal_ne_top hc
    (lint_of_int (integrable_sq_lawη 𝒯 τ h𝒯 hτ 0)) h1 h2
  obtain ⟨-, hB⟩ := W2.longtime_W2 (D.Pq q) (fun k l ω => D.empη 𝒯 τ k ω) (fun l ω => empγ τ (γ l ω))
    hPr hPi (fun k => D.lawη 𝒯 τ h𝒯 hτ k) c h1 h2
  refine ⟨Linf, hb, (hB Linf ?_ hc).2, fun ζ hζc C hC' hb' => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) hb
  · obtain ⟨a, -, b⟩ := hζ ζ hζc C hC' hb'
    exact ⟨a, b⟩

/-- **The correlation functions of non-convex gradient flow converge**: `p⁻¹γ(τ_a)·γ(τ_b)` converges in probability to
the `k → ∞` limit of the DMFT correlations. -/
theorem gradflow_corr (Z : D.SizesP q)
    (γ : ∀ l, Ωg (Fin (D.Nn (q l))) (Fin (q l)) → ℝ → EuclideanSpace ℝ (Fin (q l)))
    (h0 : ∀ l ω, γ l ω 0 = D.wv ω 0) (hγ : ∀ l ω, IsFlow (fun w => -D.gΦ ω w) (γ l ω)) (a b : Fin m) :
    ∃ c : ℝ, Tendsto (fun k => ∫ x, x a * x b ∂(D.lawη 𝒯 τ h𝒯 hτ k)) atTop (𝓝 c) ∧
      ∀ t : ℝ, 0 < t → Tendsto (fun l => D.Pq q l {ω | t ≤ |(q l : ℝ)⁻¹ * ⟪γ l ω (τ a), γ l ω (τ b)⟫ - c|})
        atTop (𝓝 0) := by
  obtain ⟨Linf, -, -, h⟩ := gradflow_limit 𝒯 τ h𝒯 hτ Z γ h0 hγ
  obtain ⟨h1, h2⟩ := h (fun x => x a * x b) (by fun_prop) 1 zero_le_one fun x => by
    have ha : |x a| ≤ ‖x‖ := PiLp.norm_apply_le x a
    have hb : |x b| ≤ ‖x‖ := PiLp.norm_apply_le x b
    rw [abs_mul]
    nlinarith [mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)]
  refine ⟨_, h2, fun t ht => (h1 t ht).congr fun l => ?_⟩
  have e : ∀ ω, ∫ x, x a * x b ∂(empγ τ (γ l ω)) = (q l : ℝ)⁻¹ * ⟪γ l ω (τ a), γ l ω (τ b)⟫ := fun ω => by
    rw [empγ, integral_empM, Fintype.card_fin, PiLp.inner_apply]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  simp only [e]

end Times

end GDPop

end FrozenCGMT.MSR
