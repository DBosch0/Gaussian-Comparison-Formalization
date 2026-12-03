/-
**`thm:longtime`(i) with probability → 1.** Let `F_x = ∇Φ_x` on `ℝ^p` (Euclidean) have derivative `DF_x` whose quadratic
form is `⟨∇²Φ_x(w)v, v⟩ = Q(d(w), r''(w), v)` (`quadH`) for some `d(w) ≥ d₀` (hypothesis `hHess`: for
`Φ(w) = Σℓ((Xw)_i) + Σr(w_j)` this is the Hessian identity with `d = ℓ''(Xw)`, not formalised here). If

* the (S)-event fails with probability → 0 (this is the conclusion of `scrit` / `scrit_AO`),
* `⟨∇²Φ v, v⟩ ≤ L‖v‖²` on the ball with probability → 1 (in the paper: `‖X‖ ≤ √α + 2`),
* `‖∇Φ(w_{T₀})‖ ≤ μϱ√p` with probability → 1 (in the paper: `g_{T₀} → g^DMFT_{T₀} < μϱ`, from `thm:nonconvex`,
  which is not formalised),

then, with probability → 1, gradient descent from `w_{T₀}` with `η ≤ 1/L` satisfies every conclusion of `gd_ball`:
the iterates stay in the ball, `‖∇Φ(w_t)‖ ≤ (1−ημ)^t‖∇Φ(w_{T₀})‖`, `w_t → w_∞` with
`p^{-1/2}‖w_t − w_∞‖ ≤ ϱ(1−ημ)^t`, `w_∞` is the unique critical point in the ball and `∇²Φ(w_∞) ⪰ μ`
(`longtime_i`, `longtime_i_scrit`).
-/
import FrozenCGMT.Gaussian.AOstar
import FrozenCGMT.LongTime.GD

open MeasureTheory ProbabilityTheory Real Finset Filter Topology Metric
open scoped InnerProductSpace RealInnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.LongTime

open FrozenCGMT.Gauss

/-- `Q` is homogeneous of degree two in `v`. -/
lemma quadH_smul {n p : ℕ} (s : ℝ) (d : Fin n → ℝ) (lam : Fin p → ℝ) (x : Fin (n * p + p + n + 1) → ℝ)
    (c : ℝ) (v : Fin p → ℝ) : quadH s d lam x (c • v) = c ^ 2 * quadH s d lam x v := by
  unfold quadH
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j, s * x (iG i j) * (c * v j) = c * ∑ j, s * x (iG i j) * v j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  · exact Finset.sum_congr rfl fun j _ => by ring

lemma enrm_eq_norm {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : enrm (fun j => v j) = ‖v‖ := by
  rw [EuclideanSpace.norm_eq]; unfold enrm; simp [sq_abs]

/-- The conclusion of `gd_ball` as a predicate. -/
def GDConcl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : E → E) (DF : E → E →L[ℝ] E)
    (w0 : E) (R μ η : ℝ) (w : ℕ → E) : Prop :=
  (∀ t, w t ∈ closedBall w0 R ∧ ‖F (w t)‖ ≤ (1 - η * μ) ^ t * ‖F w0‖) ∧
    ∃ winf ∈ closedBall w0 R, Tendsto w atTop (𝓝 winf) ∧
      (∀ t, ‖w t - winf‖ ≤ (1 - η * μ) ^ t * R) ∧ F winf = 0 ∧
      (∀ z ∈ closedBall w0 R, F z = 0 → z = winf) ∧ (∀ v, μ * ‖v‖ ^ 2 ≤ ⟪DF winf v, v⟫)

/-- The bound of `prop:Scrit` on unit vectors gives (S): `∇²Φ ≥ μ` on the ball. -/
theorem hess_lower {n p : ℕ} {d0 μ ϱ : ℝ} (r2 : ℝ → ℝ) {x : Fin (n * p + p + n + 1) → ℝ}
    {DF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hHess : ∀ w v, ∃ d : Fin n → ℝ, (∀ i, d0 ≤ d i) ∧
      ⟪DF w v, v⟫ = quadH (1 / √p) d (fun j => r2 (w j)) x (fun j => v j))
    {w0 : EuclideanSpace ℝ (Fin p)}
    (hs : ¬ ∃ w : Fin p → ℝ, enrm (w - fun j => w0 j) ≤ ϱ * √p ∧ ∃ v : Fin p → ℝ, enrm v = 1 ∧
        ∃ d : Fin n → ℝ, (∀ i, d0 ≤ d i) ∧ quadH (1 / √p) d (fun j => r2 (w j)) x v < μ) :
    ∀ w ∈ closedBall w0 (ϱ * √p), ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪DF w v, v⟫ := by
  intro wv hwv v
  obtain ⟨d, hd, hq⟩ := hHess wv v
  rw [hq]
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · have : v = 0 := norm_eq_zero.1 h0.symm
    subst this
    simp [quadH]
  · set u : Fin p → ℝ := (‖v‖)⁻¹ • fun j => v j
    have hu1 : enrm u = 1 := by
      have : u = fun j => (((‖v‖)⁻¹ • v : EuclideanSpace ℝ (Fin p)) j) := by
        ext j; simp [u]
      rw [this, enrm_eq_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    have hwv' : enrm ((fun j => wv j) - fun j => w0 j) ≤ ϱ * √p := by
      have : ((fun j => wv j) - fun j => w0 j) = fun j => (wv - w0) j := by ext j; simp
      rw [this, enrm_eq_norm, ← dist_eq_norm]; exact hwv
    have hge : μ ≤ quadH (1 / √p) d (fun j => r2 (wv j)) x u := by
      by_contra hlt
      exact hs ⟨fun j => wv j, hwv', u, hu1, d, hd, lt_of_not_ge hlt⟩
    have hv : (fun j => v j) = ‖v‖ • u := by
      ext j; simp [u, h0.ne']
    rw [hv, quadH_smul]
    exact mul_le_mul_of_nonneg_left hge (by positivity) |>.trans_eq' (by ring)

/-- **The deterministic step of `thm:longtime`(i).** -/
theorem gdConcl_det {n p : ℕ} {d0 μ L η ϱ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hη : 0 < η)
    (hηL : η * L ≤ 1) (r2 : ℝ → ℝ) {x : Fin (n * p + p + n + 1) → ℝ}
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {DF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hF : ∀ w, HasFDerivAt F (DF w) w) (hDc : Continuous DF) (hsym : ∀ w u v, ⟪DF w u, v⟫ = ⟪u, DF w v⟫)
    (hHess : ∀ w v, ∃ d : Fin n → ℝ, (∀ i, d0 ≤ d i) ∧
      ⟪DF w v, v⟫ = quadH (1 / √p) d (fun j => r2 (w j)) x (fun j => v j))
    {w0 : EuclideanSpace ℝ (Fin p)}
    (hs : ¬ ∃ w : Fin p → ℝ, enrm (w - fun j => w0 j) ≤ ϱ * √p ∧ ∃ v : Fin p → ℝ, enrm v = 1 ∧
        ∃ d : Fin n → ℝ, (∀ i, d0 ≤ d i) ∧ quadH (1 / √p) d (fun j => r2 (w j)) x v < μ)
    (hu' : ∀ w ∈ closedBall w0 (ϱ * √p), ∀ v, ⟪DF w v, v⟫ ≤ L * ‖v‖ ^ 2)
    (hg' : ‖F w0‖ ≤ μ * (ϱ * √p)) {w : ℕ → EuclideanSpace ℝ (Fin p)}
    (hw0 : w 0 = w0) (hstep : ∀ t, w (t + 1) = w t - η • F (w t)) :
    GDConcl F DF w0 (ϱ * √p) μ η w := by
  have hl := hess_lower r2 hHess hs
  obtain ⟨h1, winf, hwm, hlim, hrate, hF0, huniq, hH⟩ :=
    gd_ball hF hDc hsym hμ hμL hl hu' hη hηL hg' w hw0 hstep
  refine ⟨h1, winf, hwm, hlim, fun t => (hrate t).trans ?_, hF0, huniq, hH⟩
  have hq0 : 0 ≤ 1 - η * μ := by nlinarith
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 _)
  rw [div_le_iff₀ hμ]; linarith

/-- **`thm:longtime`(i) with probability → 1.** -/
theorem longtime_i (nseq : ℕ → ℕ) {d0 μ L η ϱ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hη : 0 < η)
    (hηL : η * L ≤ 1) (r2 : ℝ → ℝ)
    (F : ∀ p, (Fin (nseq p * p + p + nseq p + 1) → ℝ) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (DF : ∀ p, (Fin (nseq p * p + p + nseq p + 1) → ℝ) → EuclideanSpace ℝ (Fin p) →
      EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hF : ∀ p x w, HasFDerivAt (F p x) (DF p x w) w) (hDc : ∀ p x, Continuous (DF p x))
    (hsym : ∀ p x w u v, ⟪DF p x w u, v⟫ = ⟪u, DF p x w v⟫)
    (hHess : ∀ p x w v, ∃ d : Fin (nseq p) → ℝ, (∀ i, d0 ≤ d i) ∧
      ⟪DF p x w v, v⟫ = quadH (1 / √p) d (fun j => r2 (w j)) x (fun j => v j))
    (w0 : ∀ p, (Fin (nseq p * p + p + nseq p + 1) → ℝ) → EuclideanSpace ℝ (Fin p))
    (hS : Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ∃ w : Fin p → ℝ, enrm (w - fun j => w0 p x j) ≤ ϱ * √p ∧ ∃ v : Fin p → ℝ, enrm v = 1 ∧
        ∃ d : Fin (nseq p) → ℝ, (∀ i, d0 ≤ d i) ∧ quadH (1 / √p) d (fun j => r2 (w j)) x v < μ}) atTop (𝓝 0))
    (hU : Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ¬ ∀ w ∈ closedBall (w0 p x) (ϱ * √p), ∀ v, ⟪DF p x w v, v⟫ ≤ L * ‖v‖ ^ 2}) atTop (𝓝 0))
    (hG : Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ¬ ‖F p x (w0 p x)‖ ≤ μ * (ϱ * √p)}) atTop (𝓝 0))
    (w : ∀ p, (Fin (nseq p * p + p + nseq p + 1) → ℝ) → ℕ → EuclideanSpace ℝ (Fin p))
    (hw0 : ∀ p x, w p x 0 = w0 p x) (hstep : ∀ p x t, w p x (t + 1) = w p x t - η • F p x (w p x t)) :
    Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ¬ GDConcl (F p x) (DF p x) (w0 p x) (ϱ * √p) μ η (w p x)}) atTop (𝓝 0) := by
  have hsum := (hS.add hU).add hG
  simp only [add_zero] at hsum
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun p => ?_) hsum
  set μp := gaussPi (nseq p * p + p + nseq p + 1)
  set SS := {x | ∃ w : Fin p → ℝ, enrm (w - fun j => w0 p x j) ≤ ϱ * √p ∧ ∃ v : Fin p → ℝ, enrm v = 1 ∧
        ∃ d : Fin (nseq p) → ℝ, (∀ i, d0 ≤ d i) ∧ quadH (1 / √p) d (fun j => r2 (w j)) x v < μ}
  set UU := {x | ¬ ∀ w ∈ closedBall (w0 p x) (ϱ * √p), ∀ v, ⟪DF p x w v, v⟫ ≤ L * ‖v‖ ^ 2}
  set GG := {x | ¬ ‖F p x (w0 p x)‖ ≤ μ * (ϱ * √p)}
  have hsub : {x | ¬ GDConcl (F p x) (DF p x) (w0 p x) (ϱ * √p) μ η (w p x)} ⊆ SS ∪ UU ∪ GG := by
    intro x hx
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    obtain ⟨⟨hs, hu⟩, hg⟩ := hc
    exact hx (gdConcl_det hμ hμL hη hηL r2 (hF p x) (hDc p x) (hsym p x) (hHess p x) hs (not_not.1 hu)
      (not_not.1 hg) (hw0 p x) (hstep p x))
  calc μp.real {x | ¬ GDConcl (F p x) (DF p x) (w0 p x) (ϱ * √p) μ η (w p x)}
      ≤ μp.real (SS ∪ UU ∪ GG) := measureReal_mono hsub
    _ ≤ μp.real (SS ∪ UU) + μp.real GG := measureReal_union_le _ _
    _ ≤ μp.real SS + μp.real UU + μp.real GG := by gcongr; exact measureReal_union_le _ _

/-- **`thm:longtime`(i) from `prop:Scrit`**: the (S)-hypothesis of `longtime_i` is discharged by `scrit_AO`, given
weak convergence of the empirical law of `w_{T₀}` to `ρ` and `AO*(ν^♭) > μ`. -/
theorem longtime_i_scrit (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (nseq : ℕ → ℕ)
    {α d0 μ a Λ L3 δ δ' ε' ϱ L η : ℝ} (hα : 1 ≤ α) (hd0 : 0 < d0)
    (hr : Tendsto (fun p : ℕ => (nseq p : ℝ) / p) atTop (𝓝 α))
    {r2 : ℝ → ℝ} (hrc : Continuous r2) (hL3 : 0 ≤ L3) (hL : ∀ s t, |r2 s - r2 t| ≤ L3 * |s - t|)
    (ha : ∀ t, -a ≤ r2 t) (hΛ : ∀ t, r2 t ≤ Λ) (hδ : 0 < δ) (hδ' : 0 < δ') (hε' : 0 < ε')
    (hc : (μ : EReal) < AOstar d0 α (-a)
      (Mcoup (flatMeasure (ρ.map r2) a (L3 * δ + δ') (by positivity : 0 ≤ (ϱ / δ) ^ 2 + ε'))))
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη : 0 < η) (hηL : η * L ≤ 1)
    (F : ∀ p, (Fin (nseq p * p + p + nseq p + 1) → ℝ) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (DF : ∀ p, (Fin (nseq p * p + p + nseq p + 1) → ℝ) → EuclideanSpace ℝ (Fin p) →
      EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hF : ∀ p x w, HasFDerivAt (F p x) (DF p x w) w) (hDc : ∀ p x, Continuous (DF p x))
    (hsym : ∀ p x w u v, ⟪DF p x w u, v⟫ = ⟪u, DF p x w v⟫)
    (hHess : ∀ p x w v, ∃ d : Fin (nseq p) → ℝ, (∀ i, d0 ≤ d i) ∧
      ⟪DF p x w v, v⟫ = quadH (1 / √p) d (fun j => r2 (w j)) x (fun j => v j))
    (w0 : ∀ p, (Fin (nseq p * p + p + nseq p + 1) → ℝ) → EuclideanSpace ℝ (Fin p))
    (hW : ∀ φ : ℝ → ℝ, Continuous φ → (∀ t, 0 ≤ φ t ∧ φ t ≤ 1) → ∀ ε > 0,
      Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
        {x | ε < |(p : ℝ)⁻¹ * ∑ j, φ (w0 p x j) - ∫ t, φ t ∂ρ|}) atTop (𝓝 0))
    (hU : Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ¬ ∀ w ∈ closedBall (w0 p x) (ϱ * √p), ∀ v, ⟪DF p x w v, v⟫ ≤ L * ‖v‖ ^ 2}) atTop (𝓝 0))
    (hG : Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ¬ ‖F p x (w0 p x)‖ ≤ μ * (ϱ * √p)}) atTop (𝓝 0))
    (w : ∀ p, (Fin (nseq p * p + p + nseq p + 1) → ℝ) → ℕ → EuclideanSpace ℝ (Fin p))
    (hw0 : ∀ p x, w p x 0 = w0 p x) (hstep : ∀ p x t, w p x (t + 1) = w p x t - η • F p x (w p x t)) :
    Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ¬ GDConcl (F p x) (DF p x) (w0 p x) (ϱ * √p) μ η (w p x)}) atTop (𝓝 0) :=
  longtime_i nseq hμ hμL hη hηL r2 F DF hF hDc hsym hHess w0
    (scrit_AO ρ nseq hα hd0 hr hrc hL3 hL ha hΛ (fun p x j => w0 p x j) hW hδ hδ' hε' hc) hU hG w hw0 hstep

end FrozenCGMT.LongTime
