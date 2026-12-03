/-
**`prop:gordon`, Steps 3–4, abstract parts.**

* `BddP`: boundedness in probability (`O_p(1)`), with `BddP.mul`, `BddP.add`, `BddP.of_le`, `BddP.of_integral`
  (Markov), `BddP.const`.
* `crit_taylor` (deterministic, Step 4's Taylor step): if `∇Φ(x°) = 0` and `|⟨∇²Φ(y)u, u⟩| ≤ K‖u‖²` on the segment
  `[x°, x₀]`, then `|Φ(x₀) − Φ(x°)| ≤ (K/2)‖x₀ − x°‖²`.
* `step3_rate` (Steps 3 and 4's rate bookkeeping): if `|D_n| ≤ |θ_n − θ*|² S_n`, `√n|θ_n − θ*| = O_p(1)` (the rate in
  `gordon_fixed`) and `S_n/n = O_p(1)` (e.g. `S_n = Σ_r Lip_r²` or `Σ_r Lip_r² B_r` with i.i.d. summands of finite
  mean, by `BddP.of_integral`), then `D_n = O_p(1)`. This gives `‖x° − x₀‖² = O_p(1)` (Step 3) and the row-wise Hessian
  term `= O_p(1)` (Step 4).

Not formalised: `lem:reduction` (stationarity of `x(θ_n)`), the row problems and the Lipschitz constants `Lip_r`,
`lem:psiold` and the low-rank part of `∇²Ψ_old`, and the expansion of `Ω_aux(x₀) − V(0)`.
-/
import FrozenCGMT.Gaussian.GordonForm
import FrozenCGMT.LongTime.GD

open MeasureTheory ProbabilityTheory Real Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

section Op

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
  [∀ n, IsProbabilityMeasure (P n)]

/-- **Bounded in probability** (`O_p(1)`). -/
def BddP (Z : ∀ n, Ω n → ℝ) : Prop :=
  ∀ ε > 0, ∃ C, ∀ᶠ n in atTop, (P n).real {ω | C < |Z n ω|} ≤ ε

variable {P}

lemma BddP.of_le {Z W : ∀ n, Ω n → ℝ} (hW : BddP P W) (h : ∀ᶠ n in atTop, ∀ ω, |Z n ω| ≤ |W n ω|) :
    BddP P Z := by
  intro ε hε
  obtain ⟨C, hC⟩ := hW ε hε
  refine ⟨C, (hC.and h).mono fun n ⟨hn, hn'⟩ => le_trans (measureReal_mono fun ω (hω : C < |Z n ω|) => ?_) hn⟩
  exact lt_of_lt_of_le hω (hn' ω)

lemma BddP.const (c : ℝ) : BddP P (fun _ _ => c) := fun ε hε =>
  ⟨|c|, Filter.Eventually.of_forall fun n => by simpa using hε.le⟩

lemma BddP.mul {Z W : ∀ n, Ω n → ℝ} (hZ : BddP P Z) (hW : BddP P W) :
    BddP P (fun n ω => Z n ω * W n ω) := by
  intro ε hε
  obtain ⟨C1, h1⟩ := hZ (ε / 2) (half_pos hε)
  obtain ⟨C2, h2⟩ := hW (ε / 2) (half_pos hε)
  refine ⟨max C1 0 * max C2 0, (h1.and h2).mono fun n ⟨hn1, hn2⟩ => ?_⟩
  have hsub : {ω | max C1 0 * max C2 0 < |Z n ω * W n ω|} ⊆
      {ω | C1 < |Z n ω|} ∪ {ω | C2 < |W n ω|} := fun ω hω => by
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc hω
    rw [abs_mul] at hω
    have := mul_le_mul (hc.1.trans (le_max_left C1 0)) (hc.2.trans (le_max_left C2 0)) (abs_nonneg _)
      (le_max_right _ _)
    linarith
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hn1 hn2
    _ = ε := by ring

lemma BddP.add {Z W : ∀ n, Ω n → ℝ} (hZ : BddP P Z) (hW : BddP P W) :
    BddP P (fun n ω => Z n ω + W n ω) := by
  intro ε hε
  obtain ⟨C1, h1⟩ := hZ (ε / 2) (half_pos hε)
  obtain ⟨C2, h2⟩ := hW (ε / 2) (half_pos hε)
  refine ⟨C1 + C2, (h1.and h2).mono fun n ⟨hn1, hn2⟩ => ?_⟩
  have hsub : {ω | C1 + C2 < |Z n ω + W n ω|} ⊆ {ω | C1 < |Z n ω|} ∪ {ω | C2 < |W n ω|} := fun ω hω => by
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc hω
    linarith [abs_add_le (Z n ω) (W n ω)]
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hn1 hn2
    _ = ε := by ring

/-- **Markov**: uniformly bounded first absolute moments give `O_p(1)`. -/
lemma BddP.of_integral {Z : ∀ n, Ω n → ℝ} {M : ℝ} (hint : ∀ n, Integrable (Z n) (P n))
    (hM : ∀ n, ∫ ω, |Z n ω| ∂(P n) ≤ M) : BddP P Z := by
  intro ε hε
  have hM0 : 0 ≤ M := (integral_nonneg fun ω => abs_nonneg _).trans (hM 0)
  refine ⟨(M + 1) / ε, Filter.Eventually.of_forall fun n => ?_⟩
  have hC : 0 < (M + 1) / ε := by positivity
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := P n) (Filter.Eventually.of_forall fun ω => abs_nonneg (Z n ω))
    (hint n).abs ((M + 1) / ε)
  have h1 : (P n).real {ω | (M + 1) / ε < |Z n ω|} ≤ (P n).real {ω | (M + 1) / ε ≤ |Z n ω|} :=
    measureReal_mono fun ω (hω : (M + 1) / ε < |Z n ω|) => hω.le
  have h2 : (M + 1) / ε * (P n).real {ω | (M + 1) / ε ≤ |Z n ω|} ≤ M := hm.trans (hM n)
  have h3 : (P n).real {ω | (M + 1) / ε ≤ |Z n ω|} ≤ M / ((M + 1) / ε) := by
    rw [le_div_iff₀ hC]; linarith
  refine h1.trans (h3.trans ?_)
  rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- **Steps 3–4, rate bookkeeping.** -/
theorem step3_rate {D Δ S : ∀ n, Ω n → ℝ} (hD : ∀ n ω, |D n ω| ≤ Δ n ω ^ 2 * S n ω)
    (hΔ : BddP P (fun n ω => √n * Δ n ω)) (hS : BddP P (fun n ω => S n ω / n)) : BddP P D := by
  have h := (hΔ.mul hΔ).mul hS
  refine h.of_le ((Filter.eventually_ge_atTop 1).mono fun n hn ω => (hD n ω).trans ?_)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : √n * Δ n ω * (√n * Δ n ω) * (S n ω / n) = Δ n ω ^ 2 * S n ω := by
    have : √(n:ℝ) * √n = n := Real.mul_self_sqrt hn'.le
    rw [show √n * Δ n ω * (√n * Δ n ω) * (S n ω / n) = (√(n:ℝ) * √n) * (Δ n ω ^ 2 * S n ω) / n by ring,
      this, mul_div_cancel_left₀ _ hn'.ne']
  rw [e]; exact le_abs_self _

/-- **Step 2 → Step 3**: a selection `θ_n` of the fixed point (on an event of probability → 1) inherits the
`gordon_fixed` rate: `√n‖θ_n − θ*‖ = O_p(1)`. -/
lemma bddP_of_fixed_rate {E : Type*} [NormedAddCommGroup E] {Θn : ∀ n, Ω n → E → E} {θs : E} {r : ℝ}
    (θn : ∀ n, Ω n → E)
    (hsel : Tendsto (fun n => (P n).real {ω | ¬ (θn n ω ∈ closedBall θs r ∧ Θn n ω (θn n ω) = θn n ω)})
      atTop (𝓝 0))
    (hrate : ∀ ε > 0, ∃ C, ∀ᶠ n in atTop,
      (P n).real {ω | ∃ θ ∈ closedBall θs r, Θn n ω θ = θ ∧ C < √n * ‖θ - θs‖} ≤ ε) :
    BddP P (fun n ω => √n * ‖θn n ω - θs‖) := by
  intro ε hε
  obtain ⟨C, hC⟩ := hrate (ε / 2) (half_pos hε)
  have hs := hsel.eventually (ge_mem_nhds (half_pos hε))
  refine ⟨C, (hC.and hs).mono fun n ⟨h1, h2⟩ => ?_⟩
  have hsub : {ω | C < |√n * ‖θn n ω - θs‖|} ⊆
      {ω | ¬ (θn n ω ∈ closedBall θs r ∧ Θn n ω (θn n ω) = θn n ω)} ∪
        {ω | ∃ θ ∈ closedBall θs r, Θn n ω θ = θ ∧ C < √n * ‖θ - θs‖} := fun ω hω => by
    by_cases hg : θn n ω ∈ closedBall θs r ∧ Θn n ω (θn n ω) = θn n ω
    · right
      refine ⟨θn n ω, hg.1, hg.2, ?_⟩
      have : |√n * ‖θn n ω - θs‖| = √n * ‖θn n ω - θs‖ := abs_of_nonneg (by positivity)
      have hω' : C < |√n * ‖θn n ω - θs‖| := hω
      rwa [this] at hω'
    · left; exact hg
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h2 h1
    _ = ε := by ring

end Op

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Φ : E → ℝ} {F : E → E} {DF : E → E →L[ℝ] E}

/-- **Taylor at a critical point** (Step 4): `|Φ(x₀) − Φ(x°)| ≤ (K/2)‖x₀ − x°‖²`. -/
theorem crit_taylor (hΦ : ∀ w, HasFDerivAt Φ (innerSL ℝ (F w)) w)
    (hF : ∀ w, HasFDerivAt F (DF w) w) (hDc : Continuous DF)
    (hsym : ∀ w u v, ⟪DF w u, v⟫ = ⟪u, DF w v⟫) {xc x0 : E} {K : ℝ} (hF0 : F xc = 0)
    (hK : ∀ s ∈ Icc (0:ℝ) 1, ∀ u, |⟪DF (xc + s • (x0 - xc)) u, u⟫| ≤ K * ‖u‖ ^ 2) :
    |Φ x0 - Φ xc| ≤ K / 2 * ‖x0 - xc‖ ^ 2 := by
  set d := x0 - xc
  set γ : ℝ → E := fun s => xc + s • d
  set Sg : Set E := γ '' Icc 0 1
  have hlow : ∀ w ∈ Sg, ∀ v, -K * ‖v‖ ^ 2 ≤ ⟪DF w v, v⟫ := by
    rintro _ ⟨s, hs, rfl⟩ v; have := abs_le.1 (hK s hs v); linarith
  have hup : ∀ w ∈ Sg, ∀ v, ⟪DF w v, v⟫ ≤ K * ‖v‖ ^ 2 := by
    rintro _ ⟨s, hs, rfl⟩ v; exact (abs_le.1 (hK s hs v)).2
  -- `g'(s) = ⟪F(γ s), d⟫` and `|g'(s)| ≤ K s ‖d‖²`
  have hγd : ∀ s, HasDerivAt γ d s := fun s => by
    show HasDerivAt (fun s : ℝ => xc + s • d) d s
    simpa using ((hasDerivAt_id s).smul_const d).const_add xc
  have hg : ∀ s, HasDerivAt (fun s => Φ (γ s)) ⟪F (γ s), d⟫ s := fun s => by
    have := (hΦ (γ s)).comp_hasDerivAt s (hγd s)
    simp only [innerSL_apply_apply] at this
    exact this
  have hbd : ∀ s ∈ Icc (0:ℝ) 1, |⟪F (γ s), d⟫| ≤ K * s * ‖d‖ ^ 2 := by
    intro s hs
    have hseg : ∀ t ∈ Icc (0:ℝ) 1, xc + t • (γ s - xc) ∈ Sg := fun t ht => by
      refine ⟨t * s, ⟨mul_nonneg ht.1 hs.1, by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩, ?_⟩
      simp [γ, mul_smul]
    obtain ⟨H, hH, -, hHl, hHu⟩ := FrozenCGMT.LongTime.avgH hF hDc hsym hlow hup hseg
    rw [hF0, sub_zero, show γ s - xc = s • d by simp [γ]] at hH
    rw [hH, map_smul, real_inner_smul_left, abs_mul, abs_of_nonneg hs.1]
    have : |⟪H d, d⟫| ≤ K * ‖d‖ ^ 2 := abs_le.2 ⟨by linarith [hHl d], hHu d⟩
    calc s * |⟪H d, d⟫| ≤ s * (K * ‖d‖ ^ 2) := mul_le_mul_of_nonneg_left this hs.1
      _ = K * s * ‖d‖ ^ 2 := by ring
  have hc : ∀ (σ : ℝ), σ = 1 ∨ σ = -1 → σ * (Φ x0 - Φ xc) ≤ K / 2 * ‖d‖ ^ 2 := by
    intro σ hσ
    have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    set φ : ℝ → ℝ := fun s => σ * Φ (γ s) - K * s ^ 2 * ‖d‖ ^ 2 / 2
    have hφ : ∀ s, HasDerivAt φ (σ * ⟪F (γ s), d⟫ - K * s * ‖d‖ ^ 2) s := fun s => by
      have h2 : HasDerivAt (fun s : ℝ => K * s ^ 2 * ‖d‖ ^ 2 / 2) (K * s * ‖d‖ ^ 2) s := by
        have := (((hasDerivAt_pow 2 s).const_mul K).mul_const (‖d‖ ^ 2)).div_const 2
        convert this using 1; push_cast; ring
      exact ((hg s).const_mul σ).sub h2
    have hanti : AntitoneOn φ (Icc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
        (fun s _ => (hφ s).continuousAt.continuousWithinAt) (fun s _ => (hφ s).hasDerivWithinAt)
        fun s hs => ?_
      rw [interior_Icc] at hs
      have := hbd s (Ioo_subset_Icc_self hs)
      have h2 : σ * ⟪F (γ s), d⟫ ≤ |⟪F (γ s), d⟫| := by
        calc σ * ⟪F (γ s), d⟫ ≤ |σ * ⟪F (γ s), d⟫| := le_abs_self _
          _ = |⟪F (γ s), d⟫| := by rw [abs_mul, hσa, one_mul]
      linarith
    have := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
    simp only [φ, γ, zero_smul, add_zero, one_smul, d, add_sub_cancel] at this
    linarith
  rw [abs_le]
  constructor
  · have := hc (-1) (Or.inr rfl); linarith
  · have := hc 1 (Or.inl rfl); linarith

end Taylor

end FrozenCGMT.Gauss
