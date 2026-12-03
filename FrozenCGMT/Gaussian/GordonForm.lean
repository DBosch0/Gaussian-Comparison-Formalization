/-
**`prop:gordon`, Steps 1–2 of the proof** (the collective fixed point).

* `zero_near` (deterministic, any real Banach space `E`): if `‖DG(θ) − B‖ ≤ 1/(2β)` on `B̄(θ*, r)` with `‖B⁻¹‖ ≤ β`
  and `‖G(θ*)‖ ≤ r/(2β)`, then `G` has exactly one zero in `B̄(θ*, r)`, and it satisfies
  `‖θ − θ*‖ ≤ 2β ‖G(θ*)‖`. The proof makes `θ ↦ θ − B⁻¹G(θ)` a `½`-contraction of the ball.
* `gordon_fixed` (Step 2): random maps `Θ_n`, with `(C∞)`: `I − DΘ_∞(θ*)` invertible, `DΘ_n → DΘ_∞` uniformly on a ball in
  probability, and `Θ_n(θ*) − θ* = O_p(n^{-1/2})`. Then there is `U' = B̄(θ*, r)` on which, with probability `→ 1`,
  `Θ_n` has a unique fixed point `θ_n`, and `|θ_n − θ*| = O_p(n^{-1/2})`.
* `ulln` (Step 1): the uniform LLN on a compact parameter set for i.i.d. averages of a family that is Lipschitz in `θ`
  with an `L²` Lipschitz constant (finite net + Chebyshev).

Not formalised: the row problems `ω_θ` and the `C³` dependence of their saddles on `θ`, `lem:psiold`, `lem:reduction`,
and Steps 3–4 (`‖x° − x₀‖ = O_p(1)` and the value expansion, which use `thm:main` and `lem:var`).
-/
import FrozenCGMT.Gaussian.GedgeH3
import FrozenCGMT.Frozen.RowLLN

open MeasureTheory ProbabilityTheory Real Finset Filter Topology Metric

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

section Det

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Quantitative inverse function step.** -/
theorem zero_near {G : E → E} {DG : E → E →L[ℝ] E} {θs : E} (B : E ≃L[ℝ] E) {β r : ℝ}
    (hβ : ‖(B.symm : E →L[ℝ] E)‖ ≤ β) (hβ0 : 0 < β) (hr : 0 < r)
    (hG : ∀ θ ∈ closedBall θs r, HasFDerivAt G (DG θ) θ)
    (hD : ∀ θ ∈ closedBall θs r, ‖DG θ - (B : E →L[ℝ] E)‖ ≤ 1 / (2 * β))
    (h0 : ‖G θs‖ ≤ r / (2 * β)) :
    (∃ θ ∈ closedBall θs r, G θ = 0) ∧
      (∀ θ ∈ closedBall θs r, ∀ θ' ∈ closedBall θs r, G θ = 0 → G θ' = 0 → θ = θ') ∧
      ∀ θ ∈ closedBall θs r, G θ = 0 → ‖θ - θs‖ ≤ 2 * β * ‖G θs‖ := by
  set Ai : E →L[ℝ] E := (B.symm : E →L[ℝ] E)
  set T : E → E := fun θ => θ - Ai (G θ)
  set DT : E → E →L[ℝ] E := fun θ => ContinuousLinearMap.id ℝ E - Ai.comp (DG θ)
  have hT : ∀ θ ∈ closedBall θs r, HasFDerivAt T (DT θ) θ := fun θ hθ =>
    (hasFDerivAt_id θ).sub (Ai.hasFDerivAt.comp θ (hG θ hθ))
  have hDT : ∀ θ ∈ closedBall θs r, ‖DT θ‖ ≤ 1 / 2 := fun θ hθ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have e : DT θ v = Ai ((B : E →L[ℝ] E) v - DG θ v) := by
      simp only [DT, Ai, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, map_sub, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    rw [e]
    have h1 : ‖(B : E →L[ℝ] E) v - DG θ v‖ ≤ 1 / (2 * β) * ‖v‖ := by
      have := (DG θ - (B : E →L[ℝ] E)).le_opNorm v
      rw [ContinuousLinearMap.sub_apply, norm_sub_rev] at this
      exact this.trans (mul_le_mul_of_nonneg_right (hD θ hθ) (norm_nonneg _))
    calc ‖Ai ((B : E →L[ℝ] E) v - DG θ v)‖ ≤ ‖Ai‖ * ‖(B : E →L[ℝ] E) v - DG θ v‖ := Ai.le_opNorm _
      _ ≤ β * (1 / (2 * β) * ‖v‖) := mul_le_mul hβ h1 (norm_nonneg _) hβ0.le
      _ = 1 / 2 * ‖v‖ := by field_simp
  have hlip : ∀ θ ∈ closedBall θs r, ∀ θ' ∈ closedBall θs r, ‖T θ' - T θ‖ ≤ 1 / 2 * ‖θ' - θ‖ :=
    fun θ hθ θ' hθ' => (convex_closedBall θs r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy => (hT y hy).hasFDerivWithinAt) hDT hθ hθ'
  have hAi : ∀ v, ‖Ai v‖ ≤ β * ‖v‖ := fun v => (Ai.le_opNorm v).trans (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))
  have hTs : ‖T θs - θs‖ ≤ β * ‖G θs‖ := by
    have : T θs - θs = -Ai (G θs) := by simp [T]
    rw [this, norm_neg]; exact hAi _
  have hβG : β * ‖G θs‖ ≤ r / 2 := by
    calc β * ‖G θs‖ ≤ β * (r / (2 * β)) := mul_le_mul_of_nonneg_left h0 hβ0.le
      _ = r / 2 := by field_simp
  have hmaps : Set.MapsTo T (closedBall θs r) (closedBall θs r) := fun θ hθ => by
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hlip θs (mem_closedBall_self hr.le) θ hθ
    have h2 : ‖θ - θs‖ ≤ r := by rw [← dist_eq_norm]; exact hθ
    calc ‖T θ - θs‖ = ‖(T θ - T θs) + (T θs - θs)‖ := by abel_nf
      _ ≤ ‖T θ - T θs‖ + ‖T θs - θs‖ := norm_add_le _ _
      _ ≤ 1 / 2 * r + r / 2 := add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))) (hTs.trans hβG)
      _ = r := by ring
  have hzero : ∀ θ, G θ = 0 ↔ T θ = θ := fun θ => by
    constructor
    · intro h; simp [T, h]
    · intro h
      have h1 : Ai (G θ) = 0 := by simpa [T] using h
      have : G θ = B (Ai (G θ)) := by simp [Ai]
      rw [this, h1, map_zero]
  have hcon : ContractingWith (1 / 2 : NNReal) (hmaps.restrict T (closedBall θs r) (closedBall θs r)) := by
    refine ⟨by rw [one_div]; exact NNReal.half_lt_self one_ne_zero |>.trans_eq' (by simp) |>.trans_le le_rfl, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simp only [Set.MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact hlip b b.2 a a.2
  obtain ⟨y, hy, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hcon
    (mem_closedBall_self hr.le) (edist_ne_top _ _)
  refine ⟨⟨y, hy, (hzero y).2 hfix⟩, fun θ hθ θ' hθ' h1 h2 => ?_, fun θ hθ h => ?_⟩
  · have e1 := (hzero θ).1 h1
    have e2 := (hzero θ').1 h2
    have := hlip θ hθ θ' hθ'
    rw [e1, e2] at this
    have h3 : ‖θ' - θ‖ = 0 := by linarith [norm_nonneg (θ' - θ)]
    exact (sub_eq_zero.1 (norm_eq_zero.1 h3)).symm
  · have e1 := (hzero θ).1 h
    have h1 := hlip θs (mem_closedBall_self hr.le) θ hθ
    rw [e1] at h1
    have : ‖θ - θs‖ ≤ ‖θ - T θs‖ + ‖T θs - θs‖ := by
      calc ‖θ - θs‖ = ‖(θ - T θs) + (T θs - θs)‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    linarith

end Det

section Prob

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma tendsto_zero_of_ev_le {a : ℕ → ℝ} (h0 : ∀ n, 0 ≤ a n) (h : ∀ ε > 0, ∀ᶠ n in atTop, a n ≤ ε) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h (ε / 2) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 n)]
  linarith [hN n hn]

/-- From `O_p(n^{-1/2})` to convergence in probability. -/
lemma tendsto_of_Op {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (Z : ∀ n, Ω n → ℝ)
    (hO : ∀ ε > 0, ∃ C, ∀ᶠ n in atTop, (P n).real {ω | C < √n * Z n ω} ≤ ε) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => (P n).real {ω | c < Z n ω}) atTop (𝓝 0) := by
  refine tendsto_zero_of_ev_le (fun n => measureReal_nonneg) fun ε hε => ?_
  obtain ⟨C, hC⟩ := hO ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 0 / c) ^ 2)
  filter_upwards [hC, Filter.eventually_ge_atTop (N + 1)] with n hn hnN
  refine le_trans (measureReal_mono fun ω (hω : c < Z n ω) => ?_) hn
  show C < √n * Z n ω
  have hn1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast hnN
  have hsq : max C 0 / c < √(n : ℝ) :=
    (Real.lt_sqrt (div_nonneg (le_max_right _ _) hc.le)).2 (by linarith)
  have h1 : max C 0 < √(n : ℝ) * c := by rwa [div_lt_iff₀ hc] at hsq
  have h2 : √(n : ℝ) * c < √n * Z n ω :=
    mul_lt_mul_of_pos_left hω (Real.sqrt_pos.2 (by linarith))
  linarith [le_max_left C 0]

/-- **Step 2 of `prop:gordon`.** -/
theorem gordon_fixed {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (Θn : ∀ n, Ω n → E → E) (DΘn : ∀ n, Ω n → E → E →L[ℝ] E)
    (DΘ : E → E →L[ℝ] E) {θs : E} {r0 : ℝ} (hr0 : 0 < r0)
    (hderiv : ∀ n ω, ∀ θ ∈ closedBall θs r0, HasFDerivAt (Θn n ω) (DΘn n ω θ) θ)
    (hcont : ContinuousAt DΘ θs)
    (hC : ∃ B : E ≃L[ℝ] E, (B : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - DΘ θs)
    (hU : ∀ ε > 0, Tendsto (fun n => (P n).real
      {ω | ∃ θ ∈ closedBall θs r0, ε < ‖DΘn n ω θ - DΘ θ‖}) atTop (𝓝 0))
    (hO : ∀ ε > 0, ∃ C, ∀ᶠ n in atTop, (P n).real {ω | C < √n * ‖Θn n ω θs - θs‖} ≤ ε) :
    ∃ r > 0, r ≤ r0 ∧
      Tendsto (fun n => (P n).real {ω | ¬ ∃! θ, θ ∈ closedBall θs r ∧ Θn n ω θ = θ}) atTop (𝓝 0) ∧
      ∀ ε > 0, ∃ C, ∀ᶠ n in atTop,
        (P n).real {ω | ∃ θ ∈ closedBall θs r, Θn n ω θ = θ ∧ C < √n * ‖θ - θs‖} ≤ ε := by
  obtain ⟨B, hB⟩ := hC
  set β := ‖(B.symm : E →L[ℝ] E)‖ + 1
  have hβ0 : 0 < β := by positivity
  have hβ : ‖(B.symm : E →L[ℝ] E)‖ ≤ β := by linarith
  obtain ⟨r1, hr1, hc1⟩ := Metric.continuousAt_iff.1 hcont (1 / (4 * β)) (by positivity)
  set r := min r0 (r1 / 2)
  have hr : 0 < r := lt_min hr0 (by positivity)
  have hrr0 : r ≤ r0 := min_le_left _ _
  have hball : ∀ θ ∈ closedBall θs r, ‖DΘ θ - DΘ θs‖ ≤ 1 / (4 * β) := fun θ hθ => by
    have : dist θ θs < r1 := lt_of_le_of_lt hθ (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    rw [← dist_eq_norm]; exact (hc1 this).le
  -- the bad event
  set Bad : ∀ n, Set (Ω n) := fun n =>
    {ω | ∃ θ ∈ closedBall θs r0, 1 / (4 * β) < ‖DΘn n ω θ - DΘ θ‖} ∪ {ω | r / (2 * β) < ‖Θn n ω θs - θs‖}
  have hbad : Tendsto (fun n => (P n).real (Bad n)) atTop (𝓝 0) := by
    have h := (hU (1 / (4 * β)) (by positivity)).add (tendsto_of_Op P (fun n ω => ‖Θn n ω θs - θs‖) hO
      (by positivity : 0 < r / (2 * β)))
    rw [zero_add] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Filter.Eventually.of_forall fun n => measureReal_nonneg)
      (Filter.Eventually.of_forall fun n => measureReal_union_le _ _)
  -- on the good event
  have hgood : ∀ n ω, ω ∉ Bad n →
      (∃! θ, θ ∈ closedBall θs r ∧ Θn n ω θ = θ) ∧
        ∀ θ ∈ closedBall θs r, Θn n ω θ = θ → ‖θ - θs‖ ≤ 2 * β * ‖Θn n ω θs - θs‖ := fun n ω hω => by
    simp only [Bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hω
    obtain ⟨h1, h2⟩ := hω
    have hz := zero_near (G := fun θ => θ - Θn n ω θ)
      (DG := fun θ => ContinuousLinearMap.id ℝ E - DΘn n ω θ) B hβ hβ0 hr
      (fun θ hθ => (hasFDerivAt_id θ).sub (hderiv n ω θ (closedBall_subset_closedBall hrr0 hθ)))
      (fun θ hθ => by
        rw [hB]
        have e : ContinuousLinearMap.id ℝ E - DΘn n ω θ - (ContinuousLinearMap.id ℝ E - DΘ θs) =
            (DΘ θ - DΘn n ω θ) + (DΘ θs - DΘ θ) := by abel
        rw [e]
        have h3 := h1 θ (closedBall_subset_closedBall hrr0 hθ)
        rw [norm_sub_rev] at h3
        have h4 := hball θ hθ
        rw [norm_sub_rev] at h4
        calc ‖(DΘ θ - DΘn n ω θ) + (DΘ θs - DΘ θ)‖ ≤ ‖DΘ θ - DΘn n ω θ‖ + ‖DΘ θs - DΘ θ‖ := norm_add_le _ _
          _ ≤ 1 / (4 * β) + 1 / (4 * β) := add_le_add h3 h4
          _ = 1 / (2 * β) := by field_simp; ring)
      (by rw [norm_sub_rev]; exact h2)
    obtain ⟨⟨θ0, hθ0, hz0⟩, huniq, hrate⟩ := hz
    have hfix : ∀ θ, θ - Θn n ω θ = 0 ↔ Θn n ω θ = θ := fun θ => by rw [sub_eq_zero, eq_comm]
    refine ⟨⟨θ0, ⟨hθ0, (hfix θ0).1 hz0⟩, fun θ ⟨hθ, hθf⟩ => huniq θ hθ θ0 hθ0 ((hfix θ).2 hθf) hz0⟩,
      fun θ hθ hθf => ?_⟩
    have := hrate θ hθ ((hfix θ).2 hθf)
    rwa [norm_sub_rev θs] at this
  refine ⟨r, hr, hrr0, ?_, fun ε hε => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
      (Filter.Eventually.of_forall fun n => measureReal_nonneg)
      (Filter.Eventually.of_forall fun n => measureReal_mono fun ω hω => ?_)
    by_contra hb
    exact hω (hgood n ω hb).1
  · obtain ⟨C, hCε⟩ := hO (ε / 2) (by positivity)
    refine ⟨2 * β * C, ?_⟩
    filter_upwards [hCε, hbad.eventually (ge_mem_nhds (by positivity : (0:ℝ) < ε / 2))] with n hn hb
    have hsub : {ω | ∃ θ ∈ closedBall θs r, Θn n ω θ = θ ∧ 2 * β * C < √n * ‖θ - θs‖} ⊆
        Bad n ∪ {ω | C < √n * ‖Θn n ω θs - θs‖} := fun ω ⟨θ, hθ, hθf, hlt⟩ => by
      by_cases hω : ω ∈ Bad n
      · exact Or.inl hω
      · right
        have h1 := (hgood n ω hω).2 θ hθ hθf
        have h2 : √(n : ℝ) * ‖θ - θs‖ ≤ √n * (2 * β * ‖Θn n ω θs - θs‖) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        show C < √n * ‖Θn n ω θs - θs‖
        by_contra hc
        push_neg at hc
        have : 2 * β * (√(n : ℝ) * ‖Θn n ω θs - θs‖) ≤ 2 * β * C := mul_le_mul_of_nonneg_left hc (by positivity)
        nlinarith
    calc _ ≤ (P n).real (Bad n ∪ {ω | C < √n * ‖Θn n ω θs - θs‖}) := measureReal_mono hsub
      _ ≤ (P n).real (Bad n) + (P n).real {ω | C < √n * ‖Θn n ω θs - θs‖} := measureReal_union_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hb hn
      _ = ε := by ring

end Prob

section ULLN

/-- `P^{⊗n}(|avg − mean| ≥ c) ≤ Var/(n c²)`, in real form. -/
lemma lln_real {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P] {Y : Ξ → ℝ}
    (hY : MemLp Y 2 P) {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin n => P).real {ξ | c ≤ |(n : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂P|} ≤
      variance Y P / (n * c ^ 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := FrozenCGMT.Bridge.lln_cheb (τ := Fin n) P hY hc
  simp only [Fintype.card_fin] at h
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by have := variance_nonneg Y P; positivity) h

/-- **Step 1 of `prop:gordon`: uniform LLN.** For a family `F(θ, ·)` in `L²(P)`, Lipschitz in `θ` with constant
`Lip ∈ L²(P)`, `Lip ≥ 0`, and a compact `K`: `P^{⊗n}(sup_{θ∈K} |n⁻¹Σ_i F(θ, ξ_i) − E F(θ)| > ε) → 0`. -/
theorem ulln {Θ Ξ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    {K : Set Θ} (hK : IsCompact K) {F : Θ → Ξ → ℝ} {Lip : Ξ → ℝ}
    (hF : ∀ θ, MemLp (F θ) 2 P) (hL : MemLp Lip 2 P) (hL0 : ∀ ξ, 0 ≤ Lip ξ)
    (hLip : ∀ θ θ' ξ, |F θ ξ - F θ' ξ| ≤ Lip ξ * dist θ θ') (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => P).real
      {ξ | ∃ θ ∈ K, ε < |(n : ℝ)⁻¹ * ∑ i, F θ (ξ i) - ∫ x, F θ x ∂P|}) atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with hK0 | hK0
  · simp [hK0]
  set EL := ∫ x, Lip x ∂P
  have hEL : 0 ≤ EL := integral_nonneg hL0
  set δ := ε / (4 * (EL + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨N, -, U, hU, hnet⟩ := exists_net hK hK0 hδ
  set u : ℕ → ℝ := fun n => ∑ l, variance (F (U l)) P / (n * (ε / 3) ^ 2) + variance Lip P / (n * 1 ^ 2)
  have hu : Tendsto u atTop (𝓝 0) := by
    have := (tendsto_finsetSum (univ : Finset (Fin N)) fun l _ =>
      tendsto_const_div_p (variance (F (U l)) P) ((ε / 3) ^ 2)).add (tendsto_const_div_p (variance Lip P) (1 ^ 2))
    rw [Finset.sum_const_zero, zero_add] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Filter.Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set μ := Measure.pi fun _ : Fin n => P
  have hint : ∀ θ, Integrable (F θ) P := fun θ => (hF θ).integrable one_le_two
  have hsub : {ξ : Fin n → Ξ | ∃ θ ∈ K, ε < |(n : ℝ)⁻¹ * ∑ i, F θ (ξ i) - ∫ x, F θ x ∂P|} ⊆
      (⋃ l, {ξ | ε / 3 ≤ |(n : ℝ)⁻¹ * ∑ i, F (U l) (ξ i) - ∫ x, F (U l) x ∂P|}) ∪
        {ξ | 1 ≤ |(n : ℝ)⁻¹ * ∑ i, Lip (ξ i) - EL|} := by
    rintro ξ ⟨θ, hθ, hlt⟩
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hno
    obtain ⟨h1, h2⟩ := hno
    obtain ⟨l, hl⟩ := hnet θ hθ
    set d := dist θ (U l)
    have hd0 : 0 ≤ d := dist_nonneg
    have hA : |(n : ℝ)⁻¹ * ∑ i, F θ (ξ i) - (n : ℝ)⁻¹ * ∑ i, F (U l) (ξ i)| ≤
        d * ((n : ℝ)⁻¹ * ∑ i, Lip (ξ i)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hn')]
      calc (n : ℝ)⁻¹ * |∑ i, (F θ (ξ i) - F (U l) (ξ i))| ≤ (n : ℝ)⁻¹ * ∑ i, Lip (ξ i) * d :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => hLip _ _ _)) (by positivity)
        _ = d * ((n : ℝ)⁻¹ * ∑ i, Lip (ξ i)) := by rw [← Finset.sum_mul]; ring
    have hB : |∫ x, F θ x ∂P - ∫ x, F (U l) x ∂P| ≤ d * EL := by
      rw [← integral_sub (hint θ) (hint (U l))]
      refine (abs_integral_le_integral_abs).trans ?_
      rw [← integral_const_mul]
      refine integral_mono ((hint θ).sub (hint (U l))).abs ((hL.integrable one_le_two).const_mul d) fun x => ?_
      rw [mul_comm]; exact hLip _ _ _
    have hC := h1 l
    have hD : (n : ℝ)⁻¹ * ∑ i, Lip (ξ i) ≤ EL + 1 := by linarith [le_abs_self ((n : ℝ)⁻¹ * ∑ i, Lip (ξ i) - EL)]
    have hdδ : d * (EL + 1) ≤ ε / 4 := by
      have : d * (EL + 1) ≤ δ * (EL + 1) := mul_le_mul_of_nonneg_right hl.le (by linarith)
      simp only [δ] at this; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by linarith : EL + 1 ≠ 0)] at this
      linarith [show ε * (EL + 1) / (4 * (EL + 1)) = ε / 4 by field_simp]
    have hA' : d * ((n : ℝ)⁻¹ * ∑ i, Lip (ξ i)) ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left hD hd0).trans hdδ
    have hB' : d * EL ≤ ε / 4 := (mul_le_mul_of_nonneg_left (by linarith) hd0).trans hdδ
    have key : |(n : ℝ)⁻¹ * ∑ i, F θ (ξ i) - ∫ x, F θ x ∂P| ≤
        |(n : ℝ)⁻¹ * ∑ i, F θ (ξ i) - (n : ℝ)⁻¹ * ∑ i, F (U l) (ξ i)| +
        |(n : ℝ)⁻¹ * ∑ i, F (U l) (ξ i) - ∫ x, F (U l) x ∂P| + |∫ x, F θ x ∂P - ∫ x, F (U l) x ∂P| := by
      have := abs_add_three ((n : ℝ)⁻¹ * ∑ i, F θ (ξ i) - (n : ℝ)⁻¹ * ∑ i, F (U l) (ξ i))
        ((n : ℝ)⁻¹ * ∑ i, F (U l) (ξ i) - ∫ x, F (U l) x ∂P) (∫ x, F (U l) x ∂P - ∫ x, F θ x ∂P)
      rw [abs_sub_comm (∫ x, F (U l) x ∂P)] at this
      convert this using 2; ring
    linarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add
    ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun l _ =>
      lln_real P (hF (U l)) hn (by positivity))) ?_))
  exact lln_real P hL hn one_pos

end ULLN

end FrozenCGMT.Gauss
