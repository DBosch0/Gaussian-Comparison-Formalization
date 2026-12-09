/-
Paper II, `thm:rsb` and `cor:rsb-gap`: from the two-level identity to a comparison of values.

* `lse_lower`, `lse_upper`: `max f ≤ c⁻¹ log Σ e^{cf} ≤ max f + log|I|/c`.
* **`Fnest_bounds`** (Step 1 of `thm:rsb`): `V − log|I_R|/(βm) ≤ F ≤ V + log|I_L|/β` for `V = min_R max_L H`,
  for every realisation.
* **`rsb_value`** (first display of `thm:rsb`): given the integrated identity of `prop:rsb`,
  `|E V₁ − E V₀ − (βnm/2) I| ≤ ε_{β,m}`.
* **`rsb_lower`** (second display), **`rsb_nonneg`** (parts (a), (b): `Π ≥ 0` ⇒ `E V₁ ≥ E V₀`, letting `β → ∞`),
  **`rsb_skew`** (part (c)).
* **`rsb_gap`**, `rsb_gap_tendsto` (`cor:rsb-gap`), and `dd_le` (`d_L²d_R² ≤ 4(tr Q_L tr Q_R)^{1/2} d_L d_R`).

The identity of `prop:rsb` enters as a hypothesis (`hid`): its deterministic part is `Static/Nested`.
-/
import FrozenCGMT.Static.Nested

open Finset Real MeasureTheory

set_option linter.unusedSectionVars false

noncomputable section

namespace FrozenCGMT.Static

section LSE

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- `max f ≤ c⁻¹ log Σ e^{c f}`. -/
lemma lse_lower {c : ℝ} (hc : 0 < c) (f : ι → ℝ) :
    univ.sup' univ_nonempty f ≤ c⁻¹ * log (∑ i, exp (c * f i)) := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty f
  rw [hi, le_inv_mul_iff₀ hc, ← log_exp (c * f i)]
  exact log_le_log (exp_pos _) (single_le_sum (fun j _ => (exp_pos (c * f j)).le) (mem_univ i))

/-- `c⁻¹ log Σ e^{c f} ≤ max f + log|I|/c`. -/
lemma lse_upper {c : ℝ} (hc : 0 < c) (f : ι → ℝ) :
    c⁻¹ * log (∑ i, exp (c * f i)) ≤ univ.sup' univ_nonempty f + log (Fintype.card ι) / c := by
  set M := univ.sup' univ_nonempty f
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ i, exp (c * f i) ≤ Fintype.card ι * exp (c * M) := by
    calc ∑ i, exp (c * f i) ≤ ∑ _i : ι, exp (c * M) :=
          sum_le_sum fun i _ => exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_sup' f (mem_univ i)) hc.le)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hlog : log (∑ i, exp (c * f i)) ≤ log (Fintype.card ι) + c * M := by
    calc _ ≤ log (Fintype.card ι * exp (c * M)) :=
          log_le_log (sum_pos (fun _ _ => exp_pos _) univ_nonempty) hsum
      _ = _ := by rw [log_mul hcard.ne' (exp_pos _).ne', log_exp]
  rw [inv_mul_le_iff₀ hc]
  calc _ ≤ log (Fintype.card ι) + c * M := hlog
    _ = c * (M + log (Fintype.card ι) / c) := by field_simp; ring

end LSE

variable {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL]
  [Nonempty IR]

/-- The min–max value `V = min_R max_L H(L,R)`. -/
def Vmm (H : IL × IR → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun R : IR => univ.sup' univ_nonempty fun L : IL => H (L, R)

/-- The entropy term `ε_{β,m} = log|I_L|/β + log|I_R|/(βm)`. -/
def epsBM (IL IR : Type*) [Fintype IL] [Fintype IR] (β m : ℝ) : ℝ :=
  log (Fintype.card IL) / β + log (Fintype.card IR) / (β * m)

/-- **`thm:rsb`, Step 1**: `V − log|I_R|/(βm) ≤ F_{β,m} ≤ V + log|I_L|/β` for every landscape `H`. -/
theorem Fnest_bounds {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (H : IL × IR → ℝ) :
    Vmm H - log (Fintype.card IR) / (β * m) ≤ Fnest β m H ∧
      Fnest β m H ≤ Vmm H + log (Fintype.card IL) / β := by
  set φ : IR → ℝ := fun R => univ.sup' univ_nonempty fun L : IL => H (L, R)
  set a : IR → ℝ := fun R => β⁻¹ * lz β H R
  have ha : ∀ R, φ R ≤ a R ∧ a R ≤ φ R + log (Fintype.card IL) / β := fun R =>
    ⟨lse_lower hβ (fun L => H (L, R)), lse_upper hβ (fun L => H (L, R))⟩
  have hbm : 0 < β * m := mul_pos hβ hm
  -- `F = −smax(−a)` with parameter `βm`
  have hF : Fnest β m H = -((β * m)⁻¹ * log (∑ R, exp ((β * m) * (-a R)))) := by
    have : ∀ R, (β * m) * (-a R) = -m * lz β H R := fun R => by simp only [a]; field_simp
    simp only [this, Fnest, lo]; ring
  have hlo := lse_lower hbm (fun R => -a R)
  have hup := lse_upper hbm (fun R => -a R)
  -- `max (−a) = −min a`
  have hmax : univ.sup' univ_nonempty (fun R => -a R) = -univ.inf' univ_nonempty a := by
    obtain ⟨R0, -, h0⟩ := exists_mem_eq_inf' univ_nonempty a
    apply le_antisymm
    · exact sup'_le _ _ fun R _ => neg_le_neg (h0 ▸ inf'_le a (mem_univ R))
    · rw [h0]; exact le_sup' (fun R => -a R) (mem_univ R0)
  have hV1 : Vmm H ≤ univ.inf' univ_nonempty a :=
    le_inf' _ _ fun R _ => (inf'_le φ (mem_univ R)).trans (ha R).1
  have hV2 : univ.inf' univ_nonempty a ≤ Vmm H + log (Fintype.card IL) / β := by
    obtain ⟨R0, -, h0⟩ := exists_mem_eq_inf' univ_nonempty φ
    calc univ.inf' univ_nonempty a ≤ a R0 := inf'_le a (mem_univ R0)
      _ ≤ φ R0 + log (Fintype.card IL) / β := (ha R0).2
      _ = _ := by rw [Vmm, ← h0]
  rw [hmax] at hlo hup
  constructor
  · rw [hF]; linarith
  · rw [hF]; linarith

lemma continuous_Fnest {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) :
    Continuous (fun H : IL × IR → ℝ => Fnest β m H) :=
  continuous_iff_continuousAt.2 fun H => (hasFDerivAt_Fnest β m H hβ hm).continuousAt

section Expect

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Integrability of `F_{β,m}(H)` from that of `V(H)`: they differ by at most `ε_{β,m}`. -/
lemma integrable_Fnest {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) {H : Ω → IL × IR → ℝ}
    (hH : AEStronglyMeasurable H μ) (hV : Integrable (fun ω => Vmm (H ω)) μ) :
    Integrable (fun ω => Fnest β m (H ω)) μ := by
  have hF : AEStronglyMeasurable (fun ω => Fnest β m (H ω)) μ :=
    (continuous_Fnest hβ.ne' (hm.ne')).comp_aestronglyMeasurable hH
  have hd : Integrable (fun ω => Fnest β m (H ω) - Vmm (H ω)) μ := by
    refine Integrable.of_bound (hF.sub hV.aestronglyMeasurable)
      (log (Fintype.card IL) / β + log (Fintype.card IR) / (β * m)) (Filter.Eventually.of_forall fun ω => ?_)
    have h := Fnest_bounds (IL := IL) hβ hm (H ω)
    have h1 : 0 ≤ log (Fintype.card IL) / β :=
      div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) hβ.le
    have h2 : 0 ≤ log (Fintype.card IR) / (β * m) :=
      div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) (mul_pos hβ hm).le
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2]
  convert hd.add hV using 1
  ext ω; simp

/-- Step 1 of `thm:rsb` in expectation: `E V − log|I_R|/(βm) ≤ E F ≤ E V + log|I_L|/β`. -/
lemma expect_Fnest_bounds {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) {H : Ω → IL × IR → ℝ}
    (hH : AEStronglyMeasurable H μ) (hV : Integrable (fun ω => Vmm (H ω)) μ) :
    ∫ ω, Vmm (H ω) ∂μ - log (Fintype.card IR) / (β * m) ≤ ∫ ω, Fnest β m (H ω) ∂μ ∧
      ∫ ω, Fnest β m (H ω) ∂μ ≤ ∫ ω, Vmm (H ω) ∂μ + log (Fintype.card IL) / β := by
  have hF := integrable_Fnest hβ hm hH hV
  have e1 : ∫ ω, (Vmm (H ω) - log (Fintype.card IR) / (β * m)) ∂μ =
      ∫ ω, Vmm (H ω) ∂μ - log (Fintype.card IR) / (β * m) := by
    rw [integral_sub hV (integrable_const _)]; simp
  have e2 : ∫ ω, (Vmm (H ω) + log (Fintype.card IL) / β) ∂μ =
      ∫ ω, Vmm (H ω) ∂μ + log (Fintype.card IL) / β := by
    rw [integral_add hV (integrable_const _)]; simp
  constructor
  · rw [← e1]
    exact integral_mono (hV.sub (integrable_const _)) hF fun ω => (Fnest_bounds (IL := IL) hβ hm (H ω)).1
  · rw [← e2]
    exact integral_mono hF (hV.add (integrable_const _)) fun ω => (Fnest_bounds (IL := IL) hβ hm (H ω)).2

/-- **`thm:rsb`, first display**: if the nested free energies satisfy the identity of `prop:rsb`,
`E F(H₁) − E F(H₀) = (βnm/2) I` with `I = ∫₀¹ E⟨Π⟩_t dt`, then `|E V₁ − E V₀ − (βnm/2) I| ≤ ε_{β,m}`. -/
theorem rsb_value {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (n I : ℝ) {H0 H1 : Ω → IL × IR → ℝ}
    (hH0 : AEStronglyMeasurable H0 μ) (hH1 : AEStronglyMeasurable H1 μ)
    (hV0 : Integrable (fun ω => Vmm (H0 ω)) μ) (hV1 : Integrable (fun ω => Vmm (H1 ω)) μ)
    (hid : ∫ ω, Fnest β m (H1 ω) ∂μ - ∫ ω, Fnest β m (H0 ω) ∂μ = β * n * m / 2 * I) :
    |∫ ω, Vmm (H1 ω) ∂μ - ∫ ω, Vmm (H0 ω) ∂μ - β * n * m / 2 * I| ≤ epsBM IL IR β m := by
  have b0 := expect_Fnest_bounds hβ hm hH0 hV0
  have b1 := expect_Fnest_bounds hβ hm hH1 hV1
  rw [abs_le, epsBM]
  constructor <;> linarith [b0.1, b0.2, b1.1, b1.2]

/-- **`thm:rsb`, second display**: if moreover `I ≥ −I₋` (for `I₋ = ∫₀¹ E⟨(Π_skew)₋⟩_t dt`, using
`Π ≥ Π_skew ≥ −(Π_skew)₋` from `lem:mcs`), then `E V₁ ≥ E V₀ − (βnm/2) I₋ − ε_{β,m}`. -/
theorem rsb_lower {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) {n : ℝ} (hn : 0 ≤ n) (I Iminus : ℝ)
    {H0 H1 : Ω → IL × IR → ℝ} (hH0 : AEStronglyMeasurable H0 μ) (hH1 : AEStronglyMeasurable H1 μ)
    (hV0 : Integrable (fun ω => Vmm (H0 ω)) μ) (hV1 : Integrable (fun ω => Vmm (H1 ω)) μ)
    (hid : ∫ ω, Fnest β m (H1 ω) ∂μ - ∫ ω, Fnest β m (H0 ω) ∂μ = β * n * m / 2 * I) (hI : -Iminus ≤ I) :
    ∫ ω, Vmm (H0 ω) ∂μ - β * n * m / 2 * Iminus - epsBM IL IR β m ≤ ∫ ω, Vmm (H1 ω) ∂μ := by
  have h := abs_le.1 (rsb_value hβ hm n I hH0 hH1 hV0 hV1 hid)
  have : β * n * m / 2 * -Iminus ≤ β * n * m / 2 * I :=
    mul_le_mul_of_nonneg_left hI (by have := mul_pos hβ hm; positivity)
  linarith [h.1]

/-- **`thm:rsb` (a), (b)**: if for every `β > 0` the identity of `prop:rsb` holds with a non-negative bracket
integral `I_β ≥ 0` (`k = 1` by `bracket_unique`; symmetric cross-Grams on one side by `piSkew_of_symm`), then
`E V₁ ≥ E V₀`. -/
theorem rsb_nonneg {m : ℝ} (hm : 0 < m) {n : ℝ} (hn : 0 ≤ n) (I : ℝ → ℝ) (hI : ∀ β, 0 < β → 0 ≤ I β)
    {H0 H1 : Ω → IL × IR → ℝ} (hH0 : AEStronglyMeasurable H0 μ) (hH1 : AEStronglyMeasurable H1 μ)
    (hV0 : Integrable (fun ω => Vmm (H0 ω)) μ) (hV1 : Integrable (fun ω => Vmm (H1 ω)) μ)
    (hid : ∀ β, 0 < β → ∫ ω, Fnest β m (H1 ω) ∂μ - ∫ ω, Fnest β m (H0 ω) ∂μ = β * n * m / 2 * I β) :
    ∫ ω, Vmm (H0 ω) ∂μ ≤ ∫ ω, Vmm (H1 ω) ∂μ := by
  set c := log (Fintype.card IL) + log (Fintype.card IR) / m
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set β := (|c| + 1) / δ
  have hβ : 0 < β := by positivity
  have h := rsb_lower hβ hm hn (I β) 0 hH0 hH1 hV0 hV1 (hid β hβ) (by simpa using hI β hβ)
  have heps : epsBM IL IR β m ≤ δ := by
    have : epsBM IL IR β m = c / β := by simp only [epsBM, c]; field_simp
    rw [this, div_le_iff₀ hβ]
    calc c ≤ |c| + 1 := (le_abs_self c).trans (by linarith)
      _ = δ * β := by simp only [β]; field_simp
  simp only [mul_zero, sub_zero] at h
  linarith

/-- **`thm:rsb` (c)**: if `I ≥ −c_Q S` (by `lem:mcs`, `(Π_skew)₋ ≤ c_Q d_L d_R`, with `S = sup_t E⟨d_Ld_R⟩_t`),
then `E V₁ ≥ E V₀ − (βnm/2) c_Q S − ε_{β,m}`, for every `β, m > 0` (hence also with the infimum over them). -/
theorem rsb_skew {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) {n : ℝ} (hn : 0 ≤ n) (I cQ S : ℝ)
    {H0 H1 : Ω → IL × IR → ℝ} (hH0 : AEStronglyMeasurable H0 μ) (hH1 : AEStronglyMeasurable H1 μ)
    (hV0 : Integrable (fun ω => Vmm (H0 ω)) μ) (hV1 : Integrable (fun ω => Vmm (H1 ω)) μ)
    (hid : ∫ ω, Fnest β m (H1 ω) ∂μ - ∫ ω, Fnest β m (H0 ω) ∂μ = β * n * m / 2 * I) (hI : -(cQ * S) ≤ I) :
    ∫ ω, Vmm (H0 ω) ∂μ - (β * n * m / 2 * (cQ * S) + epsBM IL IR β m) ≤ ∫ ω, Vmm (H1 ω) ∂μ := by
  have := rsb_lower hβ hm hn I (cQ * S) hH0 hH1 hV0 hV1 hid hI
  linarith

/-- **`cor:rsb-gap`**: with `v_t = V_t/n` and `|I| ≤ S` (`S = sup_t E⟨¼d_L²d_R² + c_Q d_L d_R⟩_t` by
`abs_bracket_le`), `|E v₁ − E v₀| ≤ (βm/2) S + ε_{β,m}/n`. For `k = 1` the left side is non-negative
(`rsb_nonneg`). -/
theorem rsb_gap {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) {n : ℝ} (hn : 0 < n) (I S : ℝ) (hIS : |I| ≤ S)
    {H0 H1 : Ω → IL × IR → ℝ} (hH0 : AEStronglyMeasurable H0 μ) (hH1 : AEStronglyMeasurable H1 μ)
    (hV0 : Integrable (fun ω => Vmm (H0 ω)) μ) (hV1 : Integrable (fun ω => Vmm (H1 ω)) μ)
    (hid : ∫ ω, Fnest β m (H1 ω) ∂μ - ∫ ω, Fnest β m (H0 ω) ∂μ = β * n * m / 2 * I) :
    |(∫ ω, Vmm (H1 ω) ∂μ) / n - (∫ ω, Vmm (H0 ω) ∂μ) / n| ≤ β * m / 2 * S + epsBM IL IR β m / n := by
  have h := rsb_value hβ hm n I hH0 hH1 hV0 hV1 hid
  have hc : 0 ≤ β * n * m / 2 := by have := mul_pos hβ hm; positivity
  have h2 : |β * n * m / 2 * I| ≤ β * n * m / 2 * S := by
    rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hIS hc
  have h3 : |∫ ω, Vmm (H1 ω) ∂μ - ∫ ω, Vmm (H0 ω) ∂μ| ≤ β * n * m / 2 * S + epsBM IL IR β m := by
    calc _ = |(∫ ω, Vmm (H1 ω) ∂μ - ∫ ω, Vmm (H0 ω) ∂μ - β * n * m / 2 * I) + β * n * m / 2 * I| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  calc _ ≤ β * n * m / 2 * S + epsBM IL IR β m := h3
    _ = (β * m / 2 * S + epsBM IL IR β m / n) * n := by field_simp

end Expect

/-- **`cor:rsb-gap`, last step**: on the shells `d_L ≤ 2a`, `d_R ≤ 2b` with `a = (tr Q_L)^{1/2}`,
`b = (tr Q_R)^{1/2}` (`frob_sub_le_shell`), so `d_L²d_R² ≤ 4ab d_L d_R`. -/
theorem dd_le {dL dR a b : ℝ} (hL0 : 0 ≤ dL) (hR0 : 0 ≤ dR) (hL : dL ≤ 2 * a) (hR : dR ≤ 2 * b) :
    dL ^ 2 * dR ^ 2 ≤ 4 * (a * b) * (dL * dR) := by
  have h : dL * dR ≤ (2 * a) * (2 * b) := mul_le_mul hL hR hR0 (hL0.trans hL)
  have hp : 0 ≤ dL * dR := mul_nonneg hL0 hR0
  nlinarith

/-- **`cor:rsb-gap`, the limit**: if `ε_n/n → 0` and `β_n m_n S_n → 0`, and the normalised gap is bounded by
`β_n m_n S_n/2 + ε_n/n`, then it tends to `0`. -/
theorem rsb_gap_tendsto (gap bmS eps : ℕ → ℝ) (hgap : ∀ N, |gap N| ≤ bmS N / 2 + eps N)
    (h1 : Filter.Tendsto bmS Filter.atTop (nhds 0)) (h2 : Filter.Tendsto eps Filter.atTop (nhds 0)) :
    Filter.Tendsto gap Filter.atTop (nhds 0) := by
  have hb : Filter.Tendsto (fun N => bmS N / 2 + eps N) Filter.atTop (nhds 0) := by
    simpa using (h1.div_const 2).add h2
  exact squeeze_zero_norm (fun N => by rw [Real.norm_eq_abs]; exact hgap N) hb

end FrozenCGMT.Static

end
