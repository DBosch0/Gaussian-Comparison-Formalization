/-
**Moments of the row functions** (the moment conditions behind `RowIID`). If the row gradient at `0` has a fourth
moment, `E‖∇f(0; ξ)‖⁴ < ∞`, then the row-level targets `Y^Q`, `Y^χ`, `Φ̄` (and `ω̄`, given a quadratic bound on `f`)
are in `L²(P)`, which is what the Chebyshev LLN `lln_cheb` needs.
-/
import FrozenCGMT.Frozen.RowIID

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FrozenCGMT.Bridge

variable {K : Type*} [Fintype K] [DecidableEq K]

local notation "EK" => EuclideanSpace ℝ K

variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
  [SecondCountableTopology Ξ]

lemma integrable_normSq_gauss (Sg : Matrix K K ℝ) :
    Integrable (fun z : EK => ‖z‖ ^ 2) (multivariateGaussian 0 Sg) :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 IsGaussian.memLp_two_id

/-- **A row expectation with quadratic growth is in `L²`.** If `|Φ(ξ, z)| ≤ c₁ + c₂(‖z‖² + h(ξ))` with
`h ∈ L²(P)`, then `ξ ↦ E_z Φ(ξ, z) ∈ L²(P)`. -/
lemma memLp_rE (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P] {Φ : Ξ → EK → ℝ}
    (hΦ : Continuous (fun p : Ξ × EK => Φ p.1 p.2)) {h : Ξ → ℝ} (hh : MemLp h 2 P) {c₁ c₂ : ℝ}
    (hc₂ : 0 ≤ c₂) (hb : ∀ ξ z, |Φ ξ z| ≤ c₁ + c₂ * ‖z‖ ^ 2 + h ξ) : MemLp (rE Sg Φ) 2 P := by
  set G := multivariateGaussian (0 : EK) Sg
  set m2 := ∫ z, ‖z‖ ^ 2 ∂G
  have hmeas : StronglyMeasurable (rE Sg Φ) := RowSide.stronglyMeasurable_rowE Sg hΦ
  have hbd : ∀ ξ, ‖rE Sg Φ ξ‖ ≤ (c₁ + c₂ * m2) + h ξ := fun ξ => by
    have hq : Integrable (fun z : EK => c₂ * ‖z‖ ^ 2) G := (integrable_normSq_gauss Sg).const_mul _
    have hi : Integrable (fun z : EK => (c₁ + c₂ * ‖z‖ ^ 2) + h ξ) G :=
      ((integrable_const _).add hq).add (integrable_const _)
    refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun z => ?_)).trans
      (le_of_eq ?_)
    · rw [Real.norm_eq_abs]; exact hb ξ z
    · have hi1 : Integrable (fun z : EK => c₁ + c₂ * ‖z‖ ^ 2) G := (integrable_const c₁).add hq
      rw [integral_add (f := fun z : EK => c₁ + c₂ * ‖z‖ ^ 2) (g := fun _ => h ξ) hi1
        (integrable_const (h ξ)), integral_add (f := fun _ => c₁) (g := fun z : EK => c₂ * ‖z‖ ^ 2)
        (integrable_const c₁) hq, integral_const_mul]
      simp [m2, G]
  have hg : MemLp (fun ξ => (c₁ + c₂ * m2) + h ξ) 2 P := (memLp_const _).add hh
  refine hg.mono hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  exact (hbd ξ).trans (Real.le_norm_self _)

/-- `‖g(ξ, 0)‖² ∈ L²(P)` from the fourth moment. -/
lemma memLp_gsq (F : RowSide Ξ K) (P : Measure Ξ) (hg4 : Integrable (fun ξ => ‖F.g ξ 0‖ ^ 4) P) :
    MemLp (fun ξ => ‖F.g ξ 0‖ ^ 2) 2 P := by
  have hc : Continuous (fun ξ => ‖F.g ξ 0‖ ^ 2) :=
    (F.hcont.comp (continuous_id.prodMk continuous_const)).norm.pow 2
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ?_
  refine hg4.congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only; ring

lemma sol_sq_le (F : RowSide Ξ K) (ξ : Ξ) (z : EK) :
    ‖F.sol ξ z‖ ^ 2 ≤ 2 / F.μ ^ 2 * (‖z‖ ^ 2 + ‖F.g ξ 0‖ ^ 2) := by
  have h := F.norm_sol_le ξ z
  have hμ := F.hμ
  have h0 : 0 ≤ ‖F.sol ξ z‖ := norm_nonneg _
  have h1 : ‖F.sol ξ z‖ ^ 2 ≤ ((‖z‖ + ‖F.g ξ 0‖) / F.μ) ^ 2 := pow_le_pow_left₀ h0 h 2
  refine h1.trans ?_
  rw [div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [sq_nonneg (‖z‖ - ‖F.g ξ 0‖)]

/-- **`Y^Q ∈ L²`** from `E‖∇f(0;ξ)‖⁴ < ∞`. -/
theorem memLp_YQ (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    (hg4 : Integrable (fun ξ => ‖F.g ξ 0‖ ^ 4) P) (a b : K) : MemLp (YQ F Sg a b) 2 P := by
  have hμ := F.hμ
  refine memLp_rE Sg P (cont_solmul F a b) ((memLp_gsq F P hg4).const_mul (2 / F.μ ^ 2)) (c₁ := 0)
    (c₂ := 2 / F.μ ^ 2) (by positivity) fun ξ z => ?_
  have ha := PiLp.norm_apply_le (F.sol ξ z) a
  have hb := PiLp.norm_apply_le (F.sol ξ z) b
  rw [Real.norm_eq_abs] at ha hb
  rw [abs_mul, zero_add]
  have := sol_sq_le F ξ z
  calc |F.sol ξ z a| * |F.sol ξ z b| ≤ ‖F.sol ξ z‖ * ‖F.sol ξ z‖ :=
        mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
    _ ≤ _ := by nlinarith

/-- **`Y^χ ∈ L²`** (it is bounded by `μ⁻¹`). -/
theorem memLp_Yχ (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    (a b : K) : MemLp (Yχ F Sg a b) 2 P :=
  memLp_rE Sg P (F.continuous_respEnt a b) (memLp_const (0:ℝ)) (c₁ := F.μ⁻¹) (c₂ := 0) le_rfl
    fun ξ z => by simpa using F.abs_respEnt_le ξ z a b

/-- Quadratic growth of a `RowFn`: `|φ(y)| ≤ |φ(0)| + h₁ + (h₁ + h₂)‖y‖²`. -/
lemma RowFn.abs_le (φ : RowFn K) (y : EK) :
    |φ.φ y| ≤ |φ.φ 0| + φ.h₁ + (φ.h₁ + φ.h₂) * ‖y‖ ^ 2 := by
  have h1 := φ.h₁_nonneg
  have h2 := φ.h₂_nonneg
  have hmv : ‖φ.φ y - φ.φ 0‖ ≤ (φ.h₁ + φ.h₂ * ‖y‖) * ‖y - 0‖ := by
    refine (convex_closedBall (0 : EK) ‖y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun x => innerSL ℝ (φ.gφ x)) (fun x _ => (φ.hφ x).hasFDerivWithinAt) (fun x hx => ?_)
      (Metric.mem_closedBall_self (norm_nonneg _)) (by simp)
    rw [innerSL_apply_norm]
    refine (φ.norm_gφ_le x).trans ?_
    have : ‖x‖ ≤ ‖y‖ := by simpa using hx
    nlinarith
  rw [sub_zero, Real.norm_eq_abs] at hmv
  have hy : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
  have := abs_sub_abs_le_abs_sub (φ.φ y) (φ.φ 0)
  nlinarith [norm_nonneg y]

/-- **`Φ̄ ∈ L²`** for every `RowFn` `φ`, from `E‖∇f(0;ξ)‖⁴ < ∞`. -/
theorem memLp_Φbar (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    (hg4 : Integrable (fun ξ => ‖F.g ξ 0‖ ^ 4) P) (φ : RowFn K) : MemLp (Φbar F Sg φ) 2 P := by
  have hμ := F.hμ
  have h1 := φ.h₁_nonneg
  have h2 := φ.h₂_nonneg
  refine memLp_rE Sg P (cont_solφ F φ) ((memLp_gsq F P hg4).const_mul ((φ.h₁ + φ.h₂) * (2 / F.μ ^ 2)))
    (c₁ := |φ.φ 0| + φ.h₁)
    (c₂ := (φ.h₁ + φ.h₂) * (2 / F.μ ^ 2)) (by positivity) fun ξ z => ?_
  have := φ.abs_le (F.sol ξ z)
  have hs := sol_sq_le F ξ z
  have : (φ.h₁ + φ.h₂) * ‖F.sol ξ z‖ ^ 2 ≤ (φ.h₁ + φ.h₂) * (2 / F.μ ^ 2 * (‖z‖ ^ 2 + ‖F.g ξ 0‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  nlinarith

/-- **`ω̄ ∈ L²`**, given `E‖∇f(0;ξ)‖⁴ < ∞` and a quadratic bound `|f(ξ, y)| ≤ c_f(‖y‖² + h_f(ξ))`, `h_f ∈ L²`. -/
theorem memLp_ωL (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    (hg4 : Integrable (fun ξ => ‖F.g ξ 0‖ ^ 4) P) {cf : ℝ} (hcf : 0 ≤ cf) {hf : Ξ → ℝ}
    (hhf : MemLp hf 2 P) (hfb : ∀ ξ y, |F.f ξ y| ≤ cf * (‖y‖ ^ 2 + hf ξ)) :
    MemLp (ωL F Sg) 2 P := by
  have hμ := F.hμ
  set A := 1 / 2 + cf + ‖F.S‖ / 2
  have hA : 0 ≤ A := by positivity
  set c := 2 / F.μ ^ 2
  have hc : 0 ≤ c := by positivity
  refine memLp_rE Sg P F.continuous_omega
    (((memLp_gsq F P hg4).const_mul (A * c)).add (hhf.const_mul cf)) (c₁ := 0)
    (c₂ := 1 / 2 + A * c) (by positivity) fun ξ z => ?_
  have hs := sol_sq_le F ξ z
  have e1 : |⟪z, F.sol ξ z⟫| ≤ (‖z‖ ^ 2 + ‖F.sol ξ z‖ ^ 2) / 2 := by
    have := abs_real_inner_le_norm z (F.sol ξ z)
    nlinarith [sq_nonneg (‖z‖ - ‖F.sol ξ z‖)]
  have e2 : |⟪F.S (F.sol ξ z), F.sol ξ z⟫| ≤ ‖F.S‖ * ‖F.sol ξ z‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := F.S.le_opNorm (F.sol ξ z)
    nlinarith [norm_nonneg (F.sol ξ z)]
  have e3 := hfb ξ (F.sol ξ z)
  have ho : |F.omega ξ z| ≤ |⟪z, F.sol ξ z⟫| + |F.f ξ (F.sol ξ z)| +
      |⟪F.S (F.sol ξ z), F.sol ξ z⟫| / 2 := by
    simp only [RowSide.omega]
    have := abs_add_three ⟪z, F.sol ξ z⟫ (F.f ξ (F.sol ξ z)) (⟪F.S (F.sol ξ z), F.sol ξ z⟫ / 2)
    rw [abs_div, abs_two] at this
    exact this
  have hy : A * ‖F.sol ξ z‖ ^ 2 ≤ A * (c * (‖z‖ ^ 2 + ‖F.g ξ 0‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hs hA
  calc |F.omega ξ z| ≤ (‖z‖ ^ 2 + ‖F.sol ξ z‖ ^ 2) / 2 + cf * (‖F.sol ξ z‖ ^ 2 + hf ξ) +
        ‖F.S‖ * ‖F.sol ξ z‖ ^ 2 / 2 := by linarith
    _ = ‖z‖ ^ 2 / 2 + A * ‖F.sol ξ z‖ ^ 2 + cf * hf ξ := by simp only [A]; ring
    _ ≤ ‖z‖ ^ 2 / 2 + A * (c * (‖z‖ ^ 2 + ‖F.g ξ 0‖ ^ 2)) + cf * hf ξ := by linarith
    _ = _ := by simp only [Pi.add_apply]; ring

/-! ### The row-input events, with only the fourth-moment hypothesis -/

section Events

open FrozenCGMT.Est (Consts)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ]
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL]
  [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

/-- `P(|n⁻¹Σ_i Y(ξ_i) − EY| > d n^{-1/2}) ≤ Var Y/d²`. -/
theorem avg_prob_L [Nonempty ι] (Q : Consts ι κ) (P : Measure ΞL) [IsProbabilityMeasure P]
    {Y : ΞL → ℝ} (hY : MemLp Y 2 P) {d : ℝ} (hd : 0 < d) :
    (Measure.pi fun _ : ι => P) {ξ | ¬ |nR⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂P| ≤ d * Q.s⁻¹} ≤
      ENNReal.ofReal (variance Y P / d ^ 2) := by
  have hn := nR_pos Q
  have hc : 0 < d * Q.s⁻¹ := mul_pos hd (inv_pos.2 Q.s_pos)
  have e : nR * (d * Q.s⁻¹) ^ 2 = d ^ 2 := by rw [mul_pow, sq_s_inv]; field_simp
  have h := lln_cheb (τ := ι) P hY hc
  rw [e] at h
  exact (measure_mono fun ξ hξ => le_of_lt (not_le.1 hξ)).trans h

/-- `P(|p⁻¹Σ_j Y(ς_j) − EY| > d n^{-1/2}) ≤ α Var Y/d²`. -/
theorem avg_prob_R [Nonempty κ] (Q : Consts ι κ) (P : Measure ΞR) [IsProbabilityMeasure P]
    {Y : ΞR → ℝ} (hY : MemLp Y 2 P) {d : ℝ} (hd : 0 < d) :
    (Measure.pi fun _ : κ => P) {ς | ¬ |pR⁻¹ * ∑ j, Y (ς j) - ∫ x, Y x ∂P| ≤ d * Q.s⁻¹} ≤
      ENNReal.ofReal (Q.α * variance Y P / d ^ 2) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hc : 0 < d * Q.s⁻¹ := mul_pos hd (inv_pos.2 Q.s_pos)
  have e : pR * (d * Q.s⁻¹) ^ 2 = d ^ 2 / Q.α := by
    rw [mul_pow, sq_s_inv, ← np_ratio Q]; field_simp
  have h := lln_cheb (τ := κ) P hY hc
  rw [e] at h
  refine (measure_mono fun ξ hξ => le_of_lt (not_le.1 hξ)).trans (h.trans (le_of_eq ?_))
  congr 1; field_simp

/-- `P(Σ_i ‖g(ξ_i, 0)‖² ≥ c² n) ≤ E‖g(ξ, 0)‖²/c²`. -/
theorem grad_prob {τ : Type*} [Fintype τ] [Nonempty τ] {Ξ : Type*} [TopologicalSpace Ξ]
    [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ] (F : RowSide Ξ K)
    (P : Measure Ξ) [IsProbabilityMeasure P] (hg4 : Integrable (fun ξ => ‖F.g ξ 0‖ ^ 4) P)
    {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : τ => P) {ξ | ¬ ∑ i, ‖F.g (ξ i) 0‖ ^ 2 < c ^ 2 * Fintype.card τ} ≤
      ENNReal.ofReal ((∫ x, ‖F.g x 0‖ ^ 2 ∂P) / c ^ 2) := by
  have h := markov_sum (τ := τ) P (Y := fun ξ => ‖F.g ξ 0‖ ^ 2) (fun _ => by positivity)
    ((memLp_gsq F P hg4).integrable one_le_two) (pow_pos hc 2)
  exact (measure_mono fun ξ hξ => not_lt.1 hξ).trans h

/-- `goodL_prob` with only `E‖∇f^L(0;ξ)‖⁴ < ∞`. -/
theorem goodL_prob4 [Nonempty ι] {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ)
    (FL : RowSide ΞL K) (PL : Measure ΞL) [IsProbabilityMeasure PL]
    (hg4 : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) {d : ℝ} (hd : 0 < d) :
    (Measure.pi fun _ : ι => PL) {ξ | ¬ GoodL C Q FL PL d ξ} ≤
      ENNReal.ofReal (∑ a, ∑ b, (variance (YQ FL C.QR a b) PL + variance (Yχ FL C.QR a b) PL) / d ^ 2) :=
  goodL_prob C Q FL PL (fun a b => memLp_YQ FL _ PL hg4 a b) (fun a b => memLp_Yχ FL _ PL a b) hd

/-- `goodR_prob` with only `E‖∇f^R(0;ς)‖⁴ < ∞`. -/
theorem goodR_prob4 [Nonempty κ] {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ)
    (FR : RowSide ΞR K) (PR : Measure ΞR) [IsProbabilityMeasure PR]
    (hg4 : Integrable (fun ξ => ‖FR.g ξ 0‖ ^ 4) PR) {d : ℝ} (hd : 0 < d) :
    (Measure.pi fun _ : κ => PR) {ς | ¬ GoodR C Q FR PR d ς} ≤
      ENNReal.ofReal (∑ a, ∑ b, Q.α * (variance (YQ FR (Q.α • C.QL) a b) PR +
        variance (Yχ FR (Q.α • C.QL) a b) PR) / d ^ 2) :=
  goodR_prob C Q FR PR (fun a b => memLp_YQ FR _ PR hg4 a b) (fun a b => memLp_Yχ FR _ PR a b) hd

end Events

end FrozenCGMT.Bridge
