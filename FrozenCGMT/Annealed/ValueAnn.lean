/-
**`thm:main`, second display, value bound, annealed**: with random row inputs,

  `|E V(1) − E V(0) − n c⋆| ≤ C`   (`value_ann`),

with `E` over the row inputs, `X` and `ψ`, and `C` independent of `n`.

For each row input `w`, `E_g V_w(1) − E_g V_w(0) = ∫₀¹ E_g RHSV_w(s) ds` (`V_integral_eq`, `lem:regs`), and pointwise
`|RHSV − n c⋆| ≤ p‖δχ‖‖Δ‖ + (kα/μ) Z⁴ ≤ (p/2)(‖δχ‖² + ‖Δ‖²) + (kα/μ) Z⁴` (`abs_RHSV_sub_le`). Tonelli in `(w, s, g)`
and the annealed `L²` bounds `eχ_ann`, `eΔ_ann` (`E‖δχ‖², E‖Δ‖² ≤ C_D/n`) and `Zk_ann` give `C = C_D/α + (kα/μ) M_Z`.
Unlike the quenched `frozen_value`, no good event for the row inputs is needed.
-/
import FrozenCGMT.Annealed.Dev
import FrozenCGMT.Frozen.Value
import FrozenCGMT.General.RegsC1

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts fro)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Annealed

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)
local notation "W" => (ι → ΞL) × (κ → ΞR)
local notation "θs" => Frozen.Core.thS

lemma continuous_thS₂ : Continuous fun q : ℝ × (Fin (N + 1) → ℝ) => θs q.1 q.2 := by
  unfold Frozen.Core.thS Frozen.Core.th; fun_prop

/-- The pointwise bound on `|RHSV − n c⋆|`. -/
noncomputable def Bv (F : IIDFam Q FL FR Λ N) (s : ℝ) (p : W × (Fin (N + 1) → ℝ)) : ℝ :=
  pR / 2 * (eχ F.C₀ (Gm (F.m p.1) (θs s p.2)) ^ 2 + eΔ F.C₀ (ofLp ((F.m p.1).X (θs s p.2))) ^ 2) +
    Q.μ⁻¹ * kR * Q.α * (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ 4

lemma continuous_Bv (F : IIDFam Q FL FR Λ N) :
    Continuous fun q : ℝ × (W × (Fin (N + 1) → ℝ)) => Bv F q.1 q.2 := by
  have hθ : Continuous fun q : ℝ × (W × (Fin (N + 1) → ℝ)) => (q.2.1, (θs q.1 q.2.2 : Frozen.Par N)) :=
    (continuous_fst.comp continuous_snd).prodMk
      (continuous_thS₂.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hX := F.continuous_X.comp hθ
  have hG := (continuous_mat (ι := ι) (κ := κ) (K := K)).comp (F.continuous_HiX.comp hθ)
  unfold Bv
  exact (continuous_const.mul ((((continuous_eχ F.C₀).comp hG).pow 2).add
    (((continuous_eΔ F.C₀).comp ((PiLp.continuous_ofLp 2 _).comp hX)).pow 2))).add
    (continuous_const.mul ((continuous_const.add (hX.norm.div_const _)).pow 4))

lemma continuous_Bv_s (F : IIDFam Q FL FR Λ N) (s : ℝ) :
    Continuous fun p : W × (Fin (N + 1) → ℝ) => Bv F s p := by
  have hX := cont_XS F s
  have hG := cont_GS F s
  unfold Bv
  exact (continuous_const.mul ((((continuous_eχ F.C₀).comp hG).pow 2).add
    (((continuous_eΔ F.C₀).comp ((PiLp.continuous_ofLp 2 _).comp hX)).pow 2))).add
    (continuous_const.mul ((continuous_const.add (hX.norm.div_const _)).pow 4))

lemma Bv_nonneg (F : IIDFam Q FL FR Λ N) (s : ℝ) (p : W × (Fin (N + 1) → ℝ)) : 0 ≤ Bv F s p := by
  have := Q.hμ; have := Q.hα; have := Q.s_pos
  unfold Bv; positivity

/-- `|RHSV − n c⋆| ≤ Bv` pointwise. -/
lemma abs_RHSV_le_Bv (F : IIDFam Q FL FR Λ N) (s : ℝ) (w : W) (g : Fin (N + 1) → ℝ) :
    |(F.m w).RHSV (θs s g) - nR * cstar F.C₀| ≤ Bv F s (w, g) := by
  have h := abs_RHSV_sub_le (F.H w) (θs s g)
  rw [F.cstar_eq w, eχ_eq F w, eΔ_eq F w] at h
  refine h.trans ?_
  unfold Bv
  have hp : 0 ≤ pR := by positivity
  set a := eχ F.C₀ (Gm (F.m w) (θs s g))
  set b := eΔ F.C₀ (ofLp ((F.m w).X (θs s g)))
  have : pR * a * b ≤ pR / 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  show pR * a * b + _ ≤ pR / 2 * (a ^ 2 + b ^ 2) + Q.μ⁻¹ * kR * Q.α * (1 + _ / Real.sqrt nR) ^ 4
  linarith

variable (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

/-- The constant of `value_ann`. -/
noncomputable def CVa (F : IIDFam Q FL FR Λ N) : ℝ :=
  CD PL PR F / Q.α + Q.μ⁻¹ * kR * Q.α * MZ PL PR F 2

/-- `E Bv(s) ≤ C_D/α + (kα/μ) M_Z` (real form). -/
lemma int_Bv_real [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (Bv F s) (PA ι κ PL PR N) ∧ ∫ p, Bv F s p ∂(PA ι κ PL PR N) ≤ CVa PL PR F := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hμ := Q.hμ
  obtain ⟨i1, e1⟩ := eχ_ann PL PR F fp hg4L hg4R hs
  obtain ⟨i2, e2⟩ := eΔ_ann PL PR F fp hg4L hg4R hs
  have hL2 : Integrable (fun ξ => g0sq FL ξ ^ 2) PL :=
    hg4L.congr (Filter.Eventually.of_forall fun ξ => by simp only [g0sq]; ring)
  have hR2 : Integrable (fun ς => g0sq FR ς ^ 2) PR :=
    hg4R.congr (Filter.Eventually.of_forall fun ξ => by simp only [g0sq]; ring)
  obtain ⟨i3, e3⟩ := Zk_ann PL PR F 2 hL2 hR2 hs
  have hA : Integrable (fun p => pR / 2 * (eχ F.C₀ (Gm (F.m p.1) (θs s p.2)) ^ 2 +
      eΔ F.C₀ (ofLp ((F.m p.1).X (θs s p.2))) ^ 2)) (PA ι κ PL PR N) := (i1.add i2).const_mul (pR / 2)
  have hB : Integrable (fun p => Q.μ⁻¹ * kR * Q.α * (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ (2 * 2))
      (PA ι κ PL PR N) := i3.const_mul (Q.μ⁻¹ * kR * Q.α)
  have hint : Integrable (Bv F s) (PA ι κ PL PR N) := hA.add hB
  refine ⟨hint, ?_⟩
  have e : ∫ p, Bv F s p ∂(PA ι κ PL PR N) =
      pR / 2 * (∫ p, eχ F.C₀ (Gm (F.m p.1) (θs s p.2)) ^ 2 ∂(PA ι κ PL PR N) +
        ∫ p, eΔ F.C₀ (ofLp ((F.m p.1).X (θs s p.2))) ^ 2 ∂(PA ι κ PL PR N)) +
      Q.μ⁻¹ * kR * Q.α * ∫ p, (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ (2 * 2) ∂(PA ι κ PL PR N) := by
    rw [← integral_add i1 i2, ← integral_const_mul, ← integral_const_mul, ← integral_add hA hB]
    rfl
  rw [e, CVa]
  have hpn : pR / 2 * (CD PL PR F / nR + CD PL PR F / nR) = CD PL PR F / Q.α := by
    rw [Q.hnp]; field_simp; ring
  have h1 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity : 0 ≤ pR / 2)
  have h2 := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ Q.μ⁻¹ * kR * Q.α)
  linarith

lemma int_Bv_le [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫⁻ p, ENNReal.ofReal (Bv F s p) ∂(PA ι κ PL PR N) ≤ ENNReal.ofReal (CVa PL PR F) := by
  obtain ⟨hint, h⟩ := int_Bv_real PL PR F fp hg4L hg4R hs
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (Bv_nonneg F s))]
  exact ENNReal.ofReal_le_ofReal h

/-- The value at `θs s g`. -/
noncomputable abbrev Vs (F : IIDFam Q FL FR Λ N) (s : ℝ) (p : W × (Fin (N + 1) → ℝ)) : ℝ :=
  (F.m p.1).Ω (fsum (F.R p.1)) (θs s p.2) ((F.m p.1).X (θs s p.2))

/-- For one row input: `‖E_g V(1) − E_g V(0) − n c⋆‖ ≤ ∫_{(0,1)} E_g Bv(s) ds`. -/
lemma quenched_incr (F : IIDFam Q FL FR Λ N) (w : W) :
    ‖(∫ g, Vs F 1 (w, g) ∂(gaussPi (N + 1)) - ∫ g, Vs F 0 (w, g) ∂(gaussPi (N + 1))) - nR * cstar F.C₀‖ₑ ≤
      ∫⁻ s in Set.Ioo (0:ℝ) 1, ∫⁻ g, ENNReal.ofReal (Bv F s (w, g)) ∂(gaussPi (N + 1)) := by
  set m := F.m w
  have hV := m.V_integral_eq (hasFDerivAt_fsum (F.R w)) (pg_fsum (F.R w))
  set h : ℝ → ℝ := fun s => ∫ g, m.RHSV (θs s g) ∂(gaussPi (N + 1))
  have hc : ContinuousOn h (Set.Icc 0 1) :=
    Frozen.Core.continuousOn_E_θ m.toCore.continuous_RHSV m.toCore.pgP_RHSV
  have hii : IntervalIntegrable h volume 0 1 := (hc.intervalIntegrable_of_Icc zero_le_one)
  have e : (∫ g, Vs F 1 (w, g) ∂(gaussPi (N + 1)) - ∫ g, Vs F 0 (w, g) ∂(gaussPi (N + 1))) -
      nR * cstar F.C₀ = ∫ s in Set.Ioo (0:ℝ) 1, (h s - nR * cstar F.C₀) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub hii intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [Vs, sub_zero, one_smul, smul_eq_mul, one_mul]
    rw [← hV]
  rw [e]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hi := int_RHSV m hs
  have e2 : h s - nR * cstar F.C₀ = ∫ g, (m.RHSV (θs s g) - nR * cstar F.C₀) ∂(gaussPi (N + 1)) := by
    rw [integral_sub hi (integrable_const _)]; simp [h]
  rw [e2]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun g => ?_)
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (abs_RHSV_le_Bv F s w g)

/-- **`thm:main`, value bound, annealed**: `|E V(1) − E V(0) − n c⋆| ≤ C_D/α + (kα/μ) M_Z`, with `E` over the row
inputs, `X` and `ψ`, and a constant independent of `n` (`CD`, `MZ` are). -/
theorem value_ann [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (hV1 : Integrable (Vs F 1) (PA ι κ PL PR N)) (hV0 : Integrable (Vs F 0) (PA ι κ PL PR N)) :
    |∫ p, Vs F 1 p ∂(PA ι κ PL PR N) - ∫ p, Vs F 0 p ∂(PA ι κ PL PR N) - nR * cstar F.C₀| ≤ CVa PL PR F := by
  set γ := gaussPi (N + 1)
  set PW' := PW ι κ PL PR
  set D : W → ℝ := fun w => (∫ g, Vs F 1 (w, g) ∂γ - ∫ g, Vs F 0 (w, g) ∂γ) - nR * cstar F.C₀
  have hD : Integrable D PW' :=
    (hV1.integral_prod_left.sub hV0.integral_prod_left).sub (integrable_const _)
  have e : ∫ p, Vs F 1 p ∂(PA ι κ PL PR N) - ∫ p, Vs F 0 p ∂(PA ι κ PL PR N) - nR * cstar F.C₀ =
      ∫ w, D w ∂PW' := by
    have h1 := hV1.integral_prod_left
    have h0 := hV0.integral_prod_left
    have h10 : Integrable (fun w => ∫ g, Vs F 1 (w, g) ∂γ - ∫ g, Vs F 0 (w, g) ∂γ) PW' := h1.sub h0
    rw [integral_prod _ hV1, integral_prod _ hV0]
    simp only [D]
    rw [integral_sub h10 (integrable_const _), integral_sub h1 h0, integral_const]
    simp
  -- Tonelli
  have hmB : Measurable fun q : (W × ℝ) × (Fin (N + 1) → ℝ) => ENNReal.ofReal (Bv F q.1.2 (q.1.1, q.2)) :=
    ((continuous_Bv F).comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).measurable.ennreal_ofReal
  have hmI : Measurable fun x : W × ℝ => ∫⁻ g, ENNReal.ofReal (Bv F x.2 (x.1, g)) ∂γ :=
    hmB.lintegral_prod_right'
  have key : ∫⁻ w, ‖D w‖ₑ ∂PW' ≤ ENNReal.ofReal (CVa PL PR F) := by
    calc ∫⁻ w, ‖D w‖ₑ ∂PW'
        ≤ ∫⁻ w, (∫⁻ s in Set.Ioo (0:ℝ) 1, ∫⁻ g, ENNReal.ofReal (Bv F s (w, g)) ∂γ) ∂PW' :=
          lintegral_mono fun w => quenched_incr F w
      _ = ∫⁻ s in Set.Ioo (0:ℝ) 1, (∫⁻ w, ∫⁻ g, ENNReal.ofReal (Bv F s (w, g)) ∂γ ∂PW') :=
          lintegral_lintegral_swap hmI.aemeasurable
      _ = ∫⁻ s in Set.Ioo (0:ℝ) 1, ∫⁻ p, ENNReal.ofReal (Bv F s p) ∂(PA ι κ PL PR N) := by
          refine lintegral_congr fun s => ?_
          have hc := continuous_Bv_s F s
          have := lintegral_prod (μ := PW ι κ PL PR) (ν := gaussPi (N + 1))
            (fun p => ENNReal.ofReal (Bv F s p)) hc.measurable.ennreal_ofReal.aemeasurable
          exact this.symm
      _ ≤ ∫⁻ s in Set.Ioo (0:ℝ) 1, ENNReal.ofReal (CVa PL PR F) := by
          refine setLIntegral_mono measurable_const fun s hs => ?_
          have hs' : s ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hs
          exact int_Bv_le PL PR F fp hg4L hg4R hs'
      _ = ENNReal.ofReal (CVa PL PR F) := by simp
  have hC : 0 ≤ CVa PL PR F :=
    (integral_nonneg fun p => Bv_nonneg F 0 p).trans
      (int_Bv_real PL PR F fp hg4L hg4R (s := 0) ⟨le_rfl, zero_le_one⟩).2
  rw [e]
  have h := (eNorm_integral_le_lintegral_eNorm D).trans key
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hC] at h
  exact h

/-! ### Integrability of the value under a quadratic growth bound on `f` -/

/-- `|Ω_θ(x)| ≤ 2Σ_c |g_c| A(1 + ‖x‖²) + 2A(1 + ‖x‖²) + c(Σ_i |h_L(ξ_i)| + Σ_j |h_R(ς_j)|)` for `s ∈ [0,1]`. -/
lemma abs_Vs_le (F : IIDFam Q FL FR Λ N) {cfL cfR : ℝ} (hcfL : 0 ≤ cfL) (hcfR : 0 ≤ cfR)
    {hfL : ΞL → ℝ} {hfR : ΞR → ℝ}
    (hfbL : ∀ ξ y, |FL.f ξ y| ≤ cfL * (‖y‖ ^ 2 + hfL ξ))
    (hfbR : ∀ ς y, |FR.f ς y| ≤ cfR * (‖y‖ ^ 2 + hfR ς))
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (p : W × (Fin (N + 1) → ℝ)) :
    let A := (∑ c, (‖F.m₀.M c‖ + ‖F.m₀.nv c‖)) + ‖F.m₀.S0‖ + (cfL + cfR)
    let Y := 1 + ‖(F.m p.1).X (θs s p.2)‖ ^ 2
    |Vs F s p| ≤ 2 * (∑ c, |p.2 c| * (A * Y)) + 2 * (A * Y) +
      (cfL + cfR) * ((∑ i, |hfL (p.1.1 i)|) + ∑ j, |hfR (p.1.2 j)|) := by
  intro A Y
  set x := (F.m p.1).X (θs s p.2)
  set g := p.2
  have ha0 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
  have ha1 : Real.sqrt s ≤ 1 := Real.sqrt_le_one.2 hs.2
  have hb0 : 0 ≤ Real.sqrt (1 - s) := Real.sqrt_nonneg _
  have hb1 : Real.sqrt (1 - s) ≤ 1 := Real.sqrt_le_one.2 (by linarith [hs.1])
  have hx0 := norm_nonneg x
  have hxY : ‖x‖ ≤ Y := by simp only [Y]; nlinarith [sq_nonneg (‖x‖ - 1)]
  have hx2Y : ‖x‖ ^ 2 ≤ Y := by simp only [Y]; linarith
  have hY0 : 0 ≤ Y := by positivity
  have hM : ∀ c, ‖F.m₀.M c‖ ≤ A := fun c => by
    have h1 : ‖F.m₀.M c‖ + ‖F.m₀.nv c‖ ≤ ∑ c, (‖F.m₀.M c‖ + ‖F.m₀.nv c‖) :=
      single_le_sum (f := fun c => ‖F.m₀.M c‖ + ‖F.m₀.nv c‖) (fun c _ => by positivity) (mem_univ c)
    have := norm_nonneg (F.m₀.nv c); have := norm_nonneg F.m₀.S0
    simp only [A]; linarith
  have hnv : ∀ c, ‖F.m₀.nv c‖ ≤ A := fun c => by
    have h1 : ‖F.m₀.M c‖ + ‖F.m₀.nv c‖ ≤ ∑ c, (‖F.m₀.M c‖ + ‖F.m₀.nv c‖) :=
      single_le_sum (f := fun c => ‖F.m₀.M c‖ + ‖F.m₀.nv c‖) (fun c _ => by positivity) (mem_univ c)
    have := norm_nonneg (F.m₀.M c); have := norm_nonneg F.m₀.S0
    simp only [A]; linarith
  have hA0 : 0 ≤ A := by
    have : 0 ≤ ∑ c, (‖F.m₀.M c‖ + ‖F.m₀.nv c‖) := sum_nonneg fun c _ => by positivity
    have := norm_nonneg F.m₀.S0
    simp only [A]; linarith
  have hS : ‖F.m₀.S0‖ ≤ A := by
    have : 0 ≤ ∑ c, (‖F.m₀.M c‖ + ‖F.m₀.nv c‖) := sum_nonneg fun c _ => by positivity
    simp only [A]; linarith
  -- the quadratic terms
  have t1 : ∀ c, |(Real.sqrt s * g c) * (⟪F.m₀.M c x, x⟫ / 2)| ≤ |g c| * (A * Y) / 2 := fun c => by
    have hi : |⟪F.m₀.M c x, x⟫| ≤ A * Y :=
      (abs_real_inner_le_norm _ _).trans (by
        calc ‖F.m₀.M c x‖ * ‖x‖ ≤ ‖F.m₀.M c‖ * ‖x‖ * ‖x‖ :=
              mul_le_mul_of_nonneg_right ((F.m₀.M c).le_opNorm x) hx0
          _ = ‖F.m₀.M c‖ * ‖x‖ ^ 2 := by ring
          _ ≤ A * Y := mul_le_mul (hM c) hx2Y (by positivity) hA0)
    rw [abs_mul, abs_mul, abs_div, abs_two, abs_of_nonneg ha0]
    have := abs_nonneg (g c)
    calc Real.sqrt s * |g c| * (|⟪F.m₀.M c x, x⟫| / 2) ≤ 1 * |g c| * (A * Y / 2) := by gcongr
      _ = _ := by ring
  have t2 : ∀ c, |(Real.sqrt (1 - s) * g c) * ⟪F.m₀.nv c, x⟫| ≤ |g c| * (A * Y) := fun c => by
    have hi : |⟪F.m₀.nv c, x⟫| ≤ A * Y :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hnv c) hxY hx0 hA0)
    rw [abs_mul, abs_mul, abs_of_nonneg hb0]
    have := abs_nonneg (g c)
    calc Real.sqrt (1 - s) * |g c| * |⟪F.m₀.nv c, x⟫| ≤ 1 * |g c| * (A * Y) := by gcongr
      _ = _ := by ring
  have t3 : |Real.sqrt (1 - s) ^ 2 * (⟪F.m₀.S0 x, x⟫ / 2)| ≤ A * Y / 2 := by
    have hi : |⟪F.m₀.S0 x, x⟫| ≤ A * Y :=
      (abs_real_inner_le_norm _ _).trans (by
        calc ‖F.m₀.S0 x‖ * ‖x‖ ≤ ‖F.m₀.S0‖ * ‖x‖ * ‖x‖ :=
              mul_le_mul_of_nonneg_right (F.m₀.S0.le_opNorm x) hx0
          _ = ‖F.m₀.S0‖ * ‖x‖ ^ 2 := by ring
          _ ≤ A * Y := mul_le_mul hS hx2Y (by positivity) hA0)
    rw [abs_mul, abs_div, abs_two, abs_of_nonneg (by positivity)]
    have : Real.sqrt (1 - s) ^ 2 ≤ 1 := by nlinarith
    calc Real.sqrt (1 - s) ^ 2 * (|⟪F.m₀.S0 x, x⟫| / 2) ≤ 1 * (A * Y / 2) := by gcongr
      _ = _ := by ring
  -- the potential
  have t4 : |fsum (F.R p.1) x| ≤ (cfL + cfR) * (Y + ((∑ i, |hfL (p.1.1 i)|) + ∑ j, |hfR (p.1.2 j)|)) := by
    simp only [fsum, F.fr_eq]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hr : ∀ r, |FrozenCGMT.Bridge.rowF FL FR p.1 r (rowL r x)| ≤ (cfL + cfR) * ‖rowL r x‖ ^ 2 +
        (cfL + cfR) * Sum.elim (fun i => |hfL (p.1.1 i)|) (fun j => |hfR (p.1.2 j)|) r := by
      rintro (i | j)
      · simp only [FrozenCGMT.Bridge.rowF, Sum.elim_inl]
        refine (hfbL _ _).trans ?_
        have h1 := le_abs_self (hfL (p.1.1 i)); have h2 := sq_nonneg ‖rowL (Sum.inl i) x‖
        have h3 := abs_nonneg (hfL (p.1.1 i))
        nlinarith [mul_le_mul_of_nonneg_left h1 hcfL, mul_nonneg hcfR h2, mul_nonneg hcfR h3]
      · simp only [FrozenCGMT.Bridge.rowF, Sum.elim_inr]
        refine (hfbR _ _).trans ?_
        have h1 := le_abs_self (hfR (p.1.2 j)); have h2 := sq_nonneg ‖rowL (Sum.inr j) x‖
        have h3 := abs_nonneg (hfR (p.1.2 j))
        nlinarith [mul_le_mul_of_nonneg_left h1 hcfR, mul_nonneg hcfL h2, mul_nonneg hcfL h3]
    refine (sum_le_sum fun r _ => hr r).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_norm_rowL_sq, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have : 0 ≤ cfL + cfR := by linarith
    nlinarith
  have hc : cfL + cfR ≤ A := by
    have : 0 ≤ ∑ c, (‖F.m₀.M c‖ + ‖F.m₀.nv c‖) := sum_nonneg fun c _ => by positivity
    have := norm_nonneg F.m₀.S0
    simp only [A]; linarith
  -- assemble
  set S1 := ∑ c, (Real.sqrt s * g c) * (⟪F.m₀.M c x, x⟫ / 2)
  set S2 := ∑ c, (Real.sqrt (1 - s) * g c) * ⟪F.m₀.nv c, x⟫
  have e1 : |S1| ≤ ∑ c, |g c| * (A * Y) / 2 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => t1 c)
  have e2 : |S2| ≤ ∑ c, |g c| * (A * Y) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => t2 c)
  have e3 : ∑ c, |g c| * (A * Y) / 2 + ∑ c, |g c| * (A * Y) = 3 / 2 * ∑ c, |g c| * (A * Y) := by
    rw [← sum_div]; ring
  have hG0 : 0 ≤ ∑ c, |g c| * (A * Y) := sum_nonneg fun c _ => by positivity
  have hH0 : 0 ≤ (∑ i, |hfL (p.1.1 i)|) + ∑ j, |hfR (p.1.2 j)| :=
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have hcY : (cfL + cfR) * Y ≤ A * Y := mul_le_mul_of_nonneg_right hc hY0
  have e4 := abs_add_le (S1 + S2 + fsum (F.R p.1) x) (Real.sqrt (1 - s) ^ 2 * (⟪F.m₀.S0 x, x⟫ / 2))
  have e5 := abs_add_le (S1 + S2) (fsum (F.R p.1) x)
  have e6 := abs_add_le S1 S2
  have eV : Vs F s p = S1 + S2 + fsum (F.R p.1) x + Real.sqrt (1 - s) ^ 2 * (⟪F.m₀.S0 x, x⟫ / 2) := by
    show (F.m p.1).Ω (fsum (F.R p.1)) (θs s p.2) x = _
    simp only [Frozen.Core.Ω, F.lin.hM, F.lin.hnv, F.lin.hS0]
    rfl
  rw [eV]
  rw [mul_add] at t4
  linarith [t3, t4, mul_nonneg hA0 hY0]

/-- `V(s)` is integrable for the joint law of the row inputs and `g`, under the quadratic growth bound
`|f(ξ, y)| ≤ c(‖y‖² + h(ξ))` with `h` integrable (as in `joint_value_fluct`). -/
lemma integrable_Vs (F : IIDFam Q FL FR Λ N) {cfL cfR : ℝ} (hcfL : 0 ≤ cfL) (hcfR : 0 ≤ cfR)
    {hfL : ΞL → ℝ} {hfR : ΞR → ℝ} (ihL : Integrable hfL PL) (ihR : Integrable hfR PR)
    (hfbL : ∀ ξ y, |FL.f ξ y| ≤ cfL * (‖y‖ ^ 2 + hfL ξ))
    (hfbR : ∀ ς y, |FR.f ς y| ≤ cfR * (‖y‖ ^ 2 + hfR ς))
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (Vs F s) (PA ι κ PL PR N) := by
  set A := (∑ c, (‖F.m₀.M c‖ + ‖F.m₀.nv c‖)) + ‖F.m₀.S0‖ + (cfL + cfR)
  have hX := cont_XS F s
  set Y : W × (Fin (N + 1) → ℝ) → ℝ := fun p => 1 + ‖(F.m p.1).X (θs s p.2)‖ ^ 2
  have hYc : Continuous Y := continuous_const.add (hX.norm.pow 2)
  -- `Y ∈ L²`
  have hL2 : Integrable (fun ξ => g0sq FL ξ ^ 2) PL :=
    hg4L.congr (Filter.Eventually.of_forall fun ξ => by simp only [g0sq]; ring)
  have hR2 : Integrable (fun ς => g0sq FR ς ^ 2) PR :=
    hg4R.congr (Filter.Eventually.of_forall fun ξ => by simp only [g0sq]; ring)
  obtain ⟨iZ, -⟩ := Zk_ann PL PR F 2 hL2 hR2 hs
  have hs0 := Q.s_pos
  have hY2 : MemLp Y 2 (PA ι κ PL PR N) := by
    refine (memLp_two_iff_integrable_sq hYc.aestronglyMeasurable).2 ?_
    refine ((iZ.const_mul (2 * Q.s ^ 4)).add (integrable_const (2:ℝ))).mono'
      (hYc.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    simp only [Y, Real.norm_eq_abs, Pi.add_apply]
    set t := ‖(F.m p.1).X (θs s p.2)‖
    have ht := norm_nonneg ((F.m p.1).X (θs s p.2))
    have hZ : t ≤ Q.s * (1 + t / Q.s) := by rw [mul_add, mul_div_cancel₀ _ hs0.ne']; linarith
    have hZ4 : t ^ 4 ≤ Q.s ^ 4 * (1 + t / Q.s) ^ (2 * 2) := by
      rw [show 2 * 2 = 4 from rfl, ← mul_pow]; exact pow_le_pow_left₀ ht hZ 4
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (t ^ 2 - 1)]
  have hAY : MemLp (fun p => A * Y p) 2 (PA ι κ PL PR N) := hY2.const_mul A
  -- `|g_c| ∈ L²`
  have hgc : ∀ c, MemLp (fun p : W × (Fin (N + 1) → ℝ) => |p.2 c|) 2 (PA ι κ PL PR N) := fun c => by
    have h := ((memLp_coord_gauss c).norm).comp_measurePreserving
      (measurePreserving_snd (μ := PW ι κ PL PR) (ν := gaussPi (N + 1)))
    simpa [Function.comp_def, Real.norm_eq_abs] using h
  have i1 : Integrable (fun p : W × (Fin (N + 1) → ℝ) => 2 * ∑ c, |p.2 c| * (A * Y p)) (PA ι κ PL PR N) :=
    (integrable_finsetSum _ fun c _ => (hgc c).integrable_mul hAY).const_mul 2
  have i2 : Integrable (fun p : W × (Fin (N + 1) → ℝ) => 2 * (A * Y p)) (PA ι κ PL PR N) :=
    (hAY.integrable one_le_two).const_mul 2
  have mpL : ∀ i, MeasurePreserving (fun p : W × (Fin (N + 1) → ℝ) => p.1.1 i) (PA ι κ PL PR N) PL := fun i =>
    (measurePreserving_eval (fun _ : ι => PL) i).comp
      (measurePreserving_fst.comp (measurePreserving_fst (μ := PW ι κ PL PR) (ν := gaussPi (N + 1))))
  have mpR : ∀ j, MeasurePreserving (fun p : W × (Fin (N + 1) → ℝ) => p.1.2 j) (PA ι κ PL PR N) PR := fun j =>
    (measurePreserving_eval (fun _ : κ => PR) j).comp
      (measurePreserving_snd.comp (measurePreserving_fst (μ := PW ι κ PL PR) (ν := gaussPi (N + 1))))
  have i3 : Integrable (fun p : W × (Fin (N + 1) → ℝ) =>
      (cfL + cfR) * ((∑ i, |hfL (p.1.1 i)|) + ∑ j, |hfR (p.1.2 j)|)) (PA ι κ PL PR N) := by
    have a1 : ∀ i, Integrable (fun p : W × (Fin (N + 1) → ℝ) => |hfL (p.1.1 i)|) (PA ι κ PL PR N) := fun i =>
      ((mpL i).integrable_comp ihL.abs.aestronglyMeasurable).2 ihL.abs
    have a2 : ∀ j, Integrable (fun p : W × (Fin (N + 1) → ℝ) => |hfR (p.1.2 j)|) (PA ι κ PL PR N) := fun j =>
      ((mpR j).integrable_comp ihR.abs.aestronglyMeasurable).2 ihR.abs
    have b1 : Integrable (fun p : W × (Fin (N + 1) → ℝ) => ∑ i, |hfL (p.1.1 i)|) (PA ι κ PL PR N) :=
      integrable_finsetSum _ fun i _ => a1 i
    have b2 : Integrable (fun p : W × (Fin (N + 1) → ℝ) => ∑ j, |hfR (p.1.2 j)|) (PA ι κ PL PR N) :=
      integrable_finsetSum _ fun j _ => a2 j
    exact (b1.add b2).const_mul _
  refine ((i1.add i2).add i3).mono' (F.continuous_value s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact abs_Vs_le F hcfL hcfR hfbL hfbR hs p

/-- **`thm:main`, value bound, annealed, with the integrability derived**: as `value_ann`, with the integrability of
`V(0)`, `V(1)` replaced by the quadratic growth bound `|f(ξ, y)| ≤ c(‖y‖² + h(ξ))`, `h` integrable. -/
theorem value_ann' [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {cfL cfR : ℝ} (hcfL : 0 ≤ cfL) (hcfR : 0 ≤ cfR)
    {hfL : ΞL → ℝ} {hfR : ΞR → ℝ} (ihL : Integrable hfL PL) (ihR : Integrable hfR PR)
    (hfbL : ∀ ξ y, |FL.f ξ y| ≤ cfL * (‖y‖ ^ 2 + hfL ξ))
    (hfbR : ∀ ς y, |FR.f ς y| ≤ cfR * (‖y‖ ^ 2 + hfR ς)) :
    |∫ p, Vs F 1 p ∂(PA ι κ PL PR N) - ∫ p, Vs F 0 p ∂(PA ι κ PL PR N) - nR * cstar F.C₀| ≤ CVa PL PR F :=
  value_ann PL PR F fp hg4L hg4R
    (integrable_Vs PL PR F hcfL hcfR ihL ihR hfbL hfbR hg4L hg4R ⟨zero_le_one, le_rfl⟩)
    (integrable_Vs PL PR F hcfL hcfR ihL ihR hfbL hfbR hg4L hg4R ⟨le_rfl, zero_le_one⟩)

end FrozenCGMT.Annealed
