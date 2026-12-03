/-
**`lem:apriori`** in the frozen model: moments of `Z_s = 1 + ‖x_s‖/√n`.

* `ibp_sq`, `fourth_moment`: for `ψ = Σ_c g_c v_c` with `g` standard Gaussian, `E‖ψ‖² = T := Σ_c ‖v_c‖²` and
  `E‖ψ‖⁴ ≤ 5T²` (Gaussian integration by parts and the Poincaré inequality).
* `norm_X_le_psi`: `‖x_θ‖ ≤ (|b| ‖Σ_c g_c n_c‖ + ‖∇f(0)‖)/μ` (`thm:blockdef`).
* `apriori`: if `‖∇f(0)‖ ≤ c₀√n` and `Σ_c ‖n_c‖² ≤ t₀ n` (for Paper I, `Σ_c‖n_c‖² = tr 𝒢(Q) = n(tr Q_L + tr Q_R)`),
  then `E Z_s⁴ ≤ 8(1 + c₀/μ)⁴ + 40 t₀²/μ⁴` and `E Z_s³ ≤` the same, for every `s ∈ [0,1]`.
-/
import FrozenCGMT.Frozen.Regs
import FrozenCGMT.Gaussian.Correlated

open RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}

/-- `g ↦ Σ_c g_c v_c`. -/
noncomputable def linL (v : Fin (N + 1) → E) : (Fin (N + 1) → ℝ) →L[ℝ] E :=
  ∑ c, (ContinuousLinearMap.proj c).smulRight (v c)

lemma linL_apply (v : Fin (N + 1) → E) (g : Fin (N + 1) → ℝ) : linL v g = ∑ c, g c • v c := by
  simp [linL]

lemma linL_single (v : Fin (N + 1) → E) (a : Fin (N + 1)) : linL v (Pi.single a 1) = v a := by
  simp only [linL_apply, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- `Σ_c ‖v_c‖²`. -/
noncomputable def Tv (v : Fin (N + 1) → E) : ℝ := ∑ c, ‖v c‖ ^ 2

lemma Tv_nonneg (v : Fin (N + 1) → E) : 0 ≤ Tv v := sum_nonneg fun _ _ => sq_nonneg _

lemma pg_linear (f : (Fin (N + 1) → ℝ) →L[ℝ] ℝ) : PolyGrowth (fun g => f g) :=
  polyGrowth_of_linear fun g => by
    refine (f.le_opNorm g).trans ?_
    nlinarith [norm_nonneg g, norm_nonneg f]

lemma pd_linear (f : (Fin (N + 1) → ℝ) →L[ℝ] ℝ) (a : Fin (N + 1)) (g : Fin (N + 1) → ℝ) :
    pd (fun g => f g) a g = f (Pi.single a 1) := by
  unfold pd; rw [show (fun g => f g) = ⇑f from rfl, f.fderiv]

/-- `E[g_c ⟪v_c, ψ⟫] = ‖v_c‖²` summed: `E‖ψ‖² = Σ_c ‖v_c‖²`. -/
theorem ibp_sq (v : Fin (N + 1) → E) :
    ∫ g, ‖linL v g‖ ^ 2 ∂(gaussPi (N + 1)) = Tv v := by
  have key : ∀ c, ∫ g, g c * ⟪v c, linL v g⟫ ∂(gaussPi (N + 1)) = ‖v c‖ ^ 2 := fun c => by
    set f : (Fin (N + 1) → ℝ) →L[ℝ] ℝ := (innerSL ℝ (v c)).comp (linL v)
    have h := gaussian_ibp c (F := fun g => f g) f.contDiff (pg_linear f) (by
      rw [show pd (fun g => f g) c = fun _ => f (Pi.single c 1) from funext (pd_linear f c)]
      exact polyGrowth_const _)
    simp_rw [pd_linear] at h
    simpa [f, linL_single, real_inner_self_eq_norm_sq] using h
  have hint : ∀ c, Integrable (fun g : Fin (N + 1) → ℝ => g c * ⟪v c, linL v g⟫) (gaussPi (N + 1)) :=
    fun c => ((pg_linear ((innerSL ℝ (v c)).comp (linL v))).mul_coord c).integrable
      (by fun_prop)
  have : (fun g => ‖linL v g‖ ^ 2) = fun g => ∑ c, g c * ⟪v c, linL v g⟫ := by
    funext g
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [linL_apply v g]
    rw [sum_inner]
    refine sum_congr rfl fun c _ => ?_
    rw [real_inner_smul_left, ← linL_apply]
  rw [this, integral_finsetSum _ fun c _ => hint c]
  exact sum_congr rfl fun c _ => key c

/-- `E‖ψ‖⁴ ≤ 5 (Σ_c ‖v_c‖²)²`. -/
theorem fourth_moment (v : Fin (N + 1) → E) :
    ∫ g, (‖linL v g‖ ^ 2) ^ 2 ∂(gaussPi (N + 1)) ≤ 5 * Tv v ^ 2 := by
  set L := linL v
  set F : (Fin (N + 1) → ℝ) → ℝ := fun g => ⟪L g, L g⟫
  have hFeq : ∀ g, F g = ‖L g‖ ^ 2 := fun g => real_inner_self_eq_norm_sq _
  have hFd : ∀ g, HasFDerivAt F ((fderivInnerCLM ℝ (L g, L g)).comp (L.prod L)) g := fun g =>
    L.hasFDerivAt.inner ℝ L.hasFDerivAt
  have hpd : ∀ a, pd F a = fun g => 2 * ⟪L g, v a⟫ := fun a => by
    funext g
    unfold pd
    rw [(hFd g).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      linL_single, L]
    rw [real_inner_comm (v a)]; ring
  have hpdpd : ∀ a b, pd (pd F a) b = fun _ => 2 * ⟪v b, v a⟫ := fun a b => by
    funext g
    rw [hpd a]
    have : (fun g => 2 * ⟪L g, v a⟫) = fun g => ((2 : ℝ) • (innerSL ℝ (v a)).comp L) g := by
      funext g; simp [real_inner_comm]
    rw [this, pd_linear]
    simp [L, linL_single, real_inner_comm]
  have hC2 : ContDiff ℝ 2 F := L.contDiff.inner ℝ L.contDiff
  have pgF : PolyGrowth F := by
    refine PolyGrowth.of_le ((polyGrowth_norm.pow 2).const_mul (‖L‖ ^ 2)) fun g => ?_
    rw [hFeq, abs_of_nonneg (sq_nonneg _)]
    have := L.le_opNorm g
    calc ‖L g‖ ^ 2 ≤ (‖L‖ * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = _ := by ring
  have pg1 : ∀ a, PolyGrowth (pd F a) := fun a => by
    rw [hpd a]
    have : (fun g => 2 * ⟪L g, v a⟫) = fun g => ((2 : ℝ) • (innerSL ℝ (v a)).comp L) g := by
      funext g; simp [real_inner_comm]
    rw [this]; exact pg_linear _
  have pg2 : ∀ a b, PolyGrowth (pd (pd F a) b) := fun a b => by
    rw [hpdpd a b]; exact polyGrowth_const _
  have hP := gaussian_poincare hC2 pgF pg1 pg2
  have hEF : ∫ g, F g ∂(gaussPi (N + 1)) = Tv v := by simp_rw [hFeq]; exact ibp_sq v
  -- the gradient
  have hgrad : ∀ g, ∑ a, pd F a g ^ 2 ≤ 4 * Tv v * F g := fun g => by
    simp_rw [hpd]
    rw [Tv, mul_assoc, sum_mul, mul_sum]
    refine sum_le_sum fun a _ => ?_
    have := abs_real_inner_le_norm (L g) (v a)
    rw [hFeq]
    have h2 : ⟪L g, v a⟫ ^ 2 ≤ (‖L g‖ * ‖v a‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    nlinarith
  have hint1 : ∀ a, Integrable (fun g => pd F a g ^ 2) (gaussPi (N + 1)) := fun a =>
    ((pg1 a).pow 2).integrable (by rw [hpd a]; fun_prop)
  have hintF : Integrable F (gaussPi (N + 1)) := pgF.integrable hC2.continuous.aestronglyMeasurable
  have hsum : ∑ a, ∫ g, pd F a g ^ 2 ∂(gaussPi (N + 1)) ≤ 4 * Tv v * Tv v := by
    rw [← integral_finsetSum _ fun a _ => hint1 a]
    calc ∫ g, ∑ a, pd F a g ^ 2 ∂(gaussPi (N + 1)) ≤ ∫ g, 4 * Tv v * F g ∂(gaussPi (N + 1)) :=
          integral_mono (integrable_finsetSum _ fun a _ => hint1 a) (hintF.const_mul _) hgrad
      _ = 4 * Tv v * Tv v := by rw [integral_const_mul, hEF]
  have : ∫ g, F g ^ 2 ∂(gaussPi (N + 1)) ≤ 5 * Tv v ^ 2 := by
    rw [hEF] at hP; nlinarith
  simpa [hFeq] using this

end FrozenCGMT.Gauss

namespace FrozenCGMT.Frozen.Model

open FrozenCGMT.Frozen.Core FrozenCGMT.Frozen.Data

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (m : Model E N)

/-- `‖x_θ‖ ≤ (|b| ‖Σ_c g_c n_c‖ + ‖∇f(0)‖)/μ`. -/
lemma norm_X_le_psi (θ : Par N) :
    ‖m.X θ‖ ≤ (|θ.2.1| * ‖linL m.nv θ.2.2‖ + ‖m.gf 0‖) / m.μ := by
  refine (m.X_spec θ).2.trans (div_le_div_of_nonneg_right ?_ m.hμ.le)
  refine (m.hJ _).trans ?_
  have : m.gradΩ θ 0 = θ.2.1 • linL m.nv θ.2.2 + m.gf 0 := by
    simp [gradΩ, linL_apply, Finset.smul_sum, smul_smul]
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]

lemma pow4_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b), sq_nonneg (a ^ 2 - b ^ 2), mul_nonneg ha hb,
    sq_nonneg (a * b), mul_nonneg (mul_nonneg ha hb) (sq_nonneg (a - b))]

/-- The a priori constant. -/
noncomputable def M4 (μ c₀ t₀ : ℝ) : ℝ := 8 * (1 + c₀ / μ) ^ 4 + 40 * t₀ ^ 2 / μ ^ 4

set_option maxHeartbeats 1000000 in
/-- **`lem:apriori`** (fourth moment). -/
theorem apriori4 {nn c₀ t₀ : ℝ} (hn : 0 < nn) (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nn)
    (hT : Tv m.nv ≤ t₀ * nn) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ 4 ∂(gaussPi (N + 1)) ≤ M4 m.μ c₀ t₀ := by
  have hμ := m.hμ
  have hsq : 0 < Real.sqrt nn := Real.sqrt_pos.2 hn
  set A := 1 + c₀ / m.μ
  set B := 1 / m.μ
  have hA : 0 ≤ A := by positivity
  have hb : |Real.sqrt (1 - s)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]; linarith [hs.1]
  -- pointwise
  have hpt : ∀ g : Fin (N + 1) → ℝ, (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ 4 ≤
      8 * A ^ 4 + 8 * B ^ 4 / nn ^ 2 * (‖linL m.nv g‖ ^ 2) ^ 2 := fun g => by
    have hx := m.norm_X_le_psi (thS s g)
    simp only [thS, th] at hx
    have hy := norm_nonneg (linL m.nv g)
    have h1 : 1 + ‖m.X (thS s g)‖ / Real.sqrt nn ≤ A + B * (‖linL m.nv g‖ / Real.sqrt nn) := by
      have : ‖m.X (thS s g)‖ ≤ (‖linL m.nv g‖ + c₀ * Real.sqrt nn) / m.μ := by
        refine hx.trans (div_le_div_of_nonneg_right ?_ hμ.le)
        have := mul_le_mul_of_nonneg_right hb hy
        linarith
      have h2 : ‖m.X (thS s g)‖ / Real.sqrt nn ≤ (‖linL m.nv g‖ + c₀ * Real.sqrt nn) / m.μ / Real.sqrt nn :=
        div_le_div_of_nonneg_right this hsq.le
      have e : (‖linL m.nv g‖ + c₀ * Real.sqrt nn) / m.μ / Real.sqrt nn =
          c₀ / m.μ + B * (‖linL m.nv g‖ / Real.sqrt nn) := by
        simp only [B]; field_simp; ring
      simp only [A]; linarith
    have hz : 0 ≤ 1 + ‖m.X (thS s g)‖ / Real.sqrt nn := by positivity
    have hBy : 0 ≤ B * (‖linL m.nv g‖ / Real.sqrt nn) := by positivity
    calc (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ 4 ≤ (A + B * (‖linL m.nv g‖ / Real.sqrt nn)) ^ 4 :=
          pow_le_pow_left₀ hz h1 4
      _ ≤ 8 * (A ^ 4 + (B * (‖linL m.nv g‖ / Real.sqrt nn)) ^ 4) := pow4_le _ _ hA hBy
      _ = _ := by
          have : Real.sqrt nn ^ 4 = nn ^ 2 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hn.le]
          rw [mul_pow, div_pow (‖linL m.nv g‖), this]; ring
  -- integrability
  have hc : Continuous (fun g : Fin (N + 1) → ℝ => m.X (th (Real.sqrt s) (Real.sqrt (1 - s)) g)) :=
    m.contDiff_X.continuous.comp (continuous_th _ _)
  have hint1 : Integrable (fun g => (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ 4) (gaussPi (N + 1)) := by
    have : PolyGrowth (fun z : E => (1 + ‖z‖ / Real.sqrt nn) ^ 4) := by
      have h := ((polyGrowth_const (E := E) 1).add (polyGrowth_norm.const_mul (Real.sqrt nn)⁻¹)).pow 4
      simpa [div_eq_inv_mul] using h
    exact (m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) this).integrable
      ((continuous_const.add (hc.norm.div_const _)).pow 4).aestronglyMeasurable
  have hpsi : PolyGrowth (fun g : Fin (N + 1) → ℝ => (‖linL m.nv g‖ ^ 2) ^ 2) :=
    ((polyGrowth_norm.comp (g := linL m.nv) (K := ‖linL m.nv‖) fun g =>
      ((linL m.nv).le_opNorm g).trans (by nlinarith [norm_nonneg g, norm_nonneg (linL m.nv)])).pow 2).pow 2
  have hint2 : Integrable (fun g : Fin (N + 1) → ℝ => (‖linL m.nv g‖ ^ 2) ^ 2) (gaussPi (N + 1)) :=
    hpsi.integrable (by have := (linL m.nv).continuous; fun_prop)
  calc _ ≤ ∫ g, (8 * A ^ 4 + 8 * B ^ 4 / nn ^ 2 * (‖linL m.nv g‖ ^ 2) ^ 2) ∂(gaussPi (N + 1)) :=
        integral_mono hint1 ((integrable_const _).add (hint2.const_mul _)) hpt
    _ = 8 * A ^ 4 + 8 * B ^ 4 / nn ^ 2 * ∫ g, (‖linL m.nv g‖ ^ 2) ^ 2 ∂(gaussPi (N + 1)) := by
        rw [integral_add (integrable_const _) (hint2.const_mul _),
          integral_const_mul (8 * B ^ 4 / nn ^ 2) (fun g => (‖linL m.nv g‖ ^ 2) ^ 2)]
        simp
    _ ≤ 8 * A ^ 4 + 8 * B ^ 4 / nn ^ 2 * (5 * Tv m.nv ^ 2) := by
        gcongr; exact fourth_moment m.nv
    _ ≤ 8 * A ^ 4 + 8 * B ^ 4 / nn ^ 2 * (5 * (t₀ * nn) ^ 2) := by
        gcongr; exact Tv_nonneg _
    _ = M4 m.μ c₀ t₀ := by
        simp only [M4, A, B]; field_simp; ring

/-- **`lem:apriori`** (third moment): `Z ≥ 1`, so `Z³ ≤ Z⁴`. -/
theorem apriori3 {nn c₀ t₀ : ℝ} (hn : 0 < nn) (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nn)
    (hT : Tv m.nv ≤ t₀ * nn) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ 3 ∂(gaussPi (N + 1)) ≤ M4 m.μ c₀ t₀ := by
  have hc : Continuous (fun g : Fin (N + 1) → ℝ => m.X (th (Real.sqrt s) (Real.sqrt (1 - s)) g)) :=
    m.contDiff_X.continuous.comp (continuous_th _ _)
  have pg : ∀ k : ℕ, PolyGrowth (fun g : Fin (N + 1) → ℝ => (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ k) :=
    fun k => by
      have : PolyGrowth (fun z : E => (1 + ‖z‖ / Real.sqrt nn) ^ k) := by
        have h := ((polyGrowth_const (E := E) 1).add (polyGrowth_norm.const_mul (Real.sqrt nn)⁻¹)).pow k
        simpa [div_eq_inv_mul] using h
      exact m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) this
  refine le_trans (integral_mono ((pg 3).integrable
      ((continuous_const.add (hc.norm.div_const _)).pow 3).aestronglyMeasurable) ((pg 4).integrable
      ((continuous_const.add (hc.norm.div_const _)).pow 4).aestronglyMeasurable)
    fun g => ?_) (m.apriori4 hn hc₀ hf0 hT hs)
  have : 1 ≤ 1 + ‖m.X (thS s g)‖ / Real.sqrt nn := by
    have : 0 ≤ ‖m.X (thS s g)‖ / Real.sqrt nn := by positivity
    linarith
  exact pow_le_pow_right₀ this (by norm_num)

end FrozenCGMT.Frozen.Model
