/-
**`lem:apriori` for every `q`.** For `ψ = Σ_c g_c v_c` with `g` standard Gaussian, Gaussian integration by parts gives
`E‖ψ‖^{2m+2} ≤ (2m+1) T E‖ψ‖^{2m}` with `T = Σ_c ‖v_c‖²` (`moment_step`), hence `E‖ψ‖^{2m} ≤ (2m−1)!! T^m`
(`even_moment`). With `thm:blockdef` (`norm_X_le_psi`) this gives, for every real `q ≥ 0` and `s ∈ [0,1]`,
`E Z_s^q ≤ C_q` and `E‖x_s‖^q ≤ C_q n^{q/2}` (`apriori_q`, `apriori_norm_q`).
-/
import FrozenCGMT.Frozen.Apriori

open RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}

/-- `(2m−1)!!`. -/
def dfr : ℕ → ℝ
  | 0 => 1
  | m + 1 => (2 * m + 1) * dfr m

lemma dfr_pos : ∀ m, 0 < dfr m
  | 0 => by simp [dfr]
  | m + 1 => by simp only [dfr]; have := dfr_pos m; positivity

lemma pg_sqnorm (v : Fin (N + 1) → E) : PolyGrowth (fun g => ‖linL v g‖ ^ 2) := by
  refine PolyGrowth.of_le ((polyGrowth_norm.pow 2).const_mul (‖linL v‖ ^ 2)) fun g => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  have := (linL v).le_opNorm g
  calc ‖linL v g‖ ^ 2 ≤ (‖linL v‖ * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := by ring

lemma pg_inner (v : Fin (N + 1) → E) (w : E) : PolyGrowth (fun g => ⟪w, linL v g⟫) :=
  pg_linear ((innerSL ℝ w).comp (linL v))

set_option maxHeartbeats 1000000 in
/-- **One step of Gaussian integration by parts**: `E‖ψ‖^{2m+2} ≤ (2m+1) T E‖ψ‖^{2m}`. -/
theorem moment_step (v : Fin (N + 1) → E) (m : ℕ) :
    ∫ g, (‖linL v g‖ ^ 2) ^ (m + 1) ∂(gaussPi (N + 1)) ≤
      (2 * m + 1) * Tv v * ∫ g, (‖linL v g‖ ^ 2) ^ m ∂(gaussPi (N + 1)) := by
  set L := linL v
  set F : (Fin (N + 1) → ℝ) → ℝ := fun g => ⟪L g, L g⟫
  have hFeq : ∀ g, F g = ‖L g‖ ^ 2 := fun g => real_inner_self_eq_norm_sq _
  have hF0 : ∀ g, 0 ≤ F g := fun g => by rw [hFeq]; positivity
  have hFd : ∀ g, HasFDerivAt F ((fderivInnerCLM ℝ (L g, L g)).comp (L.prod L)) g := fun g =>
    L.hasFDerivAt.inner ℝ L.hasFDerivAt
  have hFdir : ∀ g a, (fderivInnerCLM ℝ (L g, L g)).comp (L.prod L) (Pi.single a 1) = 2 * ⟪v a, L g⟫ :=
    fun g a => by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
        L, linL_single]
      rw [real_inner_comm (v a)]; ring
  set ℓ : Fin (N + 1) → (Fin (N + 1) → ℝ) →L[ℝ] ℝ := fun c => (innerSL ℝ (v c)).comp L
  have hℓ : ∀ c g, ℓ c g = ⟪v c, L g⟫ := fun c g => rfl
  set h : Fin (N + 1) → (Fin (N + 1) → ℝ) → ℝ := fun c g => ℓ c g * F g ^ m
  have hhd : ∀ c g, HasFDerivAt (h c)
      (ℓ c g • (m • F g ^ (m - 1)) • (fderivInnerCLM ℝ (L g, L g)).comp (L.prod L) +
        F g ^ m • ℓ c) g := fun c g =>
    (ℓ c).hasFDerivAt.mul ((hFd g).pow m)
  have hpd : ∀ c, pd (h c) c = fun g => 2 * m * ⟪v c, L g⟫ ^ 2 * F g ^ (m - 1) + ‖v c‖ ^ 2 * F g ^ m :=
    fun c => by
      funext g
      unfold pd
      rw [(hhd c g).fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hFdir,
        nsmul_eq_mul]
      rw [hℓ, show ℓ c (Pi.single c 1) = ‖v c‖ ^ 2 by
        simp [ℓ, L, linL_single, real_inner_self_eq_norm_sq]]
      ring
  have pgF : PolyGrowth F := by
    rw [show F = fun g => ‖linL v g‖ ^ 2 from funext hFeq]; exact pg_sqnorm v
  have hcF : Continuous F := by fun_prop
  have hcont : ∀ c, Continuous (h c) := fun c => (ℓ c).continuous.mul (hcF.pow m)
  have pgh : ∀ c, PolyGrowth (h c) := fun c => (pg_inner v (v c)).mul (pgF.pow m)
  have pgpd : ∀ c, PolyGrowth (pd (h c) c) := fun c => by
    rw [hpd c]
    exact ((((pg_inner v (v c)).pow 2).const_mul (2 * m)).mul (pgF.pow (m - 1))).add
      ((pgF.pow m).const_mul _)
  have hCD : ∀ c, ContDiff ℝ 1 (h c) := fun c =>
    (ℓ c).contDiff.mul ((L.contDiff.inner ℝ L.contDiff).pow m)
  have hibp : ∀ c, ∫ g, g c * h c g ∂(gaussPi (N + 1)) = ∫ g, pd (h c) c g ∂(gaussPi (N + 1)) :=
    fun c => gaussian_ibp c (hCD c) (pgh c) (pgpd c)
  -- `F^{m+1} = Σ_c g_c h_c`
  have hsplit : ∀ g, (‖L g‖ ^ 2) ^ (m + 1) = ∑ c, g c * h c g := fun g => by
    have e0 : ⟪(∑ c, g c • v c), L g⟫ = ∑ c, g c * ⟪v c, L g⟫ := by
      rw [sum_inner]
      exact sum_congr rfl fun c _ => by rw [real_inner_smul_left]
    have e1 : F g = ∑ c, g c * ⟪v c, L g⟫ := by
      rw [← e0, ← linL_apply]
    rw [← hFeq, pow_succ']
    nth_rewrite 1 [e1]
    rw [sum_mul]
    exact sum_congr rfl fun c _ => by simp only [h, hℓ]; ring
  have hint1 : ∀ c, Integrable (fun g => g c * h c g) (gaussPi (N + 1)) := fun c =>
    ((pgh c).mul_coord c).integrable (by have := hcont c; fun_prop)
  have hcpd : ∀ c, Continuous (pd (h c) c) := fun c => by
    rw [hpd c]; have := L.continuous; fun_prop
  have hint2 : ∀ c, Integrable (pd (h c) c) (gaussPi (N + 1)) := fun c =>
    (pgpd c).integrable (hcpd c).aestronglyMeasurable
  have hintFm : Integrable (fun g => F g ^ m) (gaussPi (N + 1)) :=
    (pgF.pow m).integrable (hcF.pow m).aestronglyMeasurable
  -- the pointwise bound
  have hpt : ∀ g, ∑ c, pd (h c) c g ≤ (2 * m + 1) * Tv v * F g ^ m := fun g => by
    simp only [hpd]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have hcs : ∑ c, 2 * m * ⟪v c, L g⟫ ^ 2 ≤ 2 * m * (Tv v * F g) := by
      rw [← Finset.mul_sum, Tv, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => ?_) (by positivity)
      have := abs_real_inner_le_norm (v c) (L g)
      rw [hFeq]
      calc ⟪v c, L g⟫ ^ 2 = |⟪v c, L g⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (‖v c‖ * ‖L g‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = _ := by ring
    have hFm1 := pow_nonneg (hF0 g) (m - 1)
    have h1 := mul_le_mul_of_nonneg_right hcs hFm1
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp [Tv]
    · have e : F g * F g ^ (m - 1) = F g ^ m := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      have : 2 * (m : ℝ) * (Tv v * F g) * F g ^ (m - 1) = 2 * m * Tv v * F g ^ m := by
        rw [← e]; ring
      rw [this] at h1
      simp only [Tv] at h1 ⊢
      nlinarith
  calc ∫ g, (‖L g‖ ^ 2) ^ (m + 1) ∂(gaussPi (N + 1)) = ∑ c, ∫ g, pd (h c) c g ∂(gaussPi (N + 1)) := by
        simp_rw [hsplit]
        rw [integral_finsetSum _ fun c _ => hint1 c]
        exact sum_congr rfl fun c _ => hibp c
    _ = ∫ g, ∑ c, pd (h c) c g ∂(gaussPi (N + 1)) := (integral_finsetSum _ fun c _ => hint2 c).symm
    _ ≤ ∫ g, (2 * m + 1) * Tv v * F g ^ m ∂(gaussPi (N + 1)) :=
        integral_mono (integrable_finsetSum _ fun c _ => hint2 c) (hintFm.const_mul _) hpt
    _ = _ := by rw [integral_const_mul]; simp_rw [hFeq]

/-- **Even moments**: `E‖ψ‖^{2m} ≤ (2m−1)!! (Σ_c ‖v_c‖²)^m`. -/
theorem even_moment (v : Fin (N + 1) → E) : ∀ m : ℕ,
    ∫ g, (‖linL v g‖ ^ 2) ^ m ∂(gaussPi (N + 1)) ≤ dfr m * Tv v ^ m
  | 0 => by simp [dfr]
  | m + 1 => by
      have ih := even_moment v m
      refine (moment_step v m).trans ?_
      have hT := Tv_nonneg v
      calc (2 * (m : ℝ) + 1) * Tv v * ∫ g, (‖linL v g‖ ^ 2) ^ m ∂(gaussPi (N + 1)) ≤
            (2 * m + 1) * Tv v * (dfr m * Tv v ^ m) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = dfr (m + 1) * Tv v ^ (m + 1) := by simp only [dfr]; ring

end FrozenCGMT.Gauss

namespace FrozenCGMT.Frozen.Model

open FrozenCGMT.Frozen.Core FrozenCGMT.Frozen.Data

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (m : Model E N)

/-- `Z_s ≤ (1 + c₀/μ) + μ⁻¹ ‖ψ‖/√n` (`thm:blockdef`). -/
lemma Z_le_psi {nn c₀ : ℝ} (hn : 0 < nn) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nn) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (g : Fin (N + 1) → ℝ) :
    1 + ‖m.X (thS s g)‖ / Real.sqrt nn ≤ (1 + c₀ / m.μ) + 1 / m.μ * (‖linL m.nv g‖ / Real.sqrt nn) := by
  have hμ := m.hμ
  have hsq : 0 < Real.sqrt nn := Real.sqrt_pos.2 hn
  have hb : |Real.sqrt (1 - s)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]; linarith [hs.1]
  have hx := m.norm_X_le_psi (thS s g)
  simp only [thS, th] at hx
  have hy := norm_nonneg (linL m.nv g)
  have : ‖m.X (thS s g)‖ ≤ (‖linL m.nv g‖ + c₀ * Real.sqrt nn) / m.μ := by
    refine hx.trans (div_le_div_of_nonneg_right ?_ hμ.le)
    have := mul_le_mul_of_nonneg_right hb hy
    linarith
  have h2 : ‖m.X (thS s g)‖ / Real.sqrt nn ≤ (‖linL m.nv g‖ + c₀ * Real.sqrt nn) / m.μ / Real.sqrt nn :=
    div_le_div_of_nonneg_right this hsq.le
  have e : (‖linL m.nv g‖ + c₀ * Real.sqrt nn) / m.μ / Real.sqrt nn =
      c₀ / m.μ + 1 / m.μ * (‖linL m.nv g‖ / Real.sqrt nn) := by
    field_simp; ring
  linarith

/-- The a priori constant for the moment of order `2k`. -/
noncomputable def Mq (μ c₀ t₀ : ℝ) (k : ℕ) : ℝ :=
  2 ^ (2 * k - 1) * ((1 + c₀ / μ) ^ (2 * k) + dfr k * t₀ ^ k / μ ^ (2 * k))

lemma pg_Zpow (nn : ℝ) (s : ℝ) (k : ℕ) :
    PolyGrowth (fun g : Fin (N + 1) → ℝ => (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ k) := by
  have : PolyGrowth (fun z : E => (1 + ‖z‖ / Real.sqrt nn) ^ k) := by
    have h := ((polyGrowth_const (E := E) 1).add (polyGrowth_norm.const_mul (Real.sqrt nn)⁻¹)).pow k
    simpa [div_eq_inv_mul] using h
  exact m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) this

lemma continuous_Z (nn s : ℝ) : Continuous (fun g : Fin (N + 1) → ℝ => 1 + ‖m.X (thS s g)‖ / Real.sqrt nn) :=
  continuous_const.add ((m.contDiff_X.continuous.comp (continuous_th _ _)).norm.div_const _)

set_option maxHeartbeats 1000000 in
/-- **`lem:apriori`, even moments**: `E Z_s^{2k} ≤ M_q(k)` for every `k` and `s ∈ [0,1]`, if `‖∇f(0)‖ ≤ c₀√n` and
`Σ_c ‖n_c‖² ≤ t₀ n`. -/
theorem apriori_even {nn c₀ t₀ : ℝ} (hn : 0 < nn) (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nn)
    (ht₀ : 0 ≤ t₀) (hT : Tv m.nv ≤ t₀ * nn) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    ∫ g, (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ (2 * k) ∂(gaussPi (N + 1)) ≤ Mq m.μ c₀ t₀ k := by
  have hμ := m.hμ
  have hsq : 0 < Real.sqrt nn := Real.sqrt_pos.2 hn
  set A := 1 + c₀ / m.μ
  set B := 1 / m.μ
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hsq2 : ∀ y : ℝ, (y / Real.sqrt nn) ^ (2 * k) = (y ^ 2) ^ k / nn ^ k := fun y => by
    rw [div_pow, pow_mul, pow_mul, Real.sq_sqrt hn.le]
  have hpt : ∀ g : Fin (N + 1) → ℝ, (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ (2 * k) ≤
      2 ^ (2 * k - 1) * (A ^ (2 * k) + B ^ (2 * k) / nn ^ k * (‖linL m.nv g‖ ^ 2) ^ k) := fun g => by
    have h1 := m.Z_le_psi hn hf0 hs g
    have hz : 0 ≤ 1 + ‖m.X (thS s g)‖ / Real.sqrt nn := by positivity
    have hBy : 0 ≤ B * (‖linL m.nv g‖ / Real.sqrt nn) := by positivity
    calc (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ (2 * k) ≤ (A + B * (‖linL m.nv g‖ / Real.sqrt nn)) ^ (2 * k) :=
          pow_le_pow_left₀ hz h1 _
      _ ≤ 2 ^ (2 * k - 1) * (A ^ (2 * k) + (B * (‖linL m.nv g‖ / Real.sqrt nn)) ^ (2 * k)) :=
          add_pow_le hA hBy _
      _ = _ := by rw [mul_pow, hsq2]; ring
  have hint1 : Integrable (fun g => (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ (2 * k)) (gaussPi (N + 1)) :=
    (m.pg_Zpow nn s (2 * k)).integrable ((m.continuous_Z nn s).pow _).aestronglyMeasurable
  have hint2 : Integrable (fun g : Fin (N + 1) → ℝ => (‖linL m.nv g‖ ^ 2) ^ k) (gaussPi (N + 1)) :=
    ((pg_sqnorm m.nv).pow k).integrable (by have := (linL m.nv).continuous; fun_prop)
  have hE := even_moment m.nv k
  have hTk : Tv m.nv ^ k ≤ (t₀ * nn) ^ k := pow_le_pow_left₀ (Tv_nonneg _) hT k
  calc _ ≤ ∫ g, 2 ^ (2 * k - 1) * (A ^ (2 * k) + B ^ (2 * k) / nn ^ k * (‖linL m.nv g‖ ^ 2) ^ k)
          ∂(gaussPi (N + 1)) :=
        integral_mono hint1 (((integrable_const _).add (hint2.const_mul _)).const_mul _) hpt
    _ = 2 ^ (2 * k - 1) * (A ^ (2 * k) + B ^ (2 * k) / nn ^ k *
          ∫ g, (‖linL m.nv g‖ ^ 2) ^ k ∂(gaussPi (N + 1))) := by
        rw [integral_const_mul, integral_add (integrable_const _) (hint2.const_mul _), integral_const_mul]
        simp
    _ ≤ 2 ^ (2 * k - 1) * (A ^ (2 * k) + B ^ (2 * k) / nn ^ k * (dfr k * (t₀ * nn) ^ k)) := by
        gcongr
        exact hE.trans (mul_le_mul_of_nonneg_left hTk (dfr_pos k).le)
    _ = Mq m.μ c₀ t₀ k := by
        simp only [Mq, A, B]; field_simp
        have h1 : (1 / m.μ) ^ (2 * k) * m.μ ^ (2 * k) = 1 := by
          rw [← mul_pow, one_div, inv_mul_cancel₀ hμ.ne', one_pow]
        rw [mul_pow t₀]
        linear_combination (dfr k * t₀ ^ k * nn ^ k) * h1

/-- **`lem:apriori`** for every real `q ≥ 0`: `E Z_s^q ≤ M_q(⌈q/2⌉)`. -/
theorem apriori_q {nn c₀ t₀ : ℝ} (hn : 0 < nn) (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nn)
    (ht₀ : 0 ≤ t₀) (hT : Tv m.nv ≤ t₀ * nn) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) {q : ℝ} (hq : 0 ≤ q) :
    ∫ g, (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ q ∂(gaussPi (N + 1)) ≤ Mq m.μ c₀ t₀ ⌈q / 2⌉₊ := by
  set k := ⌈q / 2⌉₊
  have hqk : q ≤ ((2 * k : ℕ) : ℝ) := by
    have := Nat.le_ceil (q / 2); push_cast; linarith
  have hZ1 : ∀ g : Fin (N + 1) → ℝ, 1 ≤ 1 + ‖m.X (thS s g)‖ / Real.sqrt nn := fun g => by
    have : 0 ≤ ‖m.X (thS s g)‖ / Real.sqrt nn := by positivity
    linarith
  have hpt : ∀ g : Fin (N + 1) → ℝ, (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ q ≤
      (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ (2 * k) := fun g => by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (hZ1 g) hqk
  have hint2 : Integrable (fun g => (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ (2 * k)) (gaussPi (N + 1)) :=
    (m.pg_Zpow nn s (2 * k)).integrable ((m.continuous_Z nn s).pow _).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun g => (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ q) (gaussPi (N + 1)) :=
    ((m.continuous_Z nn s).rpow_const fun g => Or.inl (by linarith [hZ1 g])).aestronglyMeasurable
  have hint1 : Integrable (fun g => (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ q) (gaussPi (N + 1)) :=
    hint2.mono' hmeas (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hZ1 g]) _)]; exact hpt g)
  exact (integral_mono hint1 hint2 hpt).trans (m.apriori_even hn hc₀ hf0 ht₀ hT hs k)

/-- **`lem:apriori`**: `E‖x_s‖^q ≤ M_q n^{q/2}` for every real `q ≥ 0`. -/
theorem apriori_norm_q {nn c₀ t₀ : ℝ} (hn : 0 < nn) (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nn)
    (ht₀ : 0 ≤ t₀) (hT : Tv m.nv ≤ t₀ * nn) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) {q : ℝ} (hq : 0 ≤ q) :
    ∫ g, ‖m.X (thS s g)‖ ^ q ∂(gaussPi (N + 1)) ≤ Mq m.μ c₀ t₀ ⌈q / 2⌉₊ * nn ^ (q / 2) := by
  have hsq : 0 < Real.sqrt nn := Real.sqrt_pos.2 hn
  have hsqq : Real.sqrt nn ^ q = nn ^ (q / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le]; ring_nf
  have hpt : ∀ g : Fin (N + 1) → ℝ, ‖m.X (thS s g)‖ ^ q ≤
      nn ^ (q / 2) * (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ q := fun g => by
    have h1 : ‖m.X (thS s g)‖ ≤ Real.sqrt nn * (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) := by
      rw [mul_add, mul_div_cancel₀ _ hsq.ne']; linarith
    calc ‖m.X (thS s g)‖ ^ q ≤ (Real.sqrt nn * (1 + ‖m.X (thS s g)‖ / Real.sqrt nn)) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) h1 hq
      _ = _ := by rw [Real.mul_rpow hsq.le (by positivity), hsqq]
  have hZ1 : ∀ g : Fin (N + 1) → ℝ, 0 ≤ 1 + ‖m.X (thS s g)‖ / Real.sqrt nn := fun g => by positivity
  set k := ⌈q / 2⌉₊
  have hqk : q ≤ ((2 * k : ℕ) : ℝ) := by
    have := Nat.le_ceil (q / 2); push_cast; linarith
  have hint2 : Integrable (fun g => (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ (2 * k)) (gaussPi (N + 1)) :=
    (m.pg_Zpow nn s (2 * k)).integrable ((m.continuous_Z nn s).pow _).aestronglyMeasurable
  have hmeasZ : AEStronglyMeasurable (fun g => (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ q) (gaussPi (N + 1)) :=
    ((m.continuous_Z nn s).rpow_const fun g => Or.inr hq).aestronglyMeasurable
  have hintZ : Integrable (fun g => (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ q) (gaussPi (N + 1)) :=
    hint2.mono' hmeasZ (ae_of_all _ fun g => by
      have h1 : 1 ≤ 1 + ‖m.X (thS s g)‖ / Real.sqrt nn := by
        have : 0 ≤ ‖m.X (thS s g)‖ / Real.sqrt nn := by positivity
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hZ1 g) _), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1 hqk)
  have hmeas : AEStronglyMeasurable (fun g => ‖m.X (thS s g)‖ ^ q) (gaussPi (N + 1)) :=
    ((m.contDiff_X.continuous.comp (continuous_th _ _)).norm.rpow_const
      fun g => Or.inr hq).aestronglyMeasurable
  have hint1 : Integrable (fun g => ‖m.X (thS s g)‖ ^ q) (gaussPi (N + 1)) :=
    (hintZ.const_mul (nn ^ (q / 2))).mono' hmeas (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt g)
  calc _ ≤ ∫ g, nn ^ (q / 2) * (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ q ∂(gaussPi (N + 1)) :=
        integral_mono hint1 (hintZ.const_mul _) hpt
    _ = nn ^ (q / 2) * ∫ g, (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ q ∂(gaussPi (N + 1)) :=
        integral_const_mul _ _
    _ ≤ nn ^ (q / 2) * Mq m.μ c₀ t₀ k :=
        mul_le_mul_of_nonneg_left (m.apriori_q hn hc₀ hf0 ht₀ hT hs hq) (by positivity)
    _ = _ := mul_comm _ _

end FrozenCGMT.Frozen.Model
