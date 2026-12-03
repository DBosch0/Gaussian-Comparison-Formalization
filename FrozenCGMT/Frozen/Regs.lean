/-
**`lem:regs`** (continuity at the endpoints) and the integrated form of `prop:O1` and `prop:V`.

`s ↦ E Φ(x_s)` and `s ↦ E V(s)` are continuous on `[0,1]`. With the derivative identities on `(0,1)`,
the mean value theorem gives `|E Φ(x_1) - E Φ(x_0)| ≤ sup_{(0,1)} |E RHS|`, and the same for `V`.
Here `x_1` is the original problem (`θ = (1, 0, g)`) and `x_0` is the decoupled row problem (`θ = (0, 1, g)`).
-/
import FrozenCGMT.Frozen.V

open RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Frozen.Core

open Data

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (m : Core E N)

lemma continuous_thS_g (g : Fin (N + 1) → ℝ) : Continuous (fun s => thS (N := N) s g) := by
  unfold thS th; fun_prop

/-- Continuity on `[0,1]` of `s ↦ E F(s, g, x_s)` for `F` continuous with growth
`|F s g x| ≤ C(1+‖g‖)^k(1+‖x‖)^k` uniformly for `s ∈ [0,1]`. -/
lemma continuousOn_E {F : ℝ → (Fin (N + 1) → ℝ) → E → ℝ}
    (hc : Continuous (fun p : ℝ × (Fin (N + 1) → ℝ) × E => F p.1 p.2.1 p.2.2))
    {C : ℝ} {k : ℕ} (hF : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ g x, |F s g x| ≤ C * (1 + ‖g‖) ^ k * (1 + ‖x‖) ^ k) :
    ContinuousOn (fun s => ∫ g, F s g (m.X (thS s g)) ∂(gaussPi (N + 1))) (Set.Icc 0 1) := by
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hF 0 ⟨le_rfl, zero_le_one⟩ 0 0); simpa using this
  obtain ⟨R, hRe⟩ : ∃ R, R = m.Rb := ⟨_, rfl⟩
  have hRn : ∀ g, 0 ≤ R g := hRe ▸ m.Rb_nonneg
  have hcont : ∀ g, Continuous (fun s => F s g (m.X (thS s g))) := fun g =>
    hc.comp (continuous_id.prodMk (continuous_const.prodMk
      (m.contDiff_X.continuous.comp (continuous_thS_g g))))
  refine continuousOn_of_dominated (bound := fun g => C * (1 + ‖g‖) ^ k * (1 + R g) ^ k)
    (fun s _ => ?_) (fun s hs => Filter.Eventually.of_forall fun g => ?_) ?_
    (Filter.Eventually.of_forall fun g => (hcont g).continuousOn)
  · exact (hc.comp (continuous_const.prodMk (continuous_id.prodMk (m.contDiff_X.continuous.comp
      (continuous_th _ _))))).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    have hX : ‖m.X (thS s g)‖ ≤ R g := hRe ▸ m.norm_X_le_Rb (norm_thS_le hs g)
    exact (hF s hs g _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (add_nonneg zero_le_one (norm_nonneg _)) (add_le_add le_rfl hX) k) (by positivity))
  · have pgR : PolyGrowth R := hRe ▸ m.pgRb
    have cR : Continuous R := hRe ▸ m.continuous_Rb
    exact (((((polyGrowth_const 1).add polyGrowth_norm).pow k).const_mul C).mul
      (((polyGrowth_const 1).add pgR).pow k)).integrable (by fun_prop)

/-- **Integrated `prop:O1`**: if `|E RHS(s)| ≤ K` on `(0,1)`, then `|E Φ(x_1) - E Φ(x_0)| ≤ K`. -/
theorem O1_increment (o : Obs E) {K : ℝ}
    (hK : ∀ s ∈ Set.Ioo (0:ℝ) 1, |∫ g, m.RHS o (thS s g) ∂(gaussPi (N + 1))| ≤ K) :
    |∫ g, o.Φ (m.X (thS 1 g)) ∂(gaussPi (N + 1)) - ∫ g, o.Φ (m.X (thS 0 g)) ∂(gaussPi (N + 1))| ≤ K := by
  have hΦc : Continuous o.Φ := continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt
  obtain ⟨C, k, hC⟩ := o.p0
  have hC0 : 0 ≤ C := by have := (abs_nonneg _).trans (hC 0); simpa using this
  have hcont := m.continuousOn_E (F := fun _ _ x => o.Φ x) (k := k) (hΦc.comp continuous_snd.snd)
    (fun _ _ g x => (hC x).trans (by
      have : 1 ≤ (1 + ‖g‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg g])
      calc C * (1 + ‖x‖) ^ k = C * 1 * (1 + ‖x‖) ^ k := by ring
        _ ≤ C * (1 + ‖g‖) ^ k * (1 + ‖x‖) ^ k := by gcongr))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun s => ∫ g, o.Φ (m.X (thS s g)) ∂(gaussPi (N + 1)))
    (fun s => ∫ g, m.RHS o (thS s g) ∂(gaussPi (N + 1))) zero_lt_one hcont
    (fun s hs => m.prop_O1 o hs.1 hs.2)
  rw [sub_zero, div_one] at hslope
  rw [← hslope]; exact hK c hc

/-- `s ↦ E V(s)` is continuous on `[0,1]` (`lem:regs`). -/
theorem continuousOn_EV {f : E → ℝ} (hf : ∀ z, HasFDerivAt f (innerSL ℝ (m.gf z)) z)
    (pf : PolyGrowth f) :
    ContinuousOn (fun s => ∫ g, m.Ω f (thS s g) (m.X (thS s g)) ∂(gaussPi (N + 1)))
      (Set.Icc 0 1) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun z => (hf z).continuousAt
  obtain ⟨Cf, mf, hCf⟩ := pf
  have hCf0 : 0 ≤ Cf := by have := (abs_nonneg _).trans (hCf 0); simpa using this
  set k := mf + 2
  set C := m.KM / 2 + m.Kn + Cf + ‖m.S0‖ / 2
  have hcΩ : Continuous (fun p : ℝ × (Fin (N + 1) → ℝ) × E => m.Ω f (thS p.1 p.2.1) p.2.2) := by
    simp only [Ω, thS, th]; fun_prop
  have hgrowth : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ g x,
      |m.Ω f (thS s g) x| ≤ C * (1 + ‖g‖) ^ k * (1 + ‖x‖) ^ k := by
    intro s hs g x
    have ha : |Real.sqrt s| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.mpr hs.2
    have hb : |Real.sqrt (1 - s)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.mpr (by linarith [hs.1])
    have hng := norm_nonneg g; have hnx := norm_nonneg x
    have G1 : 1 ≤ (1 + ‖g‖) ^ k := one_le_pow₀ (by linarith)
    have Gg : ‖g‖ ≤ (1 + ‖g‖) ^ k :=
      (by linarith : ‖g‖ ≤ 1 + ‖g‖).trans (le_self_pow₀ (by linarith) (by omega))
    have X1 : 1 ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (by linarith)
    have Xx : ‖x‖ ≤ (1 + ‖x‖) ^ k :=
      (by linarith : ‖x‖ ≤ 1 + ‖x‖).trans (le_self_pow₀ (by linarith) (by omega))
    have Xx2 : ‖x‖ * ‖x‖ ≤ (1 + ‖x‖) ^ k := by
      calc ‖x‖ * ‖x‖ ≤ (1 + ‖x‖) ^ 2 := by nlinarith
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    have Xf : (1 + ‖x‖) ^ mf ≤ (1 + ‖x‖) ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    simp only [Ω]
    have e1 : (thS s g).1 = Real.sqrt s := rfl; have e2 : (thS s g).2.1 = Real.sqrt (1 - s) := rfl
    have e3 : (thS s g).2.2 = g := rfl
    rw [e1, e2, e3]
    have t1 := m.abs_sumM_le (Real.sqrt s) g x
    have t2 := m.abs_sumn_le (Real.sqrt (1 - s)) g x
    have t3 : |Real.sqrt (1 - s) ^ 2 * (⟪m.S0 x, x⟫ / 2)| ≤ ‖m.S0‖ * (‖x‖ * ‖x‖) / 2 := by
      rw [abs_mul, abs_div, abs_two, abs_pow]
      have := (abs_real_inner_le_norm (m.S0 x) x).trans
        (mul_le_mul_of_nonneg_right (m.S0.le_opNorm x) hnx)
      have : |Real.sqrt (1 - s)| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.sqrt (1 - s))]
      calc _ ≤ 1 * (‖m.S0‖ * ‖x‖ * ‖x‖ / 2) := by gcongr
        _ = _ := by ring
    have := m.KM_nonneg; have := m.Kn_nonneg; have hS0 := norm_nonneg m.S0
    have P : 0 ≤ (1 + ‖g‖) ^ k * (1 + ‖x‖) ^ k := by positivity
    have b1 : |Real.sqrt s| * ‖g‖ * (m.KM * ‖x‖) * ‖x‖ / 2 ≤
        m.KM / 2 * ((1 + ‖g‖) ^ k * (1 + ‖x‖) ^ k) := by
      have : |Real.sqrt s| * ‖g‖ * (‖x‖ * ‖x‖) ≤ (1 + ‖g‖) ^ k * (1 + ‖x‖) ^ k :=
        mul_le_mul (by nlinarith [abs_nonneg (Real.sqrt s)]) Xx2 (by positivity) (by positivity)
      nlinarith
    have b2 : |Real.sqrt (1 - s)| * ‖g‖ * m.Kn * ‖x‖ ≤ m.Kn * ((1 + ‖g‖) ^ k * (1 + ‖x‖) ^ k) := by
      have : |Real.sqrt (1 - s)| * ‖g‖ * ‖x‖ ≤ (1 + ‖g‖) ^ k * (1 + ‖x‖) ^ k :=
        mul_le_mul (by nlinarith [abs_nonneg (Real.sqrt (1 - s))]) Xx (by positivity) (by positivity)
      nlinarith
    have b3 : |f x| ≤ Cf * ((1 + ‖g‖) ^ k * (1 + ‖x‖) ^ k) := by
      refine (hCf x).trans (mul_le_mul_of_nonneg_left ?_ hCf0)
      nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + ‖x‖) mf]
    have b4 : ‖m.S0‖ * (‖x‖ * ‖x‖) / 2 ≤ ‖m.S0‖ / 2 * ((1 + ‖g‖) ^ k * (1 + ‖x‖) ^ k) := by
      have : ‖x‖ * ‖x‖ ≤ (1 + ‖g‖) ^ k * (1 + ‖x‖) ^ k := by nlinarith
      nlinarith
    have := abs_add_le (∑ c, (Real.sqrt s * g c) * (⟪m.M c x, x⟫ / 2))
      (∑ c, (Real.sqrt (1 - s) * g c) * ⟪m.nv c, x⟫)
    have := abs_add_le ((∑ c, (Real.sqrt s * g c) * (⟪m.M c x, x⟫ / 2)) +
      ∑ c, (Real.sqrt (1 - s) * g c) * ⟪m.nv c, x⟫) (f x)
    have := abs_add_le ((∑ c, (Real.sqrt s * g c) * (⟪m.M c x, x⟫ / 2)) +
      (∑ c, (Real.sqrt (1 - s) * g c) * ⟪m.nv c, x⟫) + f x)
      (Real.sqrt (1 - s) ^ 2 * (⟪m.S0 x, x⟫ / 2))
    simp only [C]
    nlinarith
  exact m.continuousOn_E (F := fun s g x => m.Ω f (thS s g) x) hcΩ hgrowth

/-- **Integrated `prop:V`**: if `|E RHSV(s)| ≤ K` on `(0,1)`, then `|E V(1) - E V(0)| ≤ K`. -/
theorem V_increment {f : E → ℝ} (hf : ∀ z, HasFDerivAt f (innerSL ℝ (m.gf z)) z)
    (pf : PolyGrowth f) {K : ℝ}
    (hK : ∀ s ∈ Set.Ioo (0:ℝ) 1, |∫ g, m.RHSV (thS s g) ∂(gaussPi (N + 1))| ≤ K) :
    |∫ g, m.Ω f (thS 1 g) (m.X (thS 1 g)) ∂(gaussPi (N + 1)) -
      ∫ g, m.Ω f (thS 0 g) (m.X (thS 0 g)) ∂(gaussPi (N + 1))| ≤ K := by
  have hcont := m.continuousOn_EV hf pf
  obtain ⟨Cf, mf, hCf⟩ := pf
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun s => ∫ g, m.Ω f (thS s g) (m.X (thS s g)) ∂(gaussPi (N + 1)))
    (fun s => ∫ g, m.RHSV (thS s g) ∂(gaussPi (N + 1))) zero_lt_one hcont
    (fun s hs => m.prop_V hf ⟨Cf, mf, hCf⟩ hs.1 hs.2)
  rw [sub_zero, div_one] at hslope
  rw [← hslope]; exact hK c hc

end FrozenCGMT.Frozen.Core

namespace FrozenCGMT.Frozen.Model

open FrozenCGMT.Frozen.Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (m : Model E N)

/-- On `[0,1]`, `‖x_s‖ ≤ μ⁻¹(Σ‖n_c‖ ‖g‖ + ‖∇f(0)‖)`. -/
lemma norm_X_thS_le {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (g : Fin (N + 1) → ℝ) :
    ‖m.X (thS s g)‖ ≤ m.μ⁻¹ * (m.Kn * ‖g‖ + ‖m.gf 0‖) := by
  refine (m.norm_X_le _).trans ?_
  rw [← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ?_ m.hμ.le
  have hb1 : |Real.sqrt (1 - s)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.mpr (by linarith [hs.1])
  have := m.Kn_nonneg; have := norm_nonneg g
  simp only [thS, th]
  nlinarith [mul_le_mul_of_nonneg_right hb1 (mul_nonneg (norm_nonneg g) m.Kn_nonneg)]

end FrozenCGMT.Frozen.Model
