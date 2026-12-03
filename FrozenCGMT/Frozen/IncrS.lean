/-
**Integrated `prop:O1` on `[0, s]`**: if `|E RHS(u)| ≤ K` on `(0,1)`, then `|E Φ(x_s) - E Φ(x_0)| ≤ K` for every
`s ∈ [0,1]`. `O1_increment` is the case `s = 1`.
-/
import FrozenCGMT.Frozen.Regs

open RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory

namespace FrozenCGMT.Frozen.Core

open Data

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (m : Core E N)

/-- **Integrated `prop:O1` on `[0, s₁]`.** -/
theorem O1_increment_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) (o : Obs E) {K : ℝ}
    (hK : ∀ s ∈ Set.Ioo (0:ℝ) 1, |∫ g, m.RHS o (thS s g) ∂(gaussPi (N + 1))| ≤ K) :
    |∫ g, o.Φ (m.X (thS s₁ g)) ∂(gaussPi (N + 1)) - ∫ g, o.Φ (m.X (thS 0 g)) ∂(gaussPi (N + 1))| ≤ K := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK (1 / 2) ⟨by norm_num, by norm_num⟩)
  rcases hs₁.1.eq_or_lt with h0 | h0
  · rw [← h0, sub_self, abs_zero]; exact hK0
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
    (fun s => ∫ g, m.RHS o (thS s g) ∂(gaussPi (N + 1))) h0 (hcont.mono (Set.Icc_subset_Icc_right hs₁.2))
    (fun s hs => m.prop_O1 o hs.1 (hs.2.trans_le hs₁.2))
  have h1 := hK c ⟨hc.1, hc.2.trans_le hs₁.2⟩
  rw [sub_zero, eq_div_iff h0.ne'] at hslope
  rw [← hslope, abs_mul, abs_of_pos h0]
  exact (mul_le_mul h1 hs₁.2 h0.le hK0).trans (by rw [mul_one])

end FrozenCGMT.Frozen.Core
