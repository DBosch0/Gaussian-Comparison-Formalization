/-
**The logistic loss `φ(u) = log(1 + e^{-u})` and the zero regulariser `r ≡ 0` satisfy `LossHyp`.**

* `logistic_lossHyp`: `LossHyp logistic (1 / 4) (1 / 4) (1 / 4)`.
* `zero_lossHyp`: `LossHyp (fun _ => 0) 0 0 0`.
-/
import FrozenCGMT.Convex.Conj

open Real

namespace FrozenCGMT.BENRow

/-- The logistic loss `φ(u) = log(1 + e^{-u})`. -/
noncomputable def logistic (u : ℝ) : ℝ := Real.log (1 + Real.exp (-u))

/-- Auxiliary sigmoid `σ(-u) = (1 + e^u)⁻¹`. -/
private noncomputable def sigm (u : ℝ) : ℝ := (1 + Real.exp u)⁻¹

private lemma one_add_exp_pos (u : ℝ) : 0 < 1 + Real.exp u := by positivity

private lemma sigm_pos (u : ℝ) : 0 < sigm u := inv_pos.2 (one_add_exp_pos u)

private lemma sigm_lt_one (u : ℝ) : sigm u < 1 := by
  unfold sigm
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos u]

private lemma hasDerivAt_sigm (u : ℝ) : HasDerivAt sigm (-sigm u * (1 - sigm u)) u := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp x) (Real.exp u) u :=
    (Real.hasDerivAt_exp u).const_add 1
  have h2 := h1.inv (one_add_exp_pos u).ne'
  refine h2.congr_deriv ?_
  unfold sigm
  have hne : 1 + Real.exp u ≠ 0 := (one_add_exp_pos u).ne'
  field_simp [hne]
  ring

private lemma hasDerivAt_logistic (u : ℝ) : HasDerivAt logistic (-sigm u) u := by
  have h0 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-u)) u := by
    have := ((hasDerivAt_neg u).exp).const_add 1
    exact this.congr_deriv (by ring)
  have hpos : 1 + Real.exp (-u) ≠ 0 := by positivity
  have h1 := h0.log hpos
  refine h1.congr_deriv ?_
  unfold sigm
  have hne1 : 1 + Real.exp u ≠ 0 := (one_add_exp_pos u).ne'
  have hne2 : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  rw [Real.exp_neg]
  field_simp [hne1, hne2]
  ring

private lemma logistic_d1 : iteratedDeriv 1 logistic = fun u => -sigm u := by
  rw [iteratedDeriv_one]
  exact funext fun u => (hasDerivAt_logistic u).deriv

private lemma logistic_d2 : iteratedDeriv 2 logistic = fun u => sigm u * (1 - sigm u) := by
  rw [iteratedDeriv_succ, logistic_d1]
  refine funext fun u => ((hasDerivAt_sigm u).neg.congr_deriv ?_).deriv
  ring

private lemma logistic_d3 :
    iteratedDeriv 3 logistic = fun u => -sigm u * (1 - sigm u) * (1 - 2 * sigm u) := by
  rw [iteratedDeriv_succ, logistic_d2]
  refine funext fun u => ?_
  have h1 := (hasDerivAt_sigm u).mul ((hasDerivAt_sigm u).const_sub 1)
  exact (h1.congr_deriv (by ring)).deriv

private lemma logistic_d4 :
    iteratedDeriv 4 logistic =
      fun u => sigm u * (1 - sigm u) * (1 - 6 * (sigm u * (1 - sigm u))) := by
  rw [iteratedDeriv_succ, logistic_d3]
  refine funext fun u => ?_
  have hs := hasDerivAt_sigm u
  have h1 : HasDerivAt (fun x => -sigm x * (1 - sigm x) * (1 - 2 * sigm x))
      (((-(-sigm u * (1 - sigm u))) * (1 - sigm u) + (-sigm u) * (-(-sigm u * (1 - sigm u)))) *
        (1 - 2 * sigm u) + (-sigm u * (1 - sigm u)) * (-(2 * (-sigm u * (1 - sigm u))))) u :=
    ((hs.neg.mul (hs.const_sub 1)).mul ((hs.const_mul 2).const_sub 1))
  exact (h1.congr_deriv (by ring)).deriv

/-- **The logistic loss `log(1 + e^{-u})` satisfies `LossHyp`** with `A = B₃ = B₄ = 1/4`. -/
theorem logistic_lossHyp : LossHyp logistic (1 / 4) (1 / 4) (1 / 4) where
  hc := by
    have hpos : ∀ x : ℝ, 1 + Real.exp (-x) ≠ 0 := fun x => by positivity
    exact (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).log hpos
  lo u := by
    rw [logistic_d2]
    have h0 := sigm_pos u
    have h1 := sigm_lt_one u
    nlinarith
  hi u := by
    rw [logistic_d2]
    nlinarith [sq_nonneg (sigm u - 1 / 2)]
  b3 u := by
    rw [logistic_d3]
    have h0 := sigm_pos u
    have h1 := sigm_lt_one u
    have ht0 : 0 ≤ sigm u * (1 - sigm u) := by nlinarith
    have ht1 : sigm u * (1 - sigm u) ≤ 1 / 4 := by nlinarith [sq_nonneg (sigm u - 1 / 2)]
    rw [abs_le]
    constructor <;> nlinarith
  b4 u := by
    rw [logistic_d4]
    have h0 := sigm_pos u
    have h1 := sigm_lt_one u
    set t := sigm u * (1 - sigm u)
    have ht0 : 0 ≤ t := by simp only [t]; nlinarith
    have ht1 : t ≤ 1 / 4 := by simp only [t]; nlinarith [sq_nonneg (sigm u - 1 / 2)]
    rw [abs_le]
    constructor <;> nlinarith

/-- **The zero regulariser `r ≡ 0` satisfies `LossHyp`** with `A = B₃ = B₄ = 0`. -/
theorem zero_lossHyp : LossHyp (fun _ : ℝ => (0 : ℝ)) 0 0 0 where
  hc := contDiff_const
  lo u := by simp
  hi u := by simp
  b3 u := by simp
  b4 u := by simp

end FrozenCGMT.BENRow
