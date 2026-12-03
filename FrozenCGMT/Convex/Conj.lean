/-
**The regularised loss and its conjugate** (the first step of the proof of `thm:convex`).

* `LossHyp l A B₃ B₄`: `l ∈ C⁴` is convex with `l'' ≤ A` and bounded third and fourth derivatives.
* `LossHyp.reg`: `l_δ(u) = l(u) + δu²/2` is strongly convex (`PsiHyp l_δ (1/δ) (A + δ) B₃ B₄`).
* `conj_psiHyp`: the Legendre conjugate of a function satisfying `PsiHyp φ a κ B₃ B₄` satisfies
  `PsiHyp ψ κ a (B₃a³) (B₄a⁴ + 3B₃²a⁵)`, and `φ'` is the inverse of `ψ'`. For `φ = l_δ` (`a = 1/δ`) these are the bounds
  `1/(A+δ) ≤ ψ_δ'' ≤ 1/δ`, `|ψ_δ'''| ≤ Cδ⁻³`, `|ψ_δ''''| ≤ Cδ⁻⁵` of the paper.
-/
import FrozenCGMT.BEN.CtInstances

open Set

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.BENRow

/-- A convex `C⁴` function with bounded second, third and fourth derivatives. -/
structure LossHyp (l : ℝ → ℝ) (A B₃ B₄ : ℝ) : Prop where
  hc : ContDiff ℝ 4 l
  lo : ∀ u, 0 ≤ iteratedDeriv 2 l u
  hi : ∀ u, iteratedDeriv 2 l u ≤ A
  b3 : ∀ u, |iteratedDeriv 3 l u| ≤ B₃
  b4 : ∀ u, |iteratedDeriv 4 l u| ≤ B₄

/-- `l_δ(u) = l(u) + δu²/2`. -/
noncomputable def regl (l : ℝ → ℝ) (δ : ℝ) (u : ℝ) : ℝ := l u + δ / 2 * u ^ 2

namespace LossHyp

variable {l : ℝ → ℝ} {A B₃ B₄ : ℝ} (H : LossHyp l A B₃ B₄)
include H

lemma hd (k : ℕ) (hk : k < 4) (u : ℝ) : HasDerivAt (iteratedDeriv k l) (iteratedDeriv (k + 1) l u) u := by
  rw [iteratedDeriv_succ]
  exact ((H.hc.differentiable_iteratedDeriv k (by exact_mod_cast hk)) u).hasDerivAt

lemma hA : 0 ≤ A := (H.lo 0).trans (H.hi 0)

lemma reg1 (δ : ℝ) : iteratedDeriv 1 (regl l δ) = fun u => iteratedDeriv 1 l u + δ * u := by
  rw [iteratedDeriv_one]
  funext u
  have h0 : HasDerivAt l (iteratedDeriv 1 l u) u := by simpa [iteratedDeriv_zero] using H.hd 0 (by norm_num) u
  have h1 := h0.add (((hasDerivAt_id u).pow 2).const_mul (δ / 2))
  refine HasDerivAt.deriv (h1.congr_deriv ?_)
  simp; ring

lemma reg2 (δ : ℝ) : iteratedDeriv 2 (regl l δ) = fun u => iteratedDeriv 2 l u + δ := by
  rw [iteratedDeriv_succ, H.reg1]
  funext u
  exact HasDerivAt.deriv (((H.hd 1 (by norm_num) u).add ((hasDerivAt_id u).const_mul δ)).congr_deriv (by simp))

lemma reg3 (δ : ℝ) : iteratedDeriv 3 (regl l δ) = iteratedDeriv 3 l := by
  rw [iteratedDeriv_succ, H.reg2]
  funext u
  exact HasDerivAt.deriv ((H.hd 2 (by norm_num) u).add_const δ)

lemma reg4 (δ : ℝ) : iteratedDeriv 4 (regl l δ) = iteratedDeriv 4 l := by
  rw [iteratedDeriv_succ, H.reg3, ← iteratedDeriv_succ]

/-- **`l_δ` is strongly convex.** -/
theorem reg {δ : ℝ} (hδ : 0 < δ) : PsiHyp (regl l δ) (1 / δ) (A + δ) B₃ B₄ where
  hc := H.hc.add (contDiff_const.mul (contDiff_id.pow 2))
  hA := one_div_pos.2 hδ
  lo u := by rw [H.reg2, one_div_one_div]; linarith [H.lo u]
  hi u := by rw [H.reg2]; linarith [H.hi u]
  b3 u := by rw [H.reg3]; exact H.b3 u
  b4 u := by rw [H.reg4]; exact H.b4 u

/-- `l'` is monotone and `A`-Lipschitz. -/
theorem ml : BENP.ML (iteratedDeriv 1 l) 0 A := by
  have hd : ∀ u, HasDerivAt (iteratedDeriv 1 l) (iteratedDeriv 2 l u) u := H.hd 1 (by norm_num)
  have hmono : Monotone (iteratedDeriv 1 l) :=
    monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt) fun u => by rw [(hd u).deriv]; exact H.lo u
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [zero_mul]
    rcases le_total a b with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hmono h)) (sub_nonpos.2 h)
    · exact mul_nonneg (sub_nonneg.2 (hmono h)) (sub_nonneg.2 h)
  · refine psi_lip hd (fun x => ?_) a b
    rw [abs_of_nonneg (H.lo x)]; exact H.hi x

theorem cd1 : ContDiff ℝ 1 (iteratedDeriv 1 l) := by
  have h : ContDiff ℝ 3 (iteratedDeriv 1 l) := by
    rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv' 3 1 H.hc
  exact h.of_le (by norm_num)

end LossHyp

/-! ### The conjugate -/

/-- **The Legendre conjugate of a strongly convex function.** -/
theorem conj_psiHyp {φ : ℝ → ℝ} {a κ B₃ B₄ : ℝ} (H : PsiHyp φ a κ B₃ B₄) :
    ∃ ψ : ℝ → ℝ, PsiHyp ψ κ a (B₃ * a ^ 3) (B₄ * a ^ 4 + 3 * B₃ ^ 2 * a ^ 5) ∧
      (∀ u, iteratedDeriv 1 ψ (iteratedDeriv 1 φ u) = u) ∧
      ∀ u v, u * v - φ u ≤ ψ v := by
  obtain ⟨g, hg⟩ := H.exists_lp
  have ha := H.hA
  have hlo : ∀ u, 0 < iteratedDeriv 2 φ u := fun u => (one_div_pos.2 ha).trans_le (H.lo u)
  -- the inverse of `φ'`
  have hgl : ∀ u, g (iteratedDeriv 1 φ u) = u := fun u => by
    have h := H.ml.mono (g (iteratedDeriv 1 φ u)) u
    rw [hg, sub_self, zero_mul] at h
    have h2 : (g (iteratedDeriv 1 φ u) - u) ^ 2 ≤ 0 := by
      by_contra hc
      exact absurd h (not_le.2 (mul_pos (one_div_pos.2 ha) (not_le.1 hc)))
    have := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
    linarith
  have d0 : ∀ v, HasDerivAt (conj φ g) (g v) v := hasDerivAt_conj H hg
  have e1 : iteratedDeriv 1 (conj φ g) = g := by
    rw [iteratedDeriv_one]; exact funext fun v => (d0 v).deriv
  -- derivatives of `g`
  have d1 : ∀ v, HasDerivAt g (iteratedDeriv 2 φ (g v))⁻¹ v := fun v =>
    HasDerivAt.of_local_left_inverse (H.lp_cont hg).continuousAt (H.hd 1 (by norm_num) (g v)) (hlo _).ne'
      (Filter.Eventually.of_forall hg)
  have e2 : iteratedDeriv 2 (conj φ g) = fun v => (iteratedDeriv 2 φ (g v))⁻¹ := by
    rw [iteratedDeriv_succ, e1]; exact funext fun v => (d1 v).deriv
  have d2 : ∀ v, HasDerivAt (fun v => (iteratedDeriv 2 φ (g v))⁻¹)
      (-(iteratedDeriv 3 φ (g v) * (iteratedDeriv 2 φ (g v))⁻¹ ^ 3)) v := fun v => by
    have h := ((H.hd 2 (by norm_num) (g v)).comp v (d1 v)).inv (hlo _).ne'
    refine h.congr_deriv ?_
    have := (hlo (g v)).ne'
    simp only [Function.comp]
    field_simp
  have e3 : iteratedDeriv 3 (conj φ g) = fun v => -(iteratedDeriv 3 φ (g v) * (iteratedDeriv 2 φ (g v))⁻¹ ^ 3) := by
    rw [iteratedDeriv_succ, e2]; exact funext fun v => (d2 v).deriv
  have d3 : ∀ v, HasDerivAt (fun v => -(iteratedDeriv 3 φ (g v) * (iteratedDeriv 2 φ (g v))⁻¹ ^ 3))
      (-(iteratedDeriv 4 φ (g v) * (iteratedDeriv 2 φ (g v))⁻¹ ^ 4) +
        3 * iteratedDeriv 3 φ (g v) ^ 2 * (iteratedDeriv 2 φ (g v))⁻¹ ^ 5) v := fun v => by
    have h := (((H.hd 3 (by norm_num) (g v)).comp v (d1 v)).mul ((d2 v).pow 3)).neg
    refine h.congr_deriv ?_
    simp only [Function.comp, Pi.pow_apply]
    push_cast
    ring
  have e4 : iteratedDeriv 4 (conj φ g) = fun v => -(iteratedDeriv 4 φ (g v) * (iteratedDeriv 2 φ (g v))⁻¹ ^ 4) +
        3 * iteratedDeriv 3 φ (g v) ^ 2 * (iteratedDeriv 2 φ (g v))⁻¹ ^ 5 := by
    rw [iteratedDeriv_succ, e3]; exact funext fun v => (d3 v).deriv
  -- regularity
  have c2 : ContDiff ℝ 2 (iteratedDeriv 2 φ) := by
    rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv' 2 2 H.hc
  have hstep : ∀ k : ℕ, k ≤ 2 → ContDiff ℝ k g → ContDiff ℝ (k + 1 : ℕ) g := fun k hk h => by
    have hd : deriv g = fun v => (iteratedDeriv 2 φ (g v))⁻¹ := funext fun v => (d1 v).deriv
    have := contDiff_succ_iff_deriv (𝕜 := ℝ) (n := (k : WithTop ℕ∞)) (f := g)
    push_cast
    refine this.2 ⟨fun v => (d1 v).differentiableAt, fun h' => by simp at h', ?_⟩
    rw [hd]
    exact ((c2.of_le (by exact_mod_cast hk)).comp h).inv fun v => (hlo _).ne'
  have g0 : ContDiff ℝ (0 : ℕ) g := by
    have := contDiff_zero (𝕜 := ℝ) |>.2 (H.lp_cont hg)
    exact_mod_cast this
  have g3 : ContDiff ℝ (3 : ℕ) g := hstep 2 le_rfl (hstep 1 (by norm_num) (hstep 0 (by norm_num) g0))
  have hc : ContDiff ℝ 4 (conj φ g) := by
    have := contDiff_succ_iff_deriv (𝕜 := ℝ) (n := ((3 : ℕ) : WithTop ℕ∞)) (f := conj φ g)
    have h4 : (4 : WithTop ℕ∞) = ((3 : ℕ) : WithTop ℕ∞) + 1 := by norm_num
    rw [h4]
    refine this.2 ⟨fun v => (d0 v).differentiableAt, fun h' => by simp at h', ?_⟩
    rw [show deriv (conj φ g) = g from funext fun v => (d0 v).deriv]
    exact g3
  -- bounds
  have hinv : ∀ v, (iteratedDeriv 2 φ (g v))⁻¹ ≤ a := fun v => by
    have := inv_anti₀ (one_div_pos.2 ha) (H.lo (g v))
    simpa using this
  have hinv0 : ∀ v, 0 ≤ (iteratedDeriv 2 φ (g v))⁻¹ := fun v => (inv_pos.2 (hlo _)).le
  have hB3 : 0 ≤ B₃ := (abs_nonneg _).trans (H.b3 0)
  have hB4 : 0 ≤ B₄ := (abs_nonneg _).trans (H.b4 0)
  refine ⟨conj φ g, ⟨hc, H.κ_pos, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩, fun u => ?_, fun u v => ?_⟩
  · rw [e2, one_div]; exact inv_anti₀ (hlo _) (H.hi _)
  · rw [e2]; exact hinv v
  · rw [e3, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg (hinv0 v) 3)]
    exact mul_le_mul (H.b3 _) (pow_le_pow_left₀ (hinv0 v) (hinv v) 3) (pow_nonneg (hinv0 v) 3) hB3
  · rw [e4]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, abs_mul, abs_of_nonneg (pow_nonneg (hinv0 v) 4)]
      exact mul_le_mul (H.b4 _) (pow_le_pow_left₀ (hinv0 v) (hinv v) 4) (pow_nonneg (hinv0 v) 4) hB4
    · have h3 : iteratedDeriv 3 φ (g v) ^ 2 ≤ B₃ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (H.b3 _) 2
      rw [abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (hinv0 v) 5))]
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (hinv0 v) (hinv v) 5) (pow_nonneg (hinv0 v) 5) (by positivity)
  · rw [e1, hgl]
  · have := conj_ge H hg v u
    rwa [mul_comm v u] at this

end FrozenCGMT.BENRow
