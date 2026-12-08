/-
**A Kolmogorov–Chentsov theorem on `[0, 𝒯]` for mean-square Lipschitz processes.**

If `X : [0, 𝒯] → Ω → ℝ` has measurable marginals and `E(X_s − X_t)² ≤ K²|s − t|²`, there is a random continuous
function `Z : Ω → C([0, 𝒯], ℝ)` with `Z(·)(t) = X_t` almost surely for every `t` (`exists_continuous_modification`).

Mathlib has the Kolmogorov condition (`Probability/Process/Kolmogorov`) but not the theorem, so it is proved here
in the case needed. The proof does not use chaining or Borel–Cantelli. Let `Z_n` be the interpolation of `X` on the
dyadic grid `t_k = k𝒯/2ⁿ` by normalised hat functions `w_k` (`wt`), which form a partition of unity with
`w_k(t) > 0 ⇒ |t − t_k| < 𝒯/2ⁿ`. Then `‖Z_n − Z_{n+1}‖_∞ ≤ √S_n`, where `S_n` sums `(X_{t_k} − X_{t'_l})²` over the
at most `7(2ⁿ + 1)` close pairs, so `E‖Z_n − Z_{n+1}‖_∞ ≤ 8K𝒯 2^{−n/2}`. Hence `Z_n − X_0` is Cauchy in
`L¹(P; C([0, 𝒯]))`, and its limit plus `X_0` is the modification. That it agrees with `X_t` uses
`E|Z_n(t) − X_t| ≤ K𝒯/2ⁿ`.
-/
import Mathlib

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrozenCGMT.KC

/-- `E|f| ≤ B` from `E f² ≤ B²`, on a probability space. -/
lemma integrable_abs_and_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hm : AEStronglyMeasurable f P) (hi : Integrable (fun ω => f ω ^ 2) P) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∫ ω, f ω ^ 2 ∂P ≤ B ^ 2) : Integrable (fun ω => |f ω|) P ∧ ∫ ω, |f ω| ∂P ≤ B := by
  have hI : Integrable (fun ω => |f ω|) P := by
    refine Integrable.mono' (hi.add (integrable_const 1)) hm.norm (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg (|f ω| - 1), sq_abs (f ω), sq_nonneg (f ω)]
  refine ⟨hI, le_of_forall_pos_lt_add fun ε hε => ?_⟩
  set c := B + ε
  have hc : 0 < c := by positivity
  have hpt : ∀ ω, |f ω| ≤ (f ω ^ 2 / c + c) / 2 := fun ω => by
    rw [div_add' _ _ _ hc.ne', div_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|f ω| - c), sq_abs (f ω)]
  calc ∫ ω, |f ω| ∂P ≤ ∫ ω, (f ω ^ 2 / c + c) / 2 ∂P :=
        integral_mono hI (((hi.div_const c).add (integrable_const c)).div_const 2) hpt
    _ = ((∫ ω, f ω ^ 2 ∂P) / c + c) / 2 := by
        rw [integral_div, integral_add (hi.div_const c) (integrable_const c), integral_div]; simp
    _ ≤ (B ^ 2 / c + c) / 2 := by gcongr
    _ < B + ε := by
        have : B ^ 2 / c ≤ B := by
          rw [div_le_iff₀ hc]; nlinarith
        simp only [c] at this ⊢; linarith

variable {𝒯 : ℝ}

/-! ### Dyadic hat functions -/

/-- The mesh `𝒯/2ⁿ`. -/
noncomputable def hh (𝒯 : ℝ) (n : ℕ) : ℝ := 𝒯 / 2 ^ n

/-- The dyadic points `k𝒯/2ⁿ`, `k = 0, …, 2ⁿ`. -/
noncomputable def pt (𝒯 : ℝ) (n : ℕ) (k : Fin (2 ^ n + 1)) : ℝ := 𝒯 * k / 2 ^ n

lemma hh_pos (h𝒯 : 0 < 𝒯) (n : ℕ) : 0 < hh 𝒯 n := by unfold hh; positivity

lemma pt_mem (h𝒯 : 0 < 𝒯) (n : ℕ) (k : Fin (2 ^ n + 1)) : pt 𝒯 n k ∈ Set.Icc 0 𝒯 := by
  refine ⟨by unfold pt; positivity, ?_⟩
  have : (k : ℝ) ≤ 2 ^ n := by
    have := Nat.lt_succ_iff.1 k.2; exact_mod_cast this
  unfold pt; rw [div_le_iff₀ (by positivity)]; nlinarith

/-- The hat function at `t_k`, of half-width `𝒯/2ⁿ`. -/
noncomputable def hat (𝒯 : ℝ) (n : ℕ) (k : Fin (2 ^ n + 1)) (t : ℝ) : ℝ :=
  max 0 (1 - |t - pt 𝒯 n k| / hh 𝒯 n)

lemma hat_nonneg (n : ℕ) (k : Fin (2 ^ n + 1)) (t : ℝ) : 0 ≤ hat 𝒯 n k t := le_max_left _ _

lemma continuous_hat (n : ℕ) (k : Fin (2 ^ n + 1)) : Continuous (hat 𝒯 n k) := by
  unfold hat; fun_prop

lemma hat_pos_iff (h𝒯 : 0 < 𝒯) (n : ℕ) (k : Fin (2 ^ n + 1)) (t : ℝ) :
    0 < hat 𝒯 n k t ↔ |t - pt 𝒯 n k| < hh 𝒯 n := by
  have hh0 := hh_pos h𝒯 n
  unfold hat
  rw [lt_max_iff, sub_pos, div_lt_one hh0]
  simp

lemma sum_hat_pos (h𝒯 : 0 < 𝒯) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 𝒯) : 0 < ∑ k, hat 𝒯 n k t := by
  have hh0 := hh_pos h𝒯 n
  have hx : 0 ≤ t / hh 𝒯 n := div_nonneg ht.1 hh0.le
  have hle : t / hh 𝒯 n ≤ 2 ^ n := by
    rw [div_le_iff₀ hh0, hh, mul_div_cancel₀ _ (by positivity)]; exact ht.2
  have hk : ⌊t / hh 𝒯 n⌋₊ < 2 ^ n + 1 := by
    have : ⌊t / hh 𝒯 n⌋₊ ≤ ⌊((2:ℝ) ^ n)⌋₊ := Nat.floor_le_floor hle
    rw [show ((2:ℝ) ^ n) = ((2 ^ n : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast] at this
    omega
  set k : Fin (2 ^ n + 1) := ⟨_, hk⟩
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun l _ => hat_nonneg n l t) (Finset.mem_univ k))
  rw [hat_pos_iff h𝒯]
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one (t / hh 𝒯 n)
  have e : pt 𝒯 n k = ⌊t / hh 𝒯 n⌋₊ * hh 𝒯 n := by simp [pt, hh, k]; ring
  rw [e, abs_lt]
  rw [le_div_iff₀ hh0] at h1
  rw [div_lt_iff₀ hh0] at h2
  constructor <;> nlinarith

/-- The normalised weights `w_k = hat_k / Σ_l hat_l`, a partition of unity on `[0, 𝒯]`. -/
noncomputable def wt (𝒯 : ℝ) (n : ℕ) (k : Fin (2 ^ n + 1)) (t : ℝ) : ℝ := hat 𝒯 n k t / ∑ l, hat 𝒯 n l t

lemma wt_nonneg (n : ℕ) (k : Fin (2 ^ n + 1)) (t : ℝ) : 0 ≤ wt 𝒯 n k t :=
  div_nonneg (hat_nonneg n k t) (Finset.sum_nonneg fun l _ => hat_nonneg n l t)

lemma sum_wt (h𝒯 : 0 < 𝒯) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 𝒯) : ∑ k, wt 𝒯 n k t = 1 := by
  unfold wt; rw [← Finset.sum_div, div_self (sum_hat_pos h𝒯 n ht).ne']

lemma wt_le_one (h𝒯 : 0 < 𝒯) (n : ℕ) (k : Fin (2 ^ n + 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 𝒯) : wt 𝒯 n k t ≤ 1 :=
  (sum_wt h𝒯 n ht) ▸ Finset.single_le_sum (fun l _ => wt_nonneg n l t) (Finset.mem_univ k)

lemma close_of_wt_pos (h𝒯 : 0 < 𝒯) (n : ℕ) (k : Fin (2 ^ n + 1)) {t : ℝ} (h : 0 < wt 𝒯 n k t) :
    |t - pt 𝒯 n k| < hh 𝒯 n := by
  rw [← hat_pos_iff h𝒯]
  rcases (hat_nonneg (𝒯 := 𝒯) n k t).eq_or_lt with h0 | h0
  · simp [wt, ← h0] at h
  · exact h0

/-- `w_k` as a continuous function on `[0, 𝒯]`. -/
noncomputable def φ (h𝒯 : 0 < 𝒯) (n : ℕ) (k : Fin (2 ^ n + 1)) : C(Set.Icc (0:ℝ) 𝒯, ℝ) :=
  ⟨fun t => wt 𝒯 n k t, by
    refine ((continuous_hat n k).comp continuous_subtypeVal).div
      (continuous_finsetSum _ fun l _ => (continuous_hat n l).comp continuous_subtypeVal)
      fun t => (sum_hat_pos h𝒯 n t.2).ne'⟩

/-- The interpolation `Σ_k x_k w_k`. -/
noncomputable def interp (h𝒯 : 0 < 𝒯) (n : ℕ) (x : Fin (2 ^ n + 1) → ℝ) : C(Set.Icc (0:ℝ) 𝒯, ℝ) :=
  ∑ k, x k • φ h𝒯 n k

lemma interp_apply (h𝒯 : 0 < 𝒯) (n : ℕ) (x : Fin (2 ^ n + 1) → ℝ) (t : Set.Icc (0:ℝ) 𝒯) :
    interp h𝒯 n x t = ∑ k, x k * wt 𝒯 n k t := by
  simp [interp, φ, ContinuousMap.coe_sum]; rfl

/-- The interpolation at `t` is within `Σ_k w_k |x_k − c|` of any `c`. -/
lemma abs_interp_sub_le (h𝒯 : 0 < 𝒯) (n : ℕ) (x : Fin (2 ^ n + 1) → ℝ) (t : Set.Icc (0:ℝ) 𝒯) (c : ℝ) :
    |interp h𝒯 n x t - c| ≤ ∑ k, wt 𝒯 n k t * |x k - c| := by
  have e : interp h𝒯 n x t - c = ∑ k, wt 𝒯 n k t * (x k - c) := by
    rw [interp_apply]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_wt h𝒯 n t.2, one_mul]
    simp only [mul_comm]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [abs_mul, abs_of_nonneg (wt_nonneg n k t)]

lemma norm_interp_le (h𝒯 : 0 < 𝒯) (n : ℕ) (x : Fin (2 ^ n + 1) → ℝ) : ‖interp h𝒯 n x‖ ≤ ∑ k, |x k| := by
  refine (ContinuousMap.norm_le _ (Finset.sum_nonneg fun k _ => abs_nonneg _)).2 fun t => ?_
  have := abs_interp_sub_le h𝒯 n x t 0
  simp only [sub_zero] at this
  rw [Real.norm_eq_abs]
  refine this.trans (Finset.sum_le_sum fun k _ => ?_)
  exact mul_le_of_le_one_left (abs_nonneg _) (wt_le_one h𝒯 n k t.2)

/-- Grid points of levels `n` and `n + 1` that can both carry weight at one time. -/
def Close (𝒯 : ℝ) (n : ℕ) (k : Fin (2 ^ n + 1)) (l : Fin (2 ^ (n + 1) + 1)) : Prop :=
  |pt 𝒯 n k - pt 𝒯 (n + 1) l| < 2 * hh 𝒯 n

noncomputable instance (n : ℕ) (k : Fin (2 ^ n + 1)) (l : Fin (2 ^ (n + 1) + 1)) : Decidable (Close 𝒯 n k l) :=
  Classical.dec _

/-- **Consecutive interpolations**: if `|x_k − y_l| ≤ V` for all close pairs, `‖Z_n − Z_{n+1}‖ ≤ V`. -/
lemma norm_interp_sub_le (h𝒯 : 0 < 𝒯) (n : ℕ) (x : Fin (2 ^ n + 1) → ℝ) (y : Fin (2 ^ (n + 1) + 1) → ℝ)
    {V : ℝ} (hV0 : 0 ≤ V) (hV : ∀ k l, Close 𝒯 n k l → |x k - y l| ≤ V) :
    ‖interp h𝒯 n x - interp h𝒯 (n + 1) y‖ ≤ V := by
  refine (ContinuousMap.norm_le _ hV0).2 fun t => ?_
  rw [Real.norm_eq_abs, ContinuousMap.sub_apply, interp_apply, interp_apply]
  set w := fun k => wt 𝒯 n k t
  set w' := fun l => wt 𝒯 (n + 1) l t
  have hw : ∑ k, w k = 1 := sum_wt h𝒯 n t.2
  have hw' : ∑ l, w' l = 1 := sum_wt h𝒯 (n + 1) t.2
  have a1 : ∑ k, ∑ l, w k * w' l * x k = ∑ k, x k * w k := Finset.sum_congr rfl fun k _ => by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hw', mul_one, mul_comm]
  have a2 : ∑ k, ∑ l, w k * w' l * y l = ∑ l, y l * w' l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, hw, one_mul, mul_comm]
  have e : ∑ k, x k * w k - ∑ l, y l * w' l = ∑ k, ∑ l, w k * w' l * (x k - y l) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; rw [a1, a2]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |∑ l, w k * w' l * (x k - y l)| ≤ ∑ k, ∑ l, w k * w' l * V := by
        refine Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun l _ => ?_)
        have hk := wt_nonneg (𝒯 := 𝒯) n k t
        have hl := wt_nonneg (𝒯 := 𝒯) (n + 1) l t
        rw [abs_mul, abs_of_nonneg (mul_nonneg hk hl)]
        rcases hk.eq_or_lt with h0 | h0
        · simp [w, ← h0]
        rcases hl.eq_or_lt with h1 | h1
        · simp [w', ← h1]
        refine mul_le_mul_of_nonneg_left (hV k l ?_) (mul_nonneg hk hl)
        have a1 := close_of_wt_pos h𝒯 n k h0
        have a2 := close_of_wt_pos h𝒯 (n + 1) l h1
        have : hh 𝒯 (n + 1) = hh 𝒯 n / 2 := by simp [hh, pow_succ]; ring
        unfold Close
        calc |pt 𝒯 n k - pt 𝒯 (n + 1) l| ≤ |(t:ℝ) - pt 𝒯 n k| + |(t:ℝ) - pt 𝒯 (n + 1) l| := by
              rw [← abs_sub_comm (pt 𝒯 n k)]
              exact abs_sub_le _ _ _
          _ < 2 * hh 𝒯 n := by linarith [hh_pos h𝒯 n]
    _ = V := by
        rw [Finset.sum_congr rfl fun k _ => (show ∑ l, w k * w' l * V = w k * V by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hw', mul_one]), ← Finset.sum_mul, hw, one_mul]

/-- At most seven grid points of level `n + 1` are close to a given point of level `n`. -/
lemma card_close_le (h𝒯 : 0 < 𝒯) (n : ℕ) (k : Fin (2 ^ n + 1)) :
    (Finset.univ.filter (Close 𝒯 n k)).card ≤ 7 := by
  have hI : (Finset.Ioo (2 * (k : ℤ) - 4) (2 * k + 4)).card = 7 := by
    rw [Int.card_Ioo]; ring_nf; rfl
  rw [← hI]
  refine Finset.card_le_card_of_injOn (fun l => ((l : ℕ) : ℤ)) (fun l hl => ?_)
    (fun a _ b _ h => Fin.ext (by simp only at h; exact_mod_cast h))
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hl
  simp only [Finset.coe_Ioo, Set.mem_Ioo]
  unfold Close pt hh at hl
  have e : 𝒯 * (k : ℝ) / 2 ^ n - 𝒯 * (l : ℝ) / 2 ^ (n + 1) = 𝒯 / 2 ^ (n + 1) * (2 * k - l) := by
    rw [pow_succ (2:ℝ) n]; field_simp
  have e2 : 2 * (𝒯 / 2 ^ n) = 𝒯 / 2 ^ (n + 1) * 4 := by rw [pow_succ (2:ℝ) n]; field_simp; ring
  rw [e, e2, abs_mul, abs_of_pos (by positivity)] at hl
  have h4 := lt_of_mul_lt_mul_left hl (by positivity)
  have h5 : |((2 * (k : ℤ) - (l : ℤ) : ℤ) : ℝ)| < 4 := by push_cast; exact h4
  have h6 : |(2 * (k : ℤ) - (l : ℤ))| < 4 := by exact_mod_cast h5
  rw [abs_lt] at h6
  constructor <;> linarith

/-! ### The modification -/

lemma geom_bound {K 𝒯 : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    (2 ^ n + 1) * (28 * K ^ 2 * 𝒯 ^ 2) / 4 ^ n ≤ (8 * (K + 1) * 𝒯) ^ 2 * (1 / 2) ^ n := by
  have h4 : (4:ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have e : (1 / 2 : ℝ) ^ n * 4 ^ n = 2 ^ n := by rw [h4, ← mul_assoc, ← mul_pow]; norm_num
  rw [div_le_iff₀ (by positivity), mul_assoc ((8 * (K + 1) * 𝒯) ^ 2), e]
  have h1 : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hab : K ^ 2 * 𝒯 ^ 2 ≤ (K + 1) ^ 2 * 𝒯 ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK (by linarith) 2) (sq_nonneg 𝒯)
  have ha : 0 ≤ K ^ 2 * 𝒯 ^ 2 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 h1) ha, mul_nonneg (by linarith : (0:ℝ) ≤ 2 ^ n) (sub_nonneg.2 hab)]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The grid point `t_k` of level `n`, as a point of `[0, 𝒯]`. -/
noncomputable def gp (h𝒯 : 0 < 𝒯) (n : ℕ) (k : Fin (2 ^ n + 1)) : Set.Icc (0:ℝ) 𝒯 := ⟨pt 𝒯 n k, pt_mem h𝒯 n k⟩

/-- The sum of squared increments over the close pairs of levels `n`, `n + 1`. -/
noncomputable def Sq (h𝒯 : 0 < 𝒯) (X : Set.Icc (0:ℝ) 𝒯 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k, ∑ l, if Close 𝒯 n k l then (X (gp h𝒯 n k) ω - X (gp h𝒯 (n + 1) l) ω) ^ 2 else 0

lemma Sq_nonneg (h𝒯 : 0 < 𝒯) (X : Set.Icc (0:ℝ) 𝒯 → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ Sq h𝒯 X n ω :=
  Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => by split_ifs <;> positivity

lemma sq_le_Sq (h𝒯 : 0 < 𝒯) (X : Set.Icc (0:ℝ) 𝒯 → Ω → ℝ) (n : ℕ) (ω : Ω) {k l} (hc : Close 𝒯 n k l) :
    (X (gp h𝒯 n k) ω - X (gp h𝒯 (n + 1) l) ω) ^ 2 ≤ Sq h𝒯 X n ω := by
  have h1 : (X (gp h𝒯 n k) ω - X (gp h𝒯 (n + 1) l) ω) ^ 2 ≤
      ∑ l', if Close 𝒯 n k l' then (X (gp h𝒯 n k) ω - X (gp h𝒯 (n + 1) l') ω) ^ 2 else 0 := by
    refine le_of_eq_of_le (by simp [hc]) (Finset.single_le_sum (f := fun l' =>
      if Close 𝒯 n k l' then (X (gp h𝒯 n k) ω - X (gp h𝒯 (n + 1) l') ω) ^ 2 else 0)
      (fun l' _ => by split_ifs <;> positivity) (Finset.mem_univ l))
  exact h1.trans (Finset.single_le_sum (f := fun k' => ∑ l', if Close 𝒯 n k' l' then
    (X (gp h𝒯 n k') ω - X (gp h𝒯 (n + 1) l') ω) ^ 2 else 0)
    (fun k' _ => Finset.sum_nonneg fun l' _ => by split_ifs <;> positivity) (Finset.mem_univ k))

section Proc

variable (h𝒯 : 0 < 𝒯) (X : Set.Icc (0:ℝ) 𝒯 → Ω → ℝ) {K : ℝ} (hK : 0 ≤ K)
  (hI : ∀ s t, Integrable (fun ω => (X s ω - X t ω) ^ 2) P ∧
    ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ (K * |(s : ℝ) - t|) ^ 2)
include hI

lemma integrable_ite (n : ℕ) (k : Fin (2 ^ n + 1)) (l : Fin (2 ^ (n + 1) + 1)) :
    Integrable (fun ω => if Close 𝒯 n k l then (X (gp h𝒯 n k) ω - X (gp h𝒯 (n + 1) l) ω) ^ 2 else 0) P := by
  split_ifs
  · exact (hI _ _).1
  · exact integrable_const 0

lemma integrable_Sq (n : ℕ) : Integrable (Sq h𝒯 X n) P :=
  integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => integrable_ite h𝒯 X hI n k l

include hK in
lemma integral_Sq_le (n : ℕ) : ∫ ω, Sq h𝒯 X n ω ∂P ≤ (8 * (K + 1) * 𝒯) ^ 2 * (1 / 2) ^ n := by
  have hh2 : ∀ k l, Close 𝒯 n k l →
      ∫ ω, (X (gp h𝒯 n k) ω - X (gp h𝒯 (n + 1) l) ω) ^ 2 ∂P ≤ (K * (2 * hh 𝒯 n)) ^ 2 :=
    fun k l hc => (hI _ _).2.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hc.le hK) 2)
  unfold Sq
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => integrable_ite h𝒯 X hI n k l]
  calc ∑ k, ∫ ω, ∑ l, (if Close 𝒯 n k l then (X (gp h𝒯 n k) ω - X (gp h𝒯 (n + 1) l) ω) ^ 2 else 0) ∂P
        ≤ ∑ k : Fin (2 ^ n + 1), ∑ l, if Close 𝒯 n k l then (K * (2 * hh 𝒯 n)) ^ 2 else 0 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [integral_finsetSum _ fun l _ => integrable_ite h𝒯 X hI n k l]
          refine Finset.sum_le_sum fun l _ => ?_
          split_ifs with hc
          · exact hh2 k l hc
          · simp
    _ ≤ ∑ k : Fin (2 ^ n + 1), 7 * (K * (2 * hh 𝒯 n)) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast card_close_le h𝒯 n k
    _ = (2 ^ n + 1) * (28 * K ^ 2 * 𝒯 ^ 2) / 4 ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hh]
          push_cast
          rw [show (4:ℝ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          field_simp; ring
    _ ≤ _ := geom_bound hK n

include hK in
lemma integral_sqrt_Sq_le (n : ℕ) :
    ∫ ω, √(Sq h𝒯 X n ω) ∂P ≤ 8 * (K + 1) * 𝒯 * (√2)⁻¹ ^ n := by
  have hsq : ∀ ω, (√(Sq h𝒯 X n ω)) ^ 2 = Sq h𝒯 X n ω := fun ω => Real.sq_sqrt (Sq_nonneg h𝒯 X n ω)
  have hr2 : ((√2)⁻¹ ^ n) ^ 2 = (1 / 2) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have h := integrable_abs_and_le (P := P) (f := fun ω => √(Sq h𝒯 X n ω))
    (Real.continuous_sqrt.comp_aestronglyMeasurable (integrable_Sq h𝒯 X hI n).aestronglyMeasurable) (by simp only [hsq]; exact integrable_Sq h𝒯 X hI n)
    (B := 8 * (K + 1) * 𝒯 * (√2)⁻¹ ^ n) (by positivity)
    (by simp only [hsq]; rw [mul_pow, hr2]; exact integral_Sq_le h𝒯 X hK hI n)
  simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using h.2

end Proc

/-- **Kolmogorov–Chentsov**, for a mean-square Lipschitz process on `[0, 𝒯]`: there is a random continuous
function `Z` with `Z(·)(t) = X_t` almost surely, for every `t`. -/
theorem exists_continuous_modification (h𝒯 : 0 < 𝒯) (X : Set.Icc (0:ℝ) 𝒯 → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    {K : ℝ} (hK : 0 ≤ K)
    (hI : ∀ s t, Integrable (fun ω => (X s ω - X t ω) ^ 2) P ∧
      ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ (K * |(s : ℝ) - t|) ^ 2) :
    ∃ Z : Ω → C(Set.Icc (0:ℝ) 𝒯, ℝ), AEStronglyMeasurable Z P ∧ ∀ t, (fun ω => Z ω t) =ᵐ[P] X t := by
  let t0 : Set.Icc (0:ℝ) 𝒯 := ⟨0, le_refl _, h𝒯.le⟩
  have hab : ∀ s t, Integrable (fun ω => |X s ω - X t ω|) P ∧ ∫ ω, |X s ω - X t ω| ∂P ≤ K * |(s : ℝ) - t| :=
    fun s t => integrable_abs_and_le (f := fun ω => X s ω - X t ω)
      ((hX s).sub (hX t)).aestronglyMeasurable (hI s t).1 (by positivity) (hI s t).2
  -- the centred interpolations
  let D : ℕ → Ω → C(Set.Icc (0:ℝ) 𝒯, ℝ) := fun n ω => interp h𝒯 n fun k => X (gp h𝒯 n k) ω - X t0 ω
  have hDm : ∀ n, AEStronglyMeasurable (D n) P := fun n => by
    simp only [D, interp]
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    exact (((hX _).sub (hX t0)).aestronglyMeasurable).smul_const _
  have hDi : ∀ n, Integrable (D n) P := fun n =>
    Integrable.mono' (integrable_finsetSum _ fun k _ => (hab (gp h𝒯 n k) t0).1) (hDm n)
      (ae_of_all _ fun ω => norm_interp_le h𝒯 n _)
  let F : ℕ → Ω →₁[P] C(Set.Icc (0:ℝ) 𝒯, ℝ) := fun n => (hDi n).toL1 (D n)
  have hr0 : (0:ℝ) ≤ (√2)⁻¹ := by positivity
  have hr1 : (√2)⁻¹ < 1 := by
    rw [inv_lt_one₀ (by positivity), Real.lt_sqrt (by norm_num)]; norm_num
  have hdist : ∀ n, dist (F n) (F (n + 1)) ≤ 8 * (K + 1) * 𝒯 * (√2)⁻¹ ^ n := by
    intro n
    have hsi : Integrable (fun ω => √(Sq h𝒯 X n ω)) P := by
      refine Integrable.mono' ((integrable_Sq h𝒯 X hI n).add (integrable_const 1))
        (Real.continuous_sqrt.comp_aestronglyMeasurable (integrable_Sq h𝒯 X hI n).aestronglyMeasurable)
        (ae_of_all _ fun ω => ?_)
      have h0 := Sq_nonneg h𝒯 X n ω
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
      nlinarith [Real.sq_sqrt h0, sq_nonneg (√(Sq h𝒯 X n ω) - 1)]
    rw [dist_eq_norm]
    rw [← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
    refine le_trans (integral_mono ((hDi n).sub (hDi (n + 1))).norm hsi fun ω => ?_)
      (integral_sqrt_Sq_le h𝒯 X hK hI n)
    simp only [Pi.sub_apply, D]
    refine norm_interp_sub_le h𝒯 n _ _ (Real.sqrt_nonneg _) fun k l hc => ?_
    rw [show X (gp h𝒯 n k) ω - X t0 ω - (X (gp h𝒯 (n + 1) l) ω - X t0 ω) =
      X (gp h𝒯 n k) ω - X (gp h𝒯 (n + 1) l) ω by ring]
    exact Real.abs_le_sqrt (sq_le_Sq h𝒯 X n ω hc)
  have hcs : CauchySeq F := cauchySeq_of_summable_dist
    (Summable.of_nonneg_of_le (fun n => dist_nonneg) hdist
      ((summable_geometric_of_lt_one hr0 hr1).mul_left _))
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  -- the modification
  refine ⟨fun ω => L ω + X t0 ω • (1 : C(Set.Icc (0:ℝ) 𝒯, ℝ)), (Lp.aestronglyMeasurable L).add
    ((hX t0).aestronglyMeasurable.smul_const _), fun t => ?_⟩
  have hnorm : Tendsto (fun n => ‖L - F n‖) atTop (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hL)
    simpa [norm_sub_rev] using this
  have hh0 : Tendsto (fun n => K * hh 𝒯 n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)).const_mul
      (K * 𝒯)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    simp [hh, div_eq_mul_inv]; ring
  let f : Ω → ℝ := fun ω => |L ω t + X t0 ω - X t ω|
  have hbound : ∀ n, ∀ᵐ ω ∂P, f ω ≤ ‖L ω - D n ω‖ + ∑ k, wt 𝒯 n k t * |X (gp h𝒯 n k) ω - X t ω| := by
    intro n
    filter_upwards with ω
    have h1 : |L ω t - D n ω t| ≤ ‖L ω - D n ω‖ := by
      rw [← Real.norm_eq_abs, ← ContinuousMap.sub_apply]; exact ContinuousMap.norm_coe_le_norm _ t
    have h2 : |D n ω t + X t0 ω - X t ω| ≤ ∑ k, wt 𝒯 n k t * |X (gp h𝒯 n k) ω - X t ω| := by
      have := abs_interp_sub_le h𝒯 n (fun k => X (gp h𝒯 n k) ω - X t0 ω) t (X t ω - X t0 ω)
      simp only [D]
      rw [show interp h𝒯 n (fun k => X (gp h𝒯 n k) ω - X t0 ω) t + X t0 ω - X t ω =
        interp h𝒯 n (fun k => X (gp h𝒯 n k) ω - X t0 ω) t - (X t ω - X t0 ω) by ring]
      refine this.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
      congr 2; ring
    calc f ω = |(L ω t - D n ω t) + (D n ω t + X t0 ω - X t ω)| := by simp only [f]; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hgi : ∀ n, Integrable (fun ω => ‖L ω - D n ω‖ + ∑ k, wt 𝒯 n k t * |X (gp h𝒯 n k) ω - X t ω|) P :=
    fun n => ((L1.integrable_coeFn L).sub (hDi n)).norm.add
      (integrable_finsetSum _ fun k _ => (hab _ _).1.const_mul _)
  have hfm : AEStronglyMeasurable f P :=
    ((((continuous_eval_const t).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable L)).add (hX t0).aestronglyMeasurable).sub (hX t).aestronglyMeasurable).norm
  have hfi : Integrable f P := Integrable.mono' (hgi 0) hfm
    ((hbound 0).mono fun ω h => by rw [Real.norm_eq_abs, abs_abs]; exact h)
  have hint : ∀ n, ∫ ω, f ω ∂P ≤ ‖L - F n‖ + K * hh 𝒯 n := by
    intro n
    refine (integral_mono_ae hfi (hgi n) (hbound n)).trans ?_
    rw [integral_add (f := fun ω => ‖L ω - D n ω‖) ((L1.integrable_coeFn L).sub (hDi n)).norm
      (integrable_finsetSum _ fun k _ => (hab _ _).1.const_mul _)]
    gcongr
    · rw [L1.norm_eq_integral_norm]
      refine le_of_eq (integral_congr_ae ?_)
      filter_upwards [Lp.coeFn_sub L (F n), (hDi n).coeFn_toL1] with ω h1 h2
      rw [h1, Pi.sub_apply, h2]
    · rw [integral_finsetSum _ fun k _ => (hab _ _).1.const_mul _]
      calc ∑ k, ∫ ω, wt 𝒯 n k t * |X (gp h𝒯 n k) ω - X t ω| ∂P ≤ ∑ k, wt 𝒯 n k t * (K * hh 𝒯 n) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [integral_const_mul]
            have hk := wt_nonneg (𝒯 := 𝒯) n k t
            rcases hk.eq_or_lt with h0 | h0
            · simp [← h0]
            refine mul_le_mul_of_nonneg_left ((hab _ _).2.trans
              (mul_le_mul_of_nonneg_left ?_ hK)) hk
            rw [abs_sub_comm]; exact (close_of_wt_pos h𝒯 n k h0).le
        _ = K * hh 𝒯 n := by rw [← Finset.sum_mul, sum_wt h𝒯 n t.2, one_mul]
  have hzero : ∫ ω, f ω ∂P = 0 :=
    le_antisymm (ge_of_tendsto (by simpa using hnorm.add hh0) (Eventually.of_forall hint))
      (integral_nonneg fun ω => abs_nonneg _)
  have := (integral_eq_zero_iff_of_nonneg (fun ω => abs_nonneg _) hfi).1 hzero
  filter_upwards [this] with ω hω
  have h3 : |L ω t + X t0 ω - X t ω| = 0 := hω
  have h4 := abs_eq_zero.1 h3
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
  linarith

end FrozenCGMT.KC
