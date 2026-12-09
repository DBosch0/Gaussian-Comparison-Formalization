/-
Paper II, `prop:rsb`: the deterministic part of the two-level identity.

For finite non-empty index sets `I_L`, `I_R` and a landscape `H : I_L × I_R → ℝ`, the nested Gibbs measure is
`ω_R(L) = e^{βH(L,R)}/Z_R`, `π(R) = Z_R^{-m}/Σ_{R'} Z_{R'}^{-m}`, with joint weight `w(L,R) = π(R) ω_R(L)` and nested
free energy `F = −(βm)⁻¹ log Σ_R Z_R^{-m}` (here without the expectation; `F_{β,m}(t)` of the paper is `E F(H_t)`).

* Step 1: `hasFDerivAt_Fnest`: `∂F/∂H(y) = w(y)`.
* Step 3: `hasFDerivAt_om`, `hasFDerivAt_pw`, `hasFDerivAt_wt` and their values on coordinate directions
  `Dom_single`, `Dpw_single`, `Dwt_single`: the paper's formulas for `∂ω_R(L)/∂H(y)`, `∂π(R)/∂H(y)`.
* Step 4: `collect`: `Σ_{x,y} D(x,y) ∂w(x)/∂H(y) = β(⟨D(x¹,x¹)⟩ − (1+m)⟨D(x¹,x¹′)⟩_same + m⟨D(x¹,x²)⟩)`.
* Step 5: `collect_shell`: if `D = nΠ − c` with `Π(x,y) = 0` whenever `x`, `y` share `R`, this is `βnm⟨Π⟩`.
* `wt_sum`, `om_sum`, `pw_sum`: the weights are probability vectors.

What remains of `prop:rsb` is the Gaussian integration by parts (Step 2) and the regularity (Step 0).
-/
import FrozenCGMT.Static.Shell

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section

namespace FrozenCGMT.Static

variable {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL]
  [Nonempty IR]

/-- `log Z_R = log Σ_L e^{βH(L,R)}`. -/
def lz (β : ℝ) (H : IL × IR → ℝ) (R : IR) : ℝ := log (∑ L, exp (β * H (L, R)))

/-- The inner Gibbs weight `ω_R(L) = e^{βH(L,R)}/Z_R`. -/
def om (β : ℝ) (H : IL × IR → ℝ) (R : IR) (L : IL) : ℝ := exp (β * H (L, R) - lz β H R)

/-- `log Σ_R Z_R^{-m}`. -/
def lo (β m : ℝ) (H : IL × IR → ℝ) : ℝ := log (∑ R, exp (-m * lz β H R))

/-- The outer weight `π(R) = Z_R^{-m}/Σ_{R'} Z_{R'}^{-m}`. -/
def pw (β m : ℝ) (H : IL × IR → ℝ) (R : IR) : ℝ := exp (-m * lz β H R - lo β m H)

/-- The nested free energy `F = −(βm)⁻¹ log Σ_R Z_R^{-m}`. -/
def Fnest (β m : ℝ) (H : IL × IR → ℝ) : ℝ := -(β * m)⁻¹ * lo β m H

/-- The joint weight `w(L,R) = π(R) ω_R(L)`. -/
def wt (β m : ℝ) (H : IL × IR → ℝ) (x : IL × IR) : ℝ := pw β m H x.2 * om β H x.2 x.1

section Basic

variable (β m : ℝ) (H : IL × IR → ℝ)

lemma zsum_pos (R : IR) : 0 < ∑ L, exp (β * H (L, R)) :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

lemma osum_pos : 0 < ∑ R, exp (-m * lz β H R) := sum_pos (fun _ _ => exp_pos _) univ_nonempty

lemma om_eq (R : IR) (L : IL) : om β H R L = exp (β * H (L, R)) / ∑ L', exp (β * H (L', R)) := by
  rw [om, exp_sub, lz, exp_log (zsum_pos β H R)]

lemma pw_eq (R : IR) : pw β m H R = exp (-m * lz β H R) / ∑ R', exp (-m * lz β H R') := by
  rw [pw, exp_sub, lo, exp_log (osum_pos β m H)]

lemma om_pos (R : IR) (L : IL) : 0 < om β H R L := exp_pos _

lemma pw_pos (R : IR) : 0 < pw β m H R := exp_pos _

lemma om_sum (R : IR) : ∑ L, om β H R L = 1 := by
  simp only [om_eq, ← sum_div]; exact div_self (zsum_pos β H R).ne'

lemma pw_sum : ∑ R, pw β m H R = 1 := by
  simp only [pw_eq, ← sum_div]; exact div_self (osum_pos β m H).ne'

lemma wt_sum : ∑ x, wt β m H x = 1 := by
  rw [Fintype.sum_prod_type_right]
  simp only [wt, ← mul_sum, om_sum, mul_one, pw_sum]

end Basic

section Deriv

variable (β m : ℝ) (H : IL × IR → ℝ)

local notation "proj" => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : IL × IR => ℝ)

/-- `D log Z_R = Σ_L β ω_R(L) e_{(L,R)}ᵀ`. -/
def Dlz (R : IR) : (IL × IR → ℝ) →L[ℝ] ℝ := ∑ L, (β * om β H R L) • proj (L, R)

/-- `D log Σ_R Z_R^{-m} = Σ_R (−m π(R)) D log Z_R`. -/
def Dlo : (IL × IR → ℝ) →L[ℝ] ℝ := ∑ R, (-m * pw β m H R) • Dlz β H R

lemma hasFDerivAt_lz (R : IR) : HasFDerivAt (fun H => lz β H R) (Dlz β H R) H := by
  have hS : HasFDerivAt (fun H : IL × IR → ℝ => ∑ L, exp (β * H (L, R)))
      (∑ L, exp (β * H (L, R)) • (β • proj (L, R))) H :=
    HasFDerivAt.fun_sum fun L _ => ((hasFDerivAt_apply (L, R) H).const_mul β).exp
  refine (hS.log (zsum_pos β H R).ne').congr_fderiv ?_
  ext v
  simp only [Dlz, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, om_eq, mul_sum]
  exact sum_congr rfl fun L _ => by field_simp

lemma hasFDerivAt_lo : HasFDerivAt (fun H => lo β m H) (Dlo β m H) H := by
  have hS : HasFDerivAt (fun H : IL × IR → ℝ => ∑ R, exp (-m * lz β H R))
      (∑ R, exp (-m * lz β H R) • ((-m) • Dlz β H R)) H :=
    HasFDerivAt.fun_sum fun R _ => ((hasFDerivAt_lz β H R).const_mul (-m)).exp
  refine (hS.log (osum_pos β m H).ne').congr_fderiv ?_
  ext v
  simp only [Dlo, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_eq_mul, pw_eq, mul_sum]
  exact sum_congr rfl fun R _ => by field_simp

/-- **`prop:rsb`, Step 1**: `∂F/∂H(y) = w(y)`, i.e. `DF = Σ_y w(y) e_yᵀ`. -/
theorem hasFDerivAt_Fnest (hβ : β ≠ 0) (hm : m ≠ 0) :
    HasFDerivAt (fun H => Fnest β m H) (∑ y, wt β m H y • proj y) H := by
  refine ((hasFDerivAt_lo β m H).const_mul (-(β * m)⁻¹)).congr_fderiv ?_
  ext v
  simp only [Dlo, Dlz, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, wt, mul_sum]
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun R _ => sum_congr rfl fun L _ => ?_
  field_simp

/-- `D ω_R(L) = ω_R(L)(β e_{(L,R)}ᵀ − D log Z_R)`. -/
def Dom (R : IR) (L : IL) : (IL × IR → ℝ) →L[ℝ] ℝ := om β H R L • (β • proj (L, R) - Dlz β H R)

/-- `D π(R) = π(R)(−m D log Z_R − D log Σ Z^{-m})`. -/
def Dpw (R : IR) : (IL × IR → ℝ) →L[ℝ] ℝ := pw β m H R • ((-m) • Dlz β H R - Dlo β m H)

/-- `D w(x) = ω D π + π D ω`. -/
def Dwt (x : IL × IR) : (IL × IR → ℝ) →L[ℝ] ℝ :=
  pw β m H x.2 • Dom β H x.2 x.1 + om β H x.2 x.1 • Dpw β m H x.2

lemma hasFDerivAt_om (R : IR) (L : IL) : HasFDerivAt (fun H => om β H R L) (Dom β H R L) H :=
  (((hasFDerivAt_apply (L, R) H).const_mul β).sub (hasFDerivAt_lz β H R)).exp

lemma hasFDerivAt_pw (R : IR) : HasFDerivAt (fun H => pw β m H R) (Dpw β m H R) H :=
  (((hasFDerivAt_lz β H R).const_mul (-m)).sub (hasFDerivAt_lo β m H)).exp

/-- **`prop:rsb`, Step 3**: the weights `w(x)` are differentiable with derivative `Dwt`. -/
theorem hasFDerivAt_wt (x : IL × IR) : HasFDerivAt (fun H => wt β m H x) (Dwt β m H x) H := by
  refine ((hasFDerivAt_pw β m H x.2).mul (hasFDerivAt_om β H x.2 x.1)).congr_fderiv ?_
  rw [Dwt, add_comm]

/-- Indicator `δ_{ab}` as a real number. -/
def ind {α : Type*} [DecidableEq α] (a b : α) : ℝ := if a = b then 1 else 0

lemma single_apply_pair (y : IL × IR) (L : IL) (R : IR) :
    (Pi.single y (1 : ℝ) : IL × IR → ℝ) (L, R) = ind R y.2 * ind L y.1 := by
  by_cases h : (L, R) = y
  · subst h; simp [ind]
  · rw [Pi.single_apply, ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    unfold ind
    split_ifs with h1 h2 <;> simp_all [Prod.ext_iff]

lemma Dlz_single (R : IR) (y : IL × IR) :
    Dlz β H R (Pi.single y 1) = ind R y.2 * (β * om β H R y.1) := by
  simp only [Dlz, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, single_apply_pair]
  simp only [ind, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  split_ifs <;> simp

lemma Dlo_single (y : IL × IR) : Dlo β m H (Pi.single y 1) = -m * β * wt β m H y := by
  simp only [Dlo, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    smul_eq_mul, Dlz_single, ind, wt]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

/-- **`prop:rsb`, Step 3**: `∂ω_R(L)/∂H(y) = β δ_{RR'}(δ_{LL'} − ω_R(L'))ω_R(L)` for `y = (L', R')`. -/
theorem Dom_single (R : IR) (L : IL) (y : IL × IR) :
    Dom β H R L (Pi.single y 1) = β * ind R y.2 * (ind L y.1 - om β H R y.1) * om β H R L := by
  simp only [Dom, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, single_apply_pair, Dlz_single]
  ring

/-- **`prop:rsb`, Step 3**: `∂π(R)/∂H(y) = −mβ ω_{R'}(L')(δ_{RR'} − π(R'))π(R)` for `y = (L', R')`. -/
theorem Dpw_single (R : IR) (y : IL × IR) :
    Dpw β m H R (Pi.single y 1) =
      -m * β * om β H y.2 y.1 * (ind R y.2 - pw β m H y.2) * pw β m H R := by
  simp only [Dpw, smul_apply, sub_apply, smul_eq_mul, Dlz_single,
    Dlo_single, wt]
  by_cases h : R = y.2
  · subst h; simp only [ind, ite_true]; ring
  · simp only [ind, ite_eq_right_iff.mpr (fun h' => absurd h' h)]; ring

/-- The paper's formula for `∂w(x)/∂H(y)` (product rule applied to Step 3). -/
def dw (x y : IL × IR) : ℝ :=
  om β H x.2 x.1 * (-m * β * om β H y.2 y.1 * (ind x.2 y.2 - pw β m H y.2) * pw β m H x.2) +
    pw β m H x.2 * (β * ind x.2 y.2 * (ind x.1 y.1 - om β H x.2 y.1) * om β H x.2 x.1)

theorem Dwt_single (x y : IL × IR) : Dwt β m H x (Pi.single y 1) = dw β m H x y := by
  simp only [Dwt, add_apply, smul_apply, smul_eq_mul, Dom_single,
    Dpw_single, dw]
  ring

end Deriv

section Collect

variable (β m : ℝ) (H : IL × IR → ℝ)

/-- `⟨D(x¹,x¹)⟩`. -/
def avgDiag (D : IL × IR → IL × IR → ℝ) : ℝ := ∑ x, wt β m H x * D x x

/-- `⟨D(x¹,x¹′)⟩_same`: two replicas sharing the outer replica. -/
def avgSame (D : IL × IR → IL × IR → ℝ) : ℝ :=
  ∑ R, pw β m H R * ∑ L, ∑ L', om β H R L * om β H R L' * D (L, R) (L', R)

/-- `⟨D(x¹,x²)⟩`: two independent replicas. -/
def avgPair (D : IL × IR → IL × IR → ℝ) : ℝ := ∑ x, ∑ y, wt β m H x * wt β m H y * D x y

lemma sum_pair {f : IL × IR → ℝ} : ∑ y, f y = ∑ R, ∑ L, f (L, R) := Fintype.sum_prod_type_right _

/-- **`prop:rsb`, Step 4**: collecting the four terms,
`Σ_{x,y} D(x,y) ∂w(x)/∂H(y) = β(⟨D(x¹,x¹)⟩ − (1+m)⟨D(x¹,x¹′)⟩_same + m⟨D(x¹,x²)⟩)`. -/
theorem collect (D : IL × IR → IL × IR → ℝ) :
    ∑ x, ∑ y, D x y * dw β m H x y =
      β * (avgDiag β m H D - (1 + m) * avgSame β m H D + m * avgPair β m H D) := by
  -- split `dw` into its four terms
  have hsplit : ∀ x y : IL × IR, D x y * dw β m H x y =
      β * (wt β m H x * (ind x.2 y.2 * ind x.1 y.1) * D x y)
      - β * (pw β m H x.2 * (ind x.2 y.2 * (om β H x.2 x.1 * om β H x.2 y.1)) * D x y)
      - m * β * (pw β m H x.2 * (ind x.2 y.2 * (om β H x.2 x.1 * om β H x.2 y.1)) * D x y)
      + m * β * (wt β m H x * wt β m H y * D x y) := fun x y => by
    have : ind x.2 y.2 * om β H y.2 y.1 = ind x.2 y.2 * om β H x.2 y.1 := by
      unfold ind; split_ifs with h
      · rw [h]
      · simp
    simp only [dw, wt]
    linear_combination (-(m * β * om β H x.2 x.1 * pw β m H x.2 * D x y)) * this
  have hdiag : ∀ x : IL × IR, ∑ y, wt β m H x * (ind x.2 y.2 * ind x.1 y.1) * D x y = wt β m H x * D x x :=
    fun x => by
      rw [sum_pair]
      simp only [ind, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one]
      simp only [sum_ite_eq, mem_univ, ite_true, Prod.mk.eta]
  have hsame : ∑ x : IL × IR, ∑ y : IL × IR,
      pw β m H x.2 * (ind x.2 y.2 * (om β H x.2 x.1 * om β H x.2 y.1)) * D x y = avgSame β m H D := by
    rw [sum_pair]
    refine sum_congr rfl fun R _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun L _ => ?_
    rw [sum_pair]
    simp only [ind, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true, mul_sum]
    exact sum_congr rfl fun L' _ => by ring
  simp only [hsplit, sum_add_distrib, sum_sub_distrib, ← mul_sum, hdiag, hsame]
  simp only [avgDiag, avgPair]
  ring

/-- **`prop:rsb`, Step 5** (the shells): if `D(x,y) = nΠ(x,y) − c` and `Π(x,y) = 0` whenever `x`, `y` share the
outer index, then `½ Σ_{x,y} D(x,y) ∂w(x)/∂H(y) = (βnm/2)⟨Π⟩`. -/
theorem collect_shell (n c : ℝ) (P : IL × IR → IL × IR → ℝ) (hP : ∀ x y, x.2 = y.2 → P x y = 0) :
    (1 / 2) * ∑ x, ∑ y, (n * P x y - c) * dw β m H x y = β * n * m / 2 * avgPair β m H P := by
  rw [collect]
  have h0 : ∀ x, P x x = 0 := fun x => hP x x rfl
  have h1 : ∀ (L L' : IL) (R : IR), P (L, R) (L', R) = 0 := fun L L' R => hP _ _ rfl
  have hd : avgDiag β m H (fun x y => n * P x y - c) = -c := by
    simp only [avgDiag, h0, mul_zero, zero_sub]
    rw [← sum_mul, wt_sum, one_mul]
  have hs : avgSame β m H (fun x y => n * P x y - c) = -c := by
    have hin : ∀ R, ∑ L, ∑ L', om β H R L * om β H R L' * (n * P (L, R) (L', R) - c) = -c := fun R => by
      simp only [h1, mul_zero, zero_sub]
      calc ∑ L, ∑ L', om β H R L * om β H R L' * -c = ∑ L, (-c) * om β H R L := sum_congr rfl fun L _ => by
            calc ∑ L', om β H R L * om β H R L' * -c = ∑ L', (om β H R L * -c) * om β H R L' :=
                  sum_congr rfl fun _ _ => by ring
              _ = _ := by rw [← mul_sum, om_sum, mul_one, mul_comm]
        _ = -c := by rw [← mul_sum, om_sum, mul_one]
    simp only [avgSame, hin]
    rw [← sum_mul, pw_sum, one_mul]
  have hp : avgPair β m H (fun x y => n * P x y - c) = n * avgPair β m H P - c := by
    simp only [avgPair, mul_sub, sum_sub_distrib, mul_sum]
    have : ∑ x, ∑ y, wt β m H x * wt β m H y * c = c := by
      simp only [← sum_mul, ← mul_sum, wt_sum, mul_one, one_mul]
    rw [this]
    congr 1
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [hd, hs, hp]
  ring

end Collect

end FrozenCGMT.Static

end
