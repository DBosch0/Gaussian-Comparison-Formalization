/-
**Gordon's Gaussian min–max inequality** (`lem:gedge`, `prop:Scrit`; Gordon 1985).

The coordinates `a : Fin m` are grouped into rows by a surjective label `r : Fin m → ι`. With
`mm(x) = min_i max_{a : r a = i} x_a`, Gordon's inequality says: if `X = Ag`, `Y = Bg` have equal variances,
`E X_a X_b ≥ E Y_a Y_b` for distinct `a, b` in one row, and `E X_a X_b ≤ E Y_a Y_b` across rows, then
`E mm(X) ≤ E mm(Y)` (`gordon_minmax`).

Proof: the soft min of soft maxes
  `F_β(x) = −β⁻¹ log Σ_i exp(−β · β⁻¹ log S_i(x)) = −β⁻¹ log Σ_i S_i(x)⁻¹`,  `S_i(x) = Σ_{r a = i} e^{β x_a}`,
satisfies `|F_β − mm| ≤ log m / β` (`abs_sF_sub_mm`). Its gradient is `∂_a F_β = G_a = e^{βx_a}/(S_{r a}² T)`
(`T = Σ_i S_i⁻¹`) and its Hessian is `∂_b G_a = β G_a (δ_ab − 2·1[r b = r a] e^{βx_b}/S_{r a} + G_b)`, which is `≤ 0`
for distinct `a, b` in one row and `≥ 0` across rows. `gordon_smooth` (Kahane's inequality) then gives
`E F_β(X) ≤ E F_β(Y)`, and `β → ∞` gives the claim.
-/
import FrozenCGMT.Gaussian.Kahane

open MeasureTheory ProbabilityTheory Real Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

section Soft

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (r : Fin m → ι)

/-- The coordinates of row `i`. -/
def rowF (i : ι) : Finset (Fin m) := univ.filter fun a => r a = i

lemma mem_rowF {i : ι} {a : Fin m} : a ∈ rowF r i ↔ r a = i := by simp [rowF]

/-- `S_i(x) = Σ_{r a = i} e^{β x_a}`. -/
noncomputable def sS (β : ℝ) (x : Fin m → ℝ) (i : ι) : ℝ := ∑ c ∈ rowF r i, Real.exp (β * x c)

/-- `T(x) = Σ_i S_i(x)⁻¹`. -/
noncomputable def sT (β : ℝ) (x : Fin m → ℝ) : ℝ := ∑ i, (sS r β x i)⁻¹

/-- The soft min of soft maxes `F_β = −β⁻¹ log T`. -/
noncomputable def sF (β : ℝ) (x : Fin m → ℝ) : ℝ := -(β⁻¹ * Real.log (sT r β x))

/-- The gradient `G_a = e^{βx_a}/(S_{r a}² T)`. -/
noncomputable def sG (β : ℝ) (a : Fin m) (x : Fin m → ℝ) : ℝ :=
  Real.exp (β * x a) / (sS r β x (r a) ^ 2 * sT r β x)

/-- The Hessian `∂_b G_a = β G_a (δ_ab − 2·1[r b = r a] e^{βx_b}/S_{r a} + G_b)`. -/
noncomputable def sH (β : ℝ) (a b : Fin m) (x : Fin m → ℝ) : ℝ :=
  β * sG r β a x * ((if a = b then 1 else 0) -
    2 * (if r b = r a then Real.exp (β * x b) / sS r β x (r a) else 0) + sG r β b x)

/-- `dS_i(x; v) = Σ_{r c = i} β v_c e^{βx_c}`. -/
noncomputable def dS (β : ℝ) (x v : Fin m → ℝ) (i : ι) : ℝ := ∑ c ∈ rowF r i, β * v c * Real.exp (β * x c)

/-- `dT(x; v) = −Σ_i dS_i / S_i²`. -/
noncomputable def dT (β : ℝ) (x v : Fin m → ℝ) : ℝ := ∑ i, -dS r β x v i / sS r β x i ^ 2

variable {r} (hr : Function.Surjective r)
include hr

lemma rowF_nonempty (i : ι) : (rowF r i).Nonempty := by
  obtain ⟨a, ha⟩ := hr i; exact ⟨a, (mem_rowF r).2 ha⟩

lemma sS_pos (β : ℝ) (x : Fin m → ℝ) (i : ι) : 0 < sS r β x i :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) (rowF_nonempty hr i)

lemma sT_pos [Nonempty ι] (β : ℝ) (x : Fin m → ℝ) : 0 < sT r β x :=
  Finset.sum_pos (fun i _ => inv_pos.2 (sS_pos hr β x i)) univ_nonempty

omit hr in
lemma contDiff_sS (β : ℝ) (i : ι) {k : WithTop ℕ∞} : ContDiff ℝ k fun x => sS r β x i :=
  ContDiff.sum fun c _ => (contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) c).contDiff).exp

lemma contDiff_sT (β : ℝ) {k : WithTop ℕ∞} : ContDiff ℝ k fun x => sT r β x :=
  ContDiff.sum fun i _ => (contDiff_sS β i).inv fun x => (sS_pos hr β x i).ne'

lemma contDiff_sF [Nonempty ι] (β : ℝ) {k : WithTop ℕ∞} : ContDiff ℝ k (sF r β) :=
  ((contDiff_const.mul ((contDiff_sT hr β).log fun x => (sT_pos hr β x).ne'))).neg

lemma contDiff_sG [Nonempty ι] (β : ℝ) (a : Fin m) {k : WithTop ℕ∞} : ContDiff ℝ k (sG r β a) :=
  (contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) a).contDiff).exp.div (((contDiff_sS β (r a)).pow 2).mul (contDiff_sT hr β))
    fun x => (mul_pos (pow_pos (sS_pos hr β x _) 2) (sT_pos hr β x)).ne'

/-! ### Derivatives along lines -/

omit hr in
lemma hd_exp (β : ℝ) (x v : Fin m → ℝ) (c : Fin m) :
    HasDerivAt (fun t : ℝ => Real.exp (β * (x + t • v) c)) (β * v c * Real.exp (β * x c)) 0 := by
  have h : HasDerivAt (fun t : ℝ => β * (x c + t * v c)) (β * v c) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const (v c)).const_add (x c)).const_mul β
  have := h.exp
  simp only [zero_mul, add_zero] at this
  convert this using 1
  ring

omit hr in
lemma hd_S (β : ℝ) (x v : Fin m → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ => sS r β (x + t • v) i) (dS r β x v i) 0 :=
  HasDerivAt.fun_sum fun c _ => hd_exp β x v c

lemma hd_T (β : ℝ) (x v : Fin m → ℝ) :
    HasDerivAt (fun t : ℝ => sT r β (x + t • v)) (dT r β x v) 0 := by
  have := HasDerivAt.fun_sum (u := univ) fun i _ =>
    (hd_S (r := r) β x v i).inv (by simpa using (sS_pos hr β x i).ne')
  convert this using 1
  · rfl
  · rw [zero_smul, add_zero]; rfl

lemma hd_F [Nonempty ι] (β : ℝ) (x v : Fin m → ℝ) :
    HasDerivAt (fun t : ℝ => sF r β (x + t • v)) (-(β⁻¹ * (dT r β x v / sT r β x))) 0 := by
  have := (((hd_T hr β x v).log (by simpa using (sT_pos hr β x).ne')).const_mul β⁻¹).neg
  convert this using 1
  · funext t; simp [sF]
  · simp

omit hr in
/-- Regrouping a sum over rows into a sum over coordinates. -/
lemma sum_rows (f : Fin m → ι → ℝ) : ∑ i, ∑ c ∈ rowF r i, f c i = ∑ c, f c (r c) := by
  have : ∀ i, ∑ c ∈ rowF r i, f c i = ∑ c ∈ rowF r i, f c (r c) := fun i =>
    Finset.sum_congr rfl fun c hc => by rw [(mem_rowF r).1 hc]
  simp_rw [this]
  exact Finset.sum_fiberwise univ r fun c => f c (r c)

lemma dF_eq [Nonempty ι] {β : ℝ} (hβ : β ≠ 0) (x v : Fin m → ℝ) :
    -(β⁻¹ * (dT r β x v / sT r β x)) = ∑ c, v c * sG r β c x := by
  have hT := (sT_pos hr β x).ne'
  unfold dT dS sG
  have : ∀ i, -(∑ c ∈ rowF r i, β * v c * Real.exp (β * x c)) / sS r β x i ^ 2 =
      ∑ c ∈ rowF r i, -(β * v c * Real.exp (β * x c) / sS r β x i ^ 2) := fun i => by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  simp_rw [this]
  rw [sum_rows (r := r) (fun c i => -(β * v c * Real.exp (β * x c) / sS r β x i ^ 2))]
  simp only [Finset.sum_neg_distrib, neg_div, mul_neg, neg_neg, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hS := (sS_pos hr β x (r c)).ne'
  field_simp

/-- **The gradient of `F_β`**: `∂_a F_β = G_a`. -/
lemma pd_sF [Nonempty ι] {β : ℝ} (hβ : β ≠ 0) (a : Fin m) : pd (sF r β) a = sG r β a := by
  funext x
  refine pd_eq_of_hasDerivAt (((contDiff_sF hr β (k := 1)).differentiable (by norm_num)) x) a ?_
  convert hd_F hr β x (Pi.single a 1) using 1
  rw [dF_eq hr hβ]
  simp [Pi.single_apply]

/-! ### The Hessian -/

lemma hd_G [Nonempty ι] (β : ℝ) (a : Fin m) (x v : Fin m → ℝ) :
    HasDerivAt (fun t : ℝ => sG r β a (x + t • v))
      (β * v a * sG r β a x - sG r β a x * (2 * dS r β x v (r a) / sS r β x (r a) +
        dT r β x v / sT r β x)) 0 := by
  have hS := (sS_pos hr β x (r a)).ne'
  have hT := (sT_pos hr β x).ne'
  have hD := ((hd_S (r := r) β x v (r a)).pow 2).mul (hd_T hr β x v)
  have h := (hd_exp β x v a).div hD (by
    simp only [Pi.mul_apply, Pi.pow_apply, zero_smul, add_zero]
    exact mul_ne_zero (pow_ne_zero 2 hS) hT)
  convert h using 1
  · funext t; simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, sG]
  · simp only [Pi.mul_apply, Pi.pow_apply, zero_smul, add_zero, sG]
    field_simp
    ring

omit hr in
lemma dS_single (β : ℝ) (x : Fin m → ℝ) (b : Fin m) (i : ι) :
    dS r β x (Pi.single b 1) i = if r b = i then β * Real.exp (β * x b) else 0 := by
  unfold dS
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp [mem_rowF]

omit hr in
lemma dT_single (β : ℝ) (x : Fin m → ℝ) (b : Fin m) :
    dT r β x (Pi.single b 1) = -(β * Real.exp (β * x b)) / sS r β x (r b) ^ 2 := by
  unfold dT
  rw [Finset.sum_eq_single (r b) (fun i _ hi => by rw [dS_single, if_neg (Ne.symm hi)]; simp) (by simp),
    dS_single, if_pos rfl]

/-- **The Hessian of `F_β`**: `∂_b ∂_a F_β = ∂_b G_a = H_ab`. -/
lemma pd_pd_sF [Nonempty ι] {β : ℝ} (hβ : β ≠ 0) (a b : Fin m) : pd (pd (sF r β) a) b = sH r β a b := by
  rw [pd_sF hr hβ]
  funext x
  refine pd_eq_of_hasDerivAt (((contDiff_sG hr β a (k := 1)).differentiable (by norm_num)) x) b ?_
  convert hd_G hr β a x (Pi.single b 1) using 1
  have hS := (sS_pos hr β x (r a)).ne'
  have hSb := (sS_pos hr β x (r b)).ne'
  have hT := (sT_pos hr β x).ne'
  rw [dS_single, dT_single]
  unfold sH
  simp only [Pi.single_apply]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    unfold sG
    field_simp
    ring
  · simp only [hab, ite_false]
    by_cases hrr : r b = r a
    · simp only [hrr, ite_true]
      unfold sG
      rw [hrr] at hSb ⊢
      field_simp
      ring
    · simp only [hrr, ite_false]
      unfold sG
      field_simp
      ring

lemma sG_nonneg [Nonempty ι] (β : ℝ) (a : Fin m) (x : Fin m → ℝ) : 0 ≤ sG r β a x :=
  div_nonneg (Real.exp_pos _).le (mul_pos (pow_pos (sS_pos hr β x _) 2) (sT_pos hr β x)).le

lemma exp_le_sS (β : ℝ) (x : Fin m → ℝ) (b : Fin m) : Real.exp (β * x b) ≤ sS r β x (r b) :=
  Finset.single_le_sum (f := fun c => Real.exp (β * x c)) (fun _ _ => (Real.exp_pos _).le)
    ((mem_rowF r).2 rfl)

lemma inv_sS_le_sT [Nonempty ι] (β : ℝ) (x : Fin m → ℝ) (i : ι) : (sS r β x i)⁻¹ ≤ sT r β x :=
  Finset.single_le_sum (f := fun i => (sS r β x i)⁻¹) (fun i _ => (inv_pos.2 (sS_pos hr β x i)).le)
    (mem_univ i)

/-- `G_b ≤ e^{βx_b}/S_{r b} ≤ 1`. -/
lemma sG_le_p [Nonempty ι] (β : ℝ) (b : Fin m) (x : Fin m → ℝ) :
    sG r β b x ≤ Real.exp (β * x b) / sS r β x (r b) := by
  have hS := sS_pos hr β x (r b)
  have hT := sT_pos hr β x
  have h1 : 1 ≤ sS r β x (r b) * sT r β x := by
    have := mul_le_mul_of_nonneg_left (inv_sS_le_sT hr β x (r b)) hS.le
    rwa [mul_inv_cancel₀ hS.ne'] at this
  unfold sG
  rw [div_le_div_iff₀ (by positivity) hS]
  have he := (Real.exp_pos (β * x b)).le
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg he hS.le)]

lemma p_le_one (β : ℝ) (b : Fin m) (x : Fin m → ℝ) : Real.exp (β * x b) / sS r β x (r b) ≤ 1 :=
  (div_le_one (sS_pos hr β x _)).2 (exp_le_sS hr β x b)

lemma sG_le_one [Nonempty ι] (β : ℝ) (b : Fin m) (x : Fin m → ℝ) : sG r β b x ≤ 1 :=
  (sG_le_p hr β b x).trans (p_le_one hr β b x)

/-- Same row, distinct coordinates: `∂_a∂_b F_β ≤ 0`. -/
lemma sH_same [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β) {a b : Fin m} (hab : a ≠ b) (hrr : r a = r b)
    (x : Fin m → ℝ) : sH r β a b x ≤ 0 := by
  unfold sH
  simp only [hab, ite_false, hrr.symm, ite_true]
  have h1 := sG_le_p hr β b x
  rw [← hrr] at h1
  have h2 := sG_nonneg hr β a x
  have h3 : 0 ≤ Real.exp (β * x b) / sS r β x (r a) := div_nonneg (Real.exp_pos _).le (sS_pos hr β x _).le
  have : (0:ℝ) - 2 * (Real.exp (β * x b) / sS r β x (r a)) + sG r β b x ≤ 0 := by linarith
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ h2) this

/-- Different rows: `∂_a∂_b F_β ≥ 0`. -/
lemma sH_diff [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β) {a b : Fin m} (hrr : r a ≠ r b) (x : Fin m → ℝ) :
    0 ≤ sH r β a b x := by
  have hab : a ≠ b := fun h => hrr (h ▸ rfl)
  unfold sH
  simp only [hab, ite_false, Ne.symm hrr]
  exact mul_nonneg (mul_nonneg hβ (sG_nonneg hr β a x)) (by linarith [sG_nonneg hr β b x])

lemma abs_sH_le [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β) (a b : Fin m) (x : Fin m → ℝ) :
    |sH r β a b x| ≤ 4 * β := by
  unfold sH
  have g0 := sG_nonneg hr β a x; have g1 := sG_le_one hr β a x
  have k0 := sG_nonneg hr β b x; have k1 := sG_le_one hr β b x
  have hq : |(if a = b then (1:ℝ) else 0) - 2 * (if r b = r a then Real.exp (β * x b) / sS r β x (r a) else 0)
      + sG r β b x| ≤ 4 := by
    have e1 : |(if a = b then (1:ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    have e2 : |(if r b = r a then Real.exp (β * x b) / sS r β x (r a) else 0)| ≤ 1 := by
      split_ifs with h
      · have := p_le_one hr β b x
        rw [h] at this
        rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le (sS_pos hr β x _).le)]; exact this
      · simp
    have := abs_add_le ((if a = b then (1:ℝ) else 0) - 2 * (if r b = r a then Real.exp (β * x b) /
      sS r β x (r a) else 0)) (sG r β b x)
    have := abs_sub ((if a = b then (1:ℝ) else 0)) (2 * (if r b = r a then Real.exp (β * x b) /
      sS r β x (r a) else 0))
    rw [abs_mul, abs_two] at this
    rw [abs_of_nonneg k0] at *
    linarith
  rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_nonneg g0]
  calc β * sG r β a x * _ ≤ β * 1 * 4 :=
        mul_le_mul (mul_le_mul_of_nonneg_left g1 hβ) hq (abs_nonneg _) (by positivity)
    _ = 4 * β := by ring

/-! ### The hard min–max and the smoothing error -/

/-- The row maximum `M_i(x) = max_{r a = i} x_a`. -/
noncomputable def rowMax (i : ι) (x : Fin m → ℝ) : ℝ := (rowF r i).sup' (rowF_nonempty hr i) x

/-- `mm(x) = min_i max_{r a = i} x_a`. -/
noncomputable def mmF [Nonempty ι] (x : Fin m → ℝ) : ℝ := univ.inf' univ_nonempty fun i => rowMax hr i x

lemma rowMax_spec (i : ι) (x : Fin m → ℝ) : ∃ a, r a = i ∧ rowMax hr i x = x a := by
  obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup' (rowF_nonempty hr i) x
  exact ⟨a, (mem_rowF r).1 ha, h⟩

lemma le_rowMax (x : Fin m → ℝ) (a : Fin m) : x a ≤ rowMax hr (r a) x :=
  Finset.le_sup' x ((mem_rowF r).2 rfl)

lemma mmF_le [Nonempty ι] (x : Fin m → ℝ) (i : ι) : mmF hr x ≤ rowMax hr i x :=
  Finset.inf'_le _ (mem_univ i)

lemma mmF_spec [Nonempty ι] (x : Fin m → ℝ) : ∃ i, mmF hr x = rowMax hr i x := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun i => rowMax hr i x)
  exact ⟨i, h⟩

lemma abs_mmF_le [Nonempty ι] (x : Fin m → ℝ) : |mmF hr x| ≤ ‖x‖ := by
  obtain ⟨i, hi⟩ := mmF_spec hr x
  obtain ⟨a, _, ha⟩ := rowMax_spec hr i x
  rw [hi, ha, ← Real.norm_eq_abs]
  exact norm_le_pi_norm x a

lemma continuous_mmF [Nonempty ι] : Continuous (mmF hr) := by
  unfold mmF rowMax
  exact Continuous.finset_inf'_apply _ fun i _ =>
    Continuous.finset_sup'_apply _ fun a _ => continuous_apply a

lemma polyGrowth_mmF [Nonempty ι] : PolyGrowth (mmF hr) :=
  ⟨1, 1, fun x => by have := abs_mmF_le hr x; rw [pow_one]; linarith⟩

lemma one_le_m [Nonempty ι] : (1:ℝ) ≤ m := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨a, _⟩ := hr i
  have : 0 < m := Fin.pos a
  exact_mod_cast this

lemma card_le_m : (Fintype.card ι : ℝ) ≤ m := by
  have := Fintype.card_le_of_surjective r hr
  rw [Fintype.card_fin] at this
  exact_mod_cast this

lemma exp_rowMax_le (β : ℝ) (i : ι) (x : Fin m → ℝ) : Real.exp (β * rowMax hr i x) ≤ sS r β x i := by
  obtain ⟨a, ha, h⟩ := rowMax_spec hr i x
  rw [h, ← ha]; exact exp_le_sS hr β x a

lemma sS_le {β : ℝ} (hβ : 0 ≤ β) (i : ι) (x : Fin m → ℝ) :
    sS r β x i ≤ m * Real.exp (β * rowMax hr i x) := by
  unfold sS
  calc ∑ c ∈ rowF r i, Real.exp (β * x c) ≤ ∑ c ∈ rowF r i, Real.exp (β * rowMax hr i x) :=
        Finset.sum_le_sum fun c hc => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by
          have := le_rowMax hr x c; rwa [(mem_rowF r).1 hc] at this) hβ)
    _ = (rowF r i).card * Real.exp (β * rowMax hr i x) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ m * Real.exp (β * rowMax hr i x) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have := Finset.card_le_univ (rowF r i)
        rw [Fintype.card_fin] at this
        exact_mod_cast this

lemma sT_ge [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β) (x : Fin m → ℝ) :
    (m * Real.exp (β * mmF hr x))⁻¹ ≤ sT r β x := by
  obtain ⟨i, hi⟩ := mmF_spec hr x
  rw [hi]
  exact (inv_anti₀ (sS_pos hr β x i) (sS_le hr hβ i x)).trans (inv_sS_le_sT hr β x i)

lemma sT_le [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β) (x : Fin m → ℝ) :
    sT r β x ≤ m * Real.exp (-(β * mmF hr x)) := by
  unfold sT
  calc ∑ i, (sS r β x i)⁻¹ ≤ ∑ _i : ι, Real.exp (-(β * mmF hr x)) := Finset.sum_le_sum fun i _ => by
        have := inv_anti₀ (Real.exp_pos _) (exp_rowMax_le hr β i x)
        rw [← Real.exp_neg] at this
        exact this.trans (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (mmF_le hr x i) hβ)))
    _ = Fintype.card ι * Real.exp (-(β * mmF hr x)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ m * Real.exp (-(β * mmF hr x)) :=
        mul_le_mul_of_nonneg_right (card_le_m hr) (Real.exp_pos _).le

/-- **The smoothing error**: `|F_β − mm| ≤ log m / β`. -/
lemma abs_sF_sub_mm [Nonempty ι] {β : ℝ} (hβ : 0 < β) (x : Fin m → ℝ) :
    |sF r β x - mmF hr x| ≤ Real.log m / β := by
  have hm := one_le_m hr
  have hm0 : (m:ℝ) ≠ 0 := by linarith
  have hT := sT_pos hr β x
  have h1 : Real.log (sT r β x) ≤ Real.log m - β * mmF hr x := by
    have := Real.log_le_log hT (sT_le hr hβ.le x)
    rwa [Real.log_mul hm0 (Real.exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at this
  have h2 : -Real.log m - β * mmF hr x ≤ Real.log (sT r β x) := by
    have := Real.log_le_log (by positivity) (sT_ge hr hβ.le x)
    rw [Real.log_inv, Real.log_mul hm0 (Real.exp_pos _).ne', Real.log_exp] at this
    linarith
  have key : sF r β x - mmF hr x = -(Real.log (sT r β x) + β * mmF hr x) / β := by
    unfold sF; field_simp; ring
  rw [key, abs_div, abs_neg, abs_of_pos hβ]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hβ.le

/-! ### Growth -/

lemma polyGrowth_sF [Nonempty ι] {β : ℝ} (hβ : 0 < β) : PolyGrowth (sF r β) := by
  have hl : 0 ≤ Real.log m / β := div_nonneg (Real.log_nonneg (one_le_m hr)) hβ.le
  refine ⟨1 + Real.log m / β, 1, fun x => ?_⟩
  have h1 := abs_sF_sub_mm hr hβ x
  have h2 := abs_mmF_le hr x
  have h3 : |sF r β x| ≤ ‖x‖ + Real.log m / β := by
    calc |sF r β x| = |(sF r β x - mmF hr x) + mmF hr x| := by ring_nf
      _ ≤ |sF r β x - mmF hr x| + |mmF hr x| := abs_add_le _ _
      _ ≤ _ := by linarith
  rw [pow_one]
  nlinarith [norm_nonneg x]

lemma polyGrowth_sG [Nonempty ι] (β : ℝ) (a : Fin m) : PolyGrowth (sG r β a) :=
  ⟨1, 0, fun x => by
    rw [pow_zero, mul_one, abs_of_nonneg (sG_nonneg hr β a x)]; exact sG_le_one hr β a x⟩

lemma polyGrowth_sH [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β) (a b : Fin m) : PolyGrowth (sH r β a b) :=
  ⟨4 * β, 0, fun x => by rw [pow_zero, mul_one]; exact abs_sH_le hr hβ a b x⟩

/-! ### Gordon's inequality -/

/-- **Gordon's inequality for the smoothed min–max**: `E F_β(X) ≤ E F_β(Y)`. -/
theorem gordon_soft [Nonempty ι] {n : ℕ} {β : ℝ} (hβ : 0 < β) (A B : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (hdiag : ∀ a, ∑ i, A a i * A a i = ∑ i, B a i * B a i)
    (hsame : ∀ a b, a ≠ b → r a = r b → ∑ i, B a i * B b i ≤ ∑ i, A a i * A b i)
    (hdiff : ∀ a b, r a ≠ r b → ∑ i, A a i * A b i ≤ ∑ i, B a i * B b i) :
    ∫ x, sF r β (A *ᵥ x) ∂(gaussPi (n + 1)) ≤ ∫ x, sF r β (B *ᵥ x) ∂(gaussPi (n + 1)) :=
  gordon_smooth (contDiff_sF hr β) (polyGrowth_sF hr hβ)
    (fun a => by rw [pd_sF hr hβ.ne']; exact polyGrowth_sG hr β a)
    (fun a b => by rw [pd_pd_sF hr hβ.ne']; exact polyGrowth_sH hr hβ.le a b) A B r hdiag hsame hdiff
    (fun z a b hab hrr => by rw [pd_pd_sF hr hβ.ne']; exact sH_same hr hβ.le hab hrr z)
    (fun z a b hrr => by rw [pd_pd_sF hr hβ.ne']; exact sH_diff hr hβ.le hrr z)

omit hr in
lemma integrable_comp_mat {n : ℕ} {G : (Fin m → ℝ) → ℝ} (hG : PolyGrowth G) (hc : Continuous G)
    (A : Matrix (Fin m) (Fin (n + 1)) ℝ) : Integrable (fun x => G (A *ᵥ x)) (gaussPi (n + 1)) :=
  (hG.comp_mat A).integrable
    (hc.comp (Continuous.matrix_mulVec continuous_const continuous_id)).aestronglyMeasurable

/-- **Gordon's Gaussian min–max inequality** (Gordon 1985). Let `X = A g`, `Y = B g` with `g` standard
Gaussian, the coordinates grouped into rows by `r`. If `E X_a² = E Y_a²`, `E X_aX_b ≥ E Y_aY_b` for distinct
`a, b` in one row and `E X_aX_b ≤ E Y_aY_b` across rows, then `E min_i max_{r a = i} X_a ≤ E min_i max Y_a`. -/
theorem gordon_minmax [Nonempty ι] {n : ℕ} (A B : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (hdiag : ∀ a, ∑ i, A a i * A a i = ∑ i, B a i * B a i)
    (hsame : ∀ a b, a ≠ b → r a = r b → ∑ i, B a i * B b i ≤ ∑ i, A a i * A b i)
    (hdiff : ∀ a b, r a ≠ r b → ∑ i, A a i * A b i ≤ ∑ i, B a i * B b i) :
    ∫ x, mmF hr (A *ᵥ x) ∂(gaussPi (n + 1)) ≤ ∫ x, mmF hr (B *ᵥ x) ∂(gaussPi (n + 1)) := by
  have hL : 0 ≤ Real.log m := Real.log_nonneg (one_le_m hr)
  have step : ∀ β : ℝ, 0 < β → ∫ x, mmF hr (A *ᵥ x) ∂(gaussPi (n + 1)) ≤
      ∫ x, mmF hr (B *ᵥ x) ∂(gaussPi (n + 1)) + 2 * (Real.log m / β) := by
    intro β hβ
    have iA := integrable_comp_mat (polyGrowth_mmF hr) (continuous_mmF hr) A
    have iB := integrable_comp_mat (polyGrowth_mmF hr) (continuous_mmF hr) B
    have fA := integrable_comp_mat (polyGrowth_sF hr hβ) (contDiff_sF hr β (k := 0)).continuous A
    have fB := integrable_comp_mat (polyGrowth_sF hr hβ) (contDiff_sF hr β (k := 0)).continuous B
    have c := Real.log m / β
    have e1 : ∫ x, mmF hr (A *ᵥ x) ∂(gaussPi (n + 1)) ≤
        ∫ x, (sF r β (A *ᵥ x) + Real.log m / β) ∂(gaussPi (n + 1)) :=
      integral_mono iA (fA.add (integrable_const _)) fun x => by
        have := abs_sF_sub_mm hr hβ (A *ᵥ x); have := (abs_le.1 this).1; linarith
    have e2 : ∫ x, (sF r β (B *ᵥ x) + Real.log m / β) ∂(gaussPi (n + 1)) ≤
        ∫ x, (mmF hr (B *ᵥ x) + 2 * (Real.log m / β)) ∂(gaussPi (n + 1)) :=
      integral_mono (fB.add (integrable_const _)) (iB.add (integrable_const _)) fun x => by
        have := abs_sF_sub_mm hr hβ (B *ᵥ x); have := (abs_le.1 this).2; linarith
    rw [integral_add fA (integrable_const _), integral_const] at e1
    rw [integral_add fB (integrable_const _), integral_const, integral_add iB (integrable_const _),
      integral_const] at e2
    simp only [probReal_univ, one_smul] at e1 e2
    have := gordon_soft hr hβ A B hdiag hsame hdiff
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hβ : 0 < (2 * Real.log m + 1) / ε := by positivity
  refine (step _ hβ).trans (add_le_add le_rfl ?_)
  rw [div_div_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end Soft

end FrozenCGMT.Gauss
