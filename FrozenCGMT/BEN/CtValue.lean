/-
**The continuous-time BEN value identity** (remark after `thm:ben-ct`, and the corresponding statement for `thm:reg`).

Without sources, the continuous-time BEN value is `0` for every `n` (`prop:ben-principle`). At Galerkin dimension `K + 1`:
* The model objective at `s = 1` equals the BEN functional `act` evaluated at the Galerkin path `z_K` (`val_eq_act`).
* Adding `dAct z ⟨0, 0, 0, z.ρ⟩ = 0` (which holds for both `z_K` by `crit_dAct` and the gradient flow `z_∞` by `dAct_flow`)
  eliminates `v₂·Xρ` and `ρ·w'` from `act`, yielding a reduced functional `actRed` depending only on `(w, v₁, v₂, ρ)` in `L²`
  and `w(T)` (`act_eq_actRed`).
* Hence `|V_K(1)/n| ≤ C √(d_K) = O(1/(K+1))` uniformly in `n` on the good event `G_n` (`abs_act_cpath_le`).
* By `thm:ben-K` / `thm:reg`, for each fixed `K`, `V_K(1)/n → v₀(K) + c⋆(K)` in probability as `n → ∞` (`val_tendsto_prob`).
* Therefore `|v₀(K) + c⋆(K)| ≤ C √(d_K)` for all `K`, and **`lim_K (v₀(K) + c⋆(K)) = 0`** (`ben_ct_value`, `reg_ct_value`).
-/
import FrozenCGMT.BEN.CtInstances

open MeasureTheory intervalIntegral RealInnerProductSpace Filter Topology ProbabilityTheory Set
  FrozenCGMT.Bridge FrozenCGMT.Gauss FrozenCGMT.BENP

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

/-! ### Elementary inequalities -/

/-- If `x ≤ (t A + t⁻¹ B) / 2` for every `t > 0`, then `x ≤ √(A B)`. -/
lemma le_sqrt_mul_of_amgm {x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t > 0, x ≤ (t * A + t⁻¹ * B) / 2) : x ≤ Real.sqrt (A * B) := by
  rcases hA.eq_or_lt with rfl | hApos
  · simp only [zero_mul, Real.sqrt_zero]
    by_contra hx; push Not at hx
    have h1 := h ((B + 1) / x) (by positivity)
    have h2 : ((B + 1) / x)⁻¹ * B = x * (B / (B + 1)) := by field_simp
    rw [mul_zero, zero_add, h2] at h1
    have h3 : B / (B + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    nlinarith
  rcases hB.eq_or_lt with rfl | hBpos
  · simp only [mul_zero, Real.sqrt_zero]
    by_contra hx; push Not at hx
    have h1 := h (x / (A + 1)) (by positivity)
    rw [mul_zero, add_zero] at h1
    have h2 : A / (A + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h3 : x / (A + 1) * A = x * (A / (A + 1)) := by ring
    rw [h3] at h1
    nlinarith
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hApos
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 hBpos
  have h1 := h (Real.sqrt B / Real.sqrt A) (div_pos hsB hsA)
  have e1 : Real.sqrt B / Real.sqrt A * A = Real.sqrt A * Real.sqrt B := by
    rw [div_mul_eq_mul_div, div_eq_iff hsA.ne', mul_comm (Real.sqrt A), mul_assoc, Real.mul_self_sqrt hApos.le]
  have e2 : (Real.sqrt B / Real.sqrt A)⁻¹ * B = Real.sqrt A * Real.sqrt B := by
    rw [inv_div, div_mul_eq_mul_div, div_eq_iff hsB.ne', mul_assoc, Real.mul_self_sqrt hBpos.le]
  rw [e1, e2, ← Real.sqrt_mul hApos.le] at h1
  linarith

/-- Quadratic-Lipschitz difference bound for a `C¹` function with `L`-Lipschitz derivative. -/
lemma abs_sub_le_of_lip {f f' : ℝ → ℝ} {L : ℝ} (hd : ∀ u, HasDerivAt f (f' u) u)
    (hL : ∀ a b, |f' a - f' b| ≤ L * |a - b|) (hL0 : 0 ≤ L) (a b : ℝ) :
    |f a - f b| ≤ (|f' 0| + L * (|a| + |b|)) * |a - b| := by
  have hbound : ∀ u v, u < v → |f v - f u| ≤ (|f' 0| + L * (|u| + |v|)) * |v - u| := by
    intro u v huv
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' huv
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
    have hvu : 0 < v - u := sub_pos.2 huv
    have hfc : f v - f u = f' c * (v - u) := by
      rw [hslope, div_mul_cancel₀ _ hvu.ne']
    have hc_le : |c| ≤ |u| + |v| := by
      rw [abs_le]
      exact ⟨by linarith [hc.1, neg_abs_le u, abs_nonneg v], by linarith [hc.2, le_abs_self v, abs_nonneg u]⟩
    have hfc_le : |f' c| ≤ |f' 0| + L * (|u| + |v|) := by
      have h1 : |f' c - f' 0| ≤ L * |c| := by simpa using hL c 0
      have h2 : |f' c| ≤ |f' 0| + |f' c - f' 0| := by
        have := abs_add_le (f' 0) (f' c - f' 0)
        simpa [add_sub_cancel] using this
      nlinarith [mul_le_mul_of_nonneg_left hc_le hL0]
    rw [hfc, abs_mul]
    exact mul_le_mul_of_nonneg_right hfc_le (abs_nonneg _)
  rcases lt_trichotomy a b with h | rfl | h
  · rw [abs_sub_comm a b, abs_sub_comm (f a) (f b)]
    exact hbound a b h
  · simp
  · rw [add_comm |a| |b|]
    exact hbound b a h

/-- Difference bound for `u ↦ u * r'(u)` when `r'` is `L`-Lipschitz. -/
lemma abs_mul_deriv_sub_le {r' : ℝ → ℝ} {L : ℝ} (hL : ∀ a b, |r' a - r' b| ≤ L * |a - b|) (a b : ℝ) :
    |a * r' a - b * r' b| ≤ (|r' 0| + L * (|a| + |b|)) * |a - b| := by
  have e : a * r' a - b * r' b = (a - b) * r' b + a * (r' a - r' b) := by ring
  rw [e]
  have h1 : |r' b| ≤ |r' 0| + L * |b| := by
    have h0 : |r' b - r' 0| ≤ L * |b| := by simpa using hL b 0
    have := abs_add_le (r' 0) (r' b - r' 0)
    simp only [add_sub_cancel] at this
    linarith
  have h2 : |r' a - r' b| ≤ L * |a - b| := hL a b
  calc |(a - b) * r' b + a * (r' a - r' b)|
      ≤ |(a - b) * r' b| + |a * (r' a - r' b)| := abs_add_le _ _
    _ = |a - b| * |r' b| + |a| * |r' a - r' b| := by rw [abs_mul, abs_mul]
    _ ≤ |a - b| * (|r' 0| + L * |b|) + |a| * (L * |a - b|) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = (|r' 0| + L * (|a| + |b|)) * |a - b| := by ring

/-- Pointwise AM-GM bound `|u * v| ≤ (t * u^2 + t⁻¹ * v^2) / 2` for `t > 0`. -/
lemma abs_mul_le_amgm {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    |u| * |v| ≤ (t * u ^ 2 + t⁻¹ * v ^ 2) / 2 := by
  have h : 0 ≤ t * (|u| - t⁻¹ * |v|) ^ 2 := by positivity
  have e : t * (|u| - t⁻¹ * |v|) ^ 2 = t * u ^ 2 - 2 * (|u| * |v|) + t⁻¹ * v ^ 2 := by
    rw [sub_sq, sq_abs, mul_pow, sq_abs]
    field_simp [ht.ne']
  linarith

/-- Integrability of `t ↦ f (u t)` for a `C¹` function with `L`-Lipschitz derivative and `u ∈ L²`. -/
lemma integrable_comp_of_lip {f f' : ℝ → ℝ} {L T : ℝ} (hd : ∀ u, HasDerivAt f (f' u) u)
    (hL : ∀ a b, |f' a - f' b| ≤ L * |a - b|) (hL0 : 0 ≤ L) {u : ℝ → ℝ} (hu : MemLp u 2 (μT T)) :
    Integrable (fun t => f (u t)) (μT T) := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  set C : ℝ := |f 0| + |f' 0| + L
  refine Integrable.mono' (((integrable_const (1:ℝ)).add hu.integrable_sq).const_mul C)
    (hc.comp_aestronglyMeasurable hu.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  have h1 := abs_sub_le_of_lip hd hL hL0 (u t) 0
  simp only [sub_zero, abs_zero, add_zero] at h1
  have h2 : |f (u t)| ≤ |f 0| + (|f' 0| + L * |u t|) * |u t| := by
    have := abs_add_le (f 0) (f (u t) - f 0)
    simp only [add_sub_cancel] at this; linarith
  have h3 : (|f' 0| + L * |u t|) * |u t| ≤ (|f' 0| + L) * (1 + u t ^ 2) := by
    nlinarith [sq_nonneg (|u t| - 1), sq_abs (u t), abs_nonneg (f' 0)]
  show |f (u t)| ≤ C * (1 + u t ^ 2)
  nlinarith [sq_nonneg (u t), abs_nonneg (f 0)]

/-- `ML` with negative monotonicity from Lipschitz alone. -/
lemma ml_of_lip {f : ℝ → ℝ} {L : ℝ} (hL : ∀ a b, |f a - f b| ≤ L * |a - b|) : ML f (-L) L :=
  ⟨fun a b => by
    have h1 := hL a b
    have h2 := neg_abs_le ((f a - f b) * (a - b))
    rw [abs_mul] at h2
    have h3 : |f a - f b| * |a - b| ≤ L * (a - b) ^ 2 := by
      calc |f a - f b| * |a - b| ≤ (L * |a - b|) * |a - b| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = L * |a - b| ^ 2 := by ring
        _ = L * (a - b) ^ 2 := by rw [sq_abs]
    linarith, hL⟩

/-! ### The reduced BEN functional (free of `w'` and `v₂·Xρ`) -/

section Reduced

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The reduced integrand of `𝓘_r`, obtained by adding the `ρ`-variation of `dAct` to `lag`. -/
noncomputable def lagRed (X : ι → κ → ℝ) (ψ : ι → ℝ → ℝ) (r r' : ℝ → ℝ) (z : Path ι κ) (t : ℝ) : ℝ :=
  BENP.bil X (fun i => z.v1 i t) (fun j => z.w j t)
    - ∑ i, ψ i (z.v1 i t) + ∑ i, ψ i (z.v2 i t)
    + ∑ j, r (z.w j t) - ∑ j, r (-z.ρ j t)
    - ∑ j, r' (-z.ρ j t) * z.ρ j t

/-- The reduced BEN functional. -/
noncomputable def actRed (X : ι → κ → ℝ) (ψ : ι → ℝ → ℝ) (r r' : ℝ → ℝ) (T : ℝ) (z : Path ι κ) : ℝ :=
  (∫ t in (0:ℝ)..T, lagRed X ψ r r' z t) + 1 / 2 * ∑ j, z.w j T ^ 2

/-- The pure-`ρ` test path `⟨0, 0, 0, z.ρ⟩`. -/
def rhoPath (z : Path ι κ) : Path ι κ := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, z.ρ⟩

lemma rhoPath_w (z : Path ι κ) (j : κ) (t : ℝ) : (rhoPath z).w j t = 0 := by
  simp [Path.w, prim, rhoPath]

lemma adm_rhoPath {z : Path ι κ} {T : ℝ} (h : z.Adm T) : (rhoPath z).Adm T :=
  ⟨fun _ => memLp_const 0, fun _ => memLp_const 0, fun _ => memLp_const 0, h.ρ⟩

/-- Adding `dAct z (rhoPath z)` to `act z` gives `actRed z`. -/
lemma act_add_dAct_rho {X : ι → κ → ℝ} {ψ ψ' : ι → ℝ → ℝ} {r r' : ℝ → ℝ} {cψ cr T L : ℝ}
    (hT : 0 < T) (hψ : ∀ i, SC (ψ i) (ψ' i) cψ) (hr : SC r r' cr)
    (hLr : ∀ a b, |r' a - r' b| ≤ L * |a - b|)
    {z : Path ι κ} (hz : z.Adm T) :
    act X ψ r T z + dAct X ψ' r' T z (rhoPath z) = actRed X ψ r r' T z := by
  have hlr : ∀ t, lag X ψ r z t + (dlag0 X ψ' r' z (rhoPath z) t + dcpl z (rhoPath z) t) =
      lagRed X ψ r r' z t := fun t => by
    simp only [lag, lagRed, dlag0, dcpl, BENP.bil, rhoPath_w]
    simp only [rhoPath, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero, zero_sub, zero_add]
    ring
  have h1 : IntervalIntegrable (lag X ψ r z) volume 0 T := ii_of hT (int_lag hψ hr hT hz)
  have h2 : IntervalIntegrable (fun t => dlag0 X ψ' r' z (rhoPath z) t + dcpl z (rhoPath z) t) volume 0 T := by
    have hrL : ML r' (-L) L := ml_of_lip hLr
    have s2 : ∀ i, MemLp (fun t => ∑ j, X i j * z.ρ j t) 2 (μT T) := fun i =>
      memLp_finsetSum _ fun j _ => (hz.ρ j).const_mul _
    have i1 : Integrable (fun t => BENP.bil X (fun i => z.v2 i t) (fun j => z.ρ j t)) (μT T) :=
      integrable_finsetSum _ fun i _ => (hz.v2 i).integrable_mul (s2 i)
    have i2 : Integrable (fun t => ∑ j, r' (-z.ρ j t) * z.ρ j t) (μT T) :=
      integrable_finsetSum _ fun j _ => (hrL.memLp (hz.ρ j).neg).integrable_mul (hz.ρ j)
    have i3 : Integrable (fun t => ∑ j, z.ρ j t * z.a j t) (μT T) :=
      integrable_finsetSum _ fun j _ => (hz.ρ j).integrable_mul (hz.a j)
    refine ii_of hT (((i1.neg.sub i2).sub i3).congr (Eventually.of_forall fun t => ?_))
    simp only [dlag0, dcpl, BENP.bil, rhoPath_w, Pi.sub_apply, Pi.neg_apply]
    simp only [rhoPath, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero, zero_sub, zero_add]
    ring
  simp only [act, dAct, actRed, rhoPath_w, mul_zero, Finset.sum_const_zero, add_zero]
  have e : (∫ t in (0:ℝ)..T, lag X ψ r z t) +
      (∫ t in (0:ℝ)..T, (dlag0 X ψ' r' z (rhoPath z) t + dcpl z (rhoPath z) t)) =
      ∫ t in (0:ℝ)..T, lagRed X ψ r r' z t := by
    rw [← intervalIntegral.integral_add h1 h2]
    exact integral_congr fun t _ => hlr t
  linarith

/-- If `dAct z (rhoPath z) = 0`, then `act z = actRed z`. -/
lemma act_eq_actRed {X : ι → κ → ℝ} {ψ ψ' : ι → ℝ → ℝ} {r r' : ℝ → ℝ} {cψ cr T L : ℝ}
    (hT : 0 < T) (hψ : ∀ i, SC (ψ i) (ψ' i) cψ) (hr : SC r r' cr)
    (hLr : ∀ a b, |r' a - r' b| ≤ L * |a - b|)
    {z : Path ι κ} (hz : z.Adm T) (hd : dAct X ψ' r' T z (rhoPath z) = 0) :
    act X ψ r T z = actRed X ψ r r' T z := by
  have h := act_add_dAct_rho (X := X) hT hψ hr hLr hz
  linarith

/-- For a gradient-flow path, `actRed z = 0`. -/
lemma actRed_flow {X : ι → κ → ℝ} {ψ ψ' : ι → ℝ → ℝ} {r r' : ℝ → ℝ} {cψ cr T L : ℝ}
    (hT : 0 < T) (hψ : ∀ i, SC (ψ i) (ψ' i) cψ) (hr : SC r r' cr)
    (hLr : ∀ a b, |r' a - r' b| ≤ L * |a - b|)
    {z : Path ι κ} (hf : Flow X ψ' r' T z) :
    actRed X ψ r r' T z = 0 := by
  have hd : dAct X ψ' r' T z (rhoPath z) = 0 := dAct_flow hT hf (adm_rhoPath hf.adm)
  rw [← act_eq_actRed hT hψ hr hLr hf.adm hd, ben_value hT hf]

/-- For a Galerkin critical point `z_K = cpath T yL yR`, `dAct z_K (rhoPath z_K) = 0`. -/
lemma dAct_cpath_rho {Kg : ℕ} {X : ι → κ → ℝ} {ψ : ℝ → ℝ} (hψ : Continuous (iteratedDeriv 1 ψ))
    {r' : ℝ → ℝ} (hr : Continuous r') {gR : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)}
    {T : ℝ} (hT : 0 < T) (hR : RPair T gR r') (ξ : ι → ℝ)
    {yL : ι → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)} {yR : κ → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)}
    (hc : Crit X (fun i => gL ψ T (ξ i)) gR yL yR) :
    dAct X (fun i v => iteratedDeriv 1 ψ v + ξ i) r' T (cpath T yL yR) (rhoPath (cpath T yL yR)) = 0 := by
  let ηL : ι → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) := fun _ => 0
  let ηR : κ → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) := fun j =>
    WithLp.toLp 2 (Sum.elim (fun _ => (0 : ℝ)) (Rc (yR j)))
  have hc' := crit_dAct hψ hr hT hR ξ hc ηL ηR
  have heq : cpath T ηL ηR = rhoPath (cpath T yL yR) := by
    have hW : ∀ j, Wc (ηR j) = 0 := fun j => by funext l; rfl
    have hA : ∀ j, Ac T (ηR j) = 0 := fun j => by simp [Ac, hW]
    have hR' : ∀ j, Rc (ηR j) = Rc (yR j) := fun j => by funext l; rfl
    have hL0 : ∀ i, Lc (ηL i) = 0 := fun _ => by funext l; rfl
    have hR0 : ∀ i, Rc (ηL i) = 0 := fun _ => by funext l; rfl
    have hser0 : ∀ t, ser T (0 : Fin Kg → ℝ) t = 0 := fun t => by simp [ser]
    unfold cpath rhoPath
    congr 1 <;> (funext _ _; simp [hA, hR0, hL0, hR', hser0])
  rwa [heq] at hc'

end Reduced

/-! ### Stability bound on `|actRed zK - actRed z|` -/

section Stability

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Integrated square norm of a path on `[0, T]`. -/
noncomputable def pathL2 (T : ℝ) (z : Path ι κ) : ℝ := ∫ t in (0:ℝ)..T, z.sq t

lemma pathL2_nonneg {T : ℝ} (hT : 0 < T) (z : Path ι κ) : 0 ≤ pathL2 T z :=
  intervalIntegral.integral_nonneg hT.le fun t _ => z.sq_nonneg' t

/-- Componentwise integral bounds from `pathL2`. -/
lemma pathL2_parts {T : ℝ} (hT : 0 < T) {z : Path ι κ} (hz : z.Adm T) :
    (∫ t in (0:ℝ)..T, ∑ j, z.w j t ^ 2) ≤ pathL2 T z ∧
    (∫ t in (0:ℝ)..T, ∑ i, z.v2 i t ^ 2) ≤ pathL2 T z ∧
    (∫ t in (0:ℝ)..T, ∑ i, z.v1 i t ^ 2) ≤ pathL2 T z ∧
    (∫ t in (0:ℝ)..T, ∑ j, z.ρ j t ^ 2) ≤ pathL2 T z := by
  have iw : IntervalIntegrable (fun t => ∑ j, z.w j t ^ 2) volume 0 T :=
    ii_of hT (integrable_finsetSum _ fun j _ => (memLp_prim hT (hz.a j)).integrable_sq)
  have iv2 : IntervalIntegrable (fun t => ∑ i, z.v2 i t ^ 2) volume 0 T :=
    ii_of hT (integrable_finsetSum _ fun i _ => (hz.v2 i).integrable_sq)
  have iv1 : IntervalIntegrable (fun t => ∑ i, z.v1 i t ^ 2) volume 0 T :=
    ii_of hT (integrable_finsetSum _ fun i _ => (hz.v1 i).integrable_sq)
  have iρ : IntervalIntegrable (fun t => ∑ j, z.ρ j t ^ 2) volume 0 T :=
    ii_of hT (integrable_finsetSum _ fun j _ => (hz.ρ j).integrable_sq)
  have isq : IntervalIntegrable z.sq volume 0 T := ii_of hT (Path.int_sq hT hz)
  refine ⟨intervalIntegral.integral_mono_on hT.le iw isq fun t _ => ?_,
    intervalIntegral.integral_mono_on hT.le iv2 isq fun t _ => ?_,
    intervalIntegral.integral_mono_on hT.le iv1 isq fun t _ => ?_,
    intervalIntegral.integral_mono_on hT.le iρ isq fun t _ => ?_⟩
  all_goals simp only [Path.sq]; linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ => sq_nonneg (z.w j t),
    Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (z.v2 i t),
    Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (z.v1 i t),
    Finset.sum_nonneg (s := Finset.univ) fun j _ => sq_nonneg (z.ρ j t)]

/-- Triangle inequality for `pathL2`: `pathL2 T zK ≤ 2 * pathL2 T (zK.sub z) + 2 * pathL2 T z`. -/
lemma pathL2_le_two_add {T : ℝ} (hT : 0 < T) {zK z : Path ι κ} (hK : zK.Adm T) (hz : z.Adm T) :
    pathL2 T zK ≤ 2 * pathL2 T (zK.sub z) + 2 * pathL2 T z := by
  have iK := ii_of hT (Path.int_sq hT hK)
  have iD := ii_of hT (Path.int_sq hT (hK.sub hz))
  have iz := ii_of hT (Path.int_sq hT hz)
  have hmono := intervalIntegral.integral_mono_on hT.le iK ((iD.const_mul 2).add (iz.const_mul 2)) fun t ht => ?_
  · rw [intervalIntegral.integral_add (iD.const_mul 2) (iz.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  · have hw : ∀ j, zK.w j t ^ 2 ≤ 2 * (zK.sub z).w j t ^ 2 + 2 * z.w j t ^ 2 := fun j => by
      rw [Path.w_sub hT hK hz j ht]; nlinarith [sq_nonneg (zK.w j t - 2 * z.w j t)]
    have h2 : ∀ a b : ℝ, a ^ 2 ≤ 2 * (a - b) ^ 2 + 2 * b ^ 2 := fun a b => by
      nlinarith [sq_nonneg (a - 2 * b)]
    have sw := Finset.sum_le_sum (s := Finset.univ) fun j _ => hw j
    have sv2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h2 (zK.v2 i t) (z.v2 i t)
    have sv1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h2 (zK.v1 i t) (z.v1 i t)
    have sρ := Finset.sum_le_sum (s := Finset.univ) fun j _ => h2 (zK.ρ j t) (z.ρ j t)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at sw sv2 sv1 sρ
    simp only [Path.sq]
    change _ ≤ 2 * (∑ j, (zK.sub z).w j t ^ 2 + ∑ i, (zK.v2 i t - z.v2 i t) ^ 2 +
      ∑ i, (zK.v1 i t - z.v1 i t) ^ 2 + ∑ j, (zK.ρ j t - z.ρ j t) ^ 2) + _
    linarith

/-- Helper: Cauchy–Schwarz on `∫_0^T ∑_τ |u_τ(t)| |v_τ(t)| dt` via AM-GM. -/
lemma int_sum_abs_mul_le {τ : Type*} [Fintype τ] {T : ℝ} (hT : 0 < T)
    {u v : τ → ℝ → ℝ} (hu : ∀ i, MemLp (u i) 2 (μT T)) (hv : ∀ i, MemLp (v i) 2 (μT T))
    {A B : ℝ} (hA : (∫ t in (0:ℝ)..T, ∑ i, u i t ^ 2) ≤ A)
    (hB : (∫ t in (0:ℝ)..T, ∑ i, v i t ^ 2) ≤ B)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) :
    (∫ t in (0:ℝ)..T, ∑ i, |u i t| * |v i t|) ≤ Real.sqrt (A * B) := by
  refine le_sqrt_mul_of_amgm hA0 hB0 fun r hr => ?_
  have iuv : IntervalIntegrable (fun t => ∑ i, |u i t| * |v i t|) volume 0 T :=
    ii_of hT (integrable_finsetSum _ fun i _ => (hu i).abs.integrable_mul (hv i).abs)
  have iu2 : IntervalIntegrable (fun t => ∑ i, u i t ^ 2) volume 0 T :=
    ii_of hT (integrable_finsetSum _ fun i _ => (hu i).integrable_sq)
  have iv2 : IntervalIntegrable (fun t => ∑ i, v i t ^ 2) volume 0 T :=
    ii_of hT (integrable_finsetSum _ fun i _ => (hv i).integrable_sq)
  have hmono := intervalIntegral.integral_mono_on hT.le iuv
    (((iu2.const_mul r).add (iv2.const_mul r⁻¹)).div_const 2) fun t _ => ?_
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_add (iu2.const_mul r) (iv2.const_mul r⁻¹),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    refine hmono.trans ?_
    have hr' : 0 ≤ r⁻¹ := inv_nonneg.2 hr.le
    nlinarith [mul_le_mul_of_nonneg_left hA hr.le, mul_le_mul_of_nonneg_left hB hr']
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => abs_mul_le_amgm hr (u i t) (v i t)
    simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    exact hsum

/-- Integrability of `lagRed` for admissible paths under Lipschitz derivatives. -/
lemma int_lagRed {X : ι → κ → ℝ} {ψ r r' : ℝ → ℝ} {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L) (ξ : ι → ℝ)
    (hdψ : ∀ u, HasDerivAt ψ (iteratedDeriv 1 ψ u) u)
    (hLψ : ∀ a b, |iteratedDeriv 1 ψ a - iteratedDeriv 1 ψ b| ≤ L * |a - b|)
    (hdr : ∀ u, HasDerivAt r (r' u) u)
    (hLr : ∀ a b, |r' a - r' b| ≤ L * |a - b|)
    {p : Path ι κ} (hp : p.Adm T) :
    IntervalIntegrable (lagRed X (fun i v => ψ v + ξ i * v) r r' p) volume 0 T := by
  have hw := fun j => memLp_prim hT (hp.a j)
  have hMLr : ML r' (-L) L := ml_of_lip hLr
  have s1 : ∀ i, MemLp (fun t => ∑ j, X i j * p.w j t) 2 (μT T) := fun i =>
    memLp_finsetSum _ fun j _ => (hw j).const_mul _
  have i1 : Integrable (fun t => BENP.bil X (fun i => p.v1 i t) (fun j => p.w j t)) (μT T) :=
    integrable_finsetSum _ fun i _ => (hp.v1 i).integrable_mul (s1 i)
  have i2 : Integrable (fun t => ∑ i, (ψ (p.v1 i t) + ξ i * p.v1 i t)) (μT T) :=
    integrable_finsetSum _ fun i _ =>
      (integrable_comp_of_lip hdψ hLψ hL (hp.v1 i)).add ((hp.v1 i).integrable one_le_two |>.const_mul (ξ i))
  have i3 : Integrable (fun t => ∑ i, (ψ (p.v2 i t) + ξ i * p.v2 i t)) (μT T) :=
    integrable_finsetSum _ fun i _ =>
      (integrable_comp_of_lip hdψ hLψ hL (hp.v2 i)).add ((hp.v2 i).integrable one_le_two |>.const_mul (ξ i))
  have i4 : Integrable (fun t => ∑ j, r (p.w j t)) (μT T) :=
    integrable_finsetSum _ fun j _ => integrable_comp_of_lip hdr hLr hL (hw j)
  have i5 : Integrable (fun t => ∑ j, r (-p.ρ j t)) (μT T) :=
    integrable_finsetSum _ fun j _ => integrable_comp_of_lip hdr hLr hL (hp.ρ j).neg
  have i6 : Integrable (fun t => ∑ j, r' (-p.ρ j t) * p.ρ j t) (μT T) :=
    integrable_finsetSum _ fun j _ => (hMLr.memLp (hp.ρ j).neg).integrable_mul (hp.ρ j)
  exact ii_of hT (((((i1.sub i2).add i3).add i4).sub i5).sub i6)

/-- Helper: `|∫_0^T (bil X u1 w1 - bil X u2 w2)|` bound via `OpB X s`. -/
lemma abs_int_bil_sub_le {X : ι → κ → ℝ} {T s : ℝ} (hT : 0 < T) (hs : 0 ≤ s) (hX : OpB X s)
    {u1 u2 : ι → ℝ → ℝ} {w1 w2 : κ → ℝ → ℝ}
    (hu1 : ∀ i, MemLp (u1 i) 2 (μT T)) (hu2 : ∀ i, MemLp (u2 i) 2 (μT T))
    (hw1 : ∀ j, MemLp (w1 j) 2 (μT T)) (hw2 : ∀ j, MemLp (w2 j) 2 (μT T))
    {Au Aw Du Dw : ℝ} (hAu0 : 0 ≤ Au) (hAw0 : 0 ≤ Aw) (hDu0 : 0 ≤ Du) (hDw0 : 0 ≤ Dw)
    (hAu : (∫ t in (0:ℝ)..T, ∑ i, u2 i t ^ 2) ≤ Au)
    (hAw : (∫ t in (0:ℝ)..T, ∑ j, w1 j t ^ 2) ≤ Aw)
    (hDu : (∫ t in (0:ℝ)..T, ∑ i, (u1 i t - u2 i t) ^ 2) ≤ Du)
    (hDw : (∫ t in (0:ℝ)..T, ∑ j, (w1 j t - w2 j t) ^ 2) ≤ Dw) :
    |∫ t in (0:ℝ)..T, (BENP.bil X (fun i => u1 i t) (fun j => w1 j t) -
      BENP.bil X (fun i => u2 i t) (fun j => w2 j t))| ≤
    s * (Real.sqrt (Du * Aw) + Real.sqrt (Au * Dw)) := by
  have mem_sqrt : ∀ {f : ℝ → ℝ}, Integrable f (μT T) → (∀ t, 0 ≤ f t) →
      MemLp (fun t => Real.sqrt (f t)) 2 (μT T) := fun hf h0 =>
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).2
      (hf.congr (Eventually.of_forall fun t => (Real.sq_sqrt (h0 t)).symm))
  have m1 := mem_sqrt (integrable_finsetSum Finset.univ fun i _ => ((hu1 i).sub (hu2 i)).integrable_sq)
    fun t => Finset.sum_nonneg fun i _ => sq_nonneg _
  have m2 := mem_sqrt (integrable_finsetSum Finset.univ fun j _ => (hw1 j).integrable_sq)
    fun t => Finset.sum_nonneg fun j _ => sq_nonneg _
  have m3 := mem_sqrt (integrable_finsetSum Finset.univ fun i _ => (hu2 i).integrable_sq)
    fun t => Finset.sum_nonneg fun i _ => sq_nonneg _
  have m4 := mem_sqrt (integrable_finsetSum Finset.univ fun j _ => ((hw1 j).sub (hw2 j)).integrable_sq)
    fun t => Finset.sum_nonneg fun j _ => sq_nonneg _
  have ib1 : IntervalIntegrable (fun t => BENP.bil X (fun i => u1 i t) (fun j => w1 j t)) volume 0 T :=
    ii_of hT (integrable_finsetSum _ fun i _ =>
      (hu1 i).integrable_mul (memLp_finsetSum _ fun j _ => (hw1 j).const_mul _))
  have ib2 : IntervalIntegrable (fun t => BENP.bil X (fun i => u2 i t) (fun j => w2 j t)) volume 0 T :=
    ii_of hT (integrable_finsetSum _ fun i _ =>
      (hu2 i).integrable_mul (memLp_finsetSum _ fun j _ => (hw2 j).const_mul _))
  have i12 : IntervalIntegrable (fun t => s * (Real.sqrt (∑ i, (u1 i t - u2 i t) ^ 2) *
      Real.sqrt (∑ j, w1 j t ^ 2))) volume 0 T :=
    (ii_of hT (m1.integrable_mul m2)).const_mul s
  have i34 : IntervalIntegrable (fun t => s * (Real.sqrt (∑ i, u2 i t ^ 2) *
      Real.sqrt (∑ j, (w1 j t - w2 j t) ^ 2))) volume 0 T :=
    (ii_of hT (m3.integrable_mul m4)).const_mul s
  have hpt : ∀ t ∈ Icc 0 T,
      |BENP.bil X (fun i => u1 i t) (fun j => w1 j t) - BENP.bil X (fun i => u2 i t) (fun j => w2 j t)| ≤
      s * (Real.sqrt (∑ i, (u1 i t - u2 i t) ^ 2) * Real.sqrt (∑ j, w1 j t ^ 2)) +
      s * (Real.sqrt (∑ i, u2 i t ^ 2) * Real.sqrt (∑ j, (w1 j t - w2 j t) ^ 2)) := fun t _ => by
    have hsplit : BENP.bil X (fun i => u1 i t) (fun j => w1 j t) -
        BENP.bil X (fun i => u2 i t) (fun j => w2 j t) =
        BENP.bil X (fun i => u1 i t - u2 i t) (fun j => w1 j t) +
        BENP.bil X (fun i => u2 i t) (fun j => w1 j t - w2 j t) := by
      unfold BENP.bil
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ j, X i j * (w1 j t - w2 j t) = (∑ j, X i j * w1 j t) - ∑ j, X i j * w2 j t := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have hb := hX (fun i => u1 i t - u2 i t) (fun j => w1 j t)
      have h1 : |BENP.bil X (fun i => u1 i t - u2 i t) (fun j => w1 j t)| ≤
          Real.sqrt (s ^ 2 * (∑ i, (u1 i t - u2 i t) ^ 2) * ∑ j, w1 j t ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hb
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs, mul_assoc] at h1
      exact h1
    · have hb := hX (fun i => u2 i t) (fun j => w1 j t - w2 j t)
      have h1 : |BENP.bil X (fun i => u2 i t) (fun j => w1 j t - w2 j t)| ≤
          Real.sqrt (s ^ 2 * (∑ i, u2 i t ^ 2) * ∑ j, (w1 j t - w2 j t) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hb
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs, mul_assoc] at h1
      exact h1
  have h1 := (intervalIntegral.abs_integral_le_integral_abs hT.le).trans
    (intervalIntegral.integral_mono_on hT.le (ib1.sub ib2).abs (i12.add i34) hpt)
  rw [intervalIntegral.integral_add i12 i34, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← mul_add] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hs)
  · have hcs := int_sum_abs_mul_le (τ := Unit) hT (u := fun _ => fun t => Real.sqrt (∑ i, (u1 i t - u2 i t) ^ 2))
      (v := fun _ => fun t => Real.sqrt (∑ j, w1 j t ^ 2)) (fun _ => m1) (fun _ => m2)
      (by simpa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] using hDu)
      (by simpa [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)] using hAw) hDu0 hAw0
    simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hcs
  · have hcs := int_sum_abs_mul_le (τ := Unit) hT (u := fun _ => fun t => Real.sqrt (∑ i, u2 i t ^ 2))
      (v := fun _ => fun t => Real.sqrt (∑ j, (w1 j t - w2 j t) ^ 2)) (fun _ => m3) (fun _ => m4)
      (by simpa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] using hAu)
      (by simpa [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)] using hDw) hAu0 hDw0
    simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hcs

/-- Helper: bound on `∫_0^T ∑_τ (c + L * (|a_i| + |b_i|) + |d_i|) * |e_i| dt`. -/
lemma int_quad_gen_le {τ : Type*} [Fintype τ] {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (c : ℝ) (hc : 0 ≤ c) (a b e : τ → ℝ → ℝ) (d : τ → ℝ)
    (ha : ∀ i, MemLp (a i) 2 (μT T)) (hb : ∀ i, MemLp (b i) 2 (μT T)) (he : ∀ i, MemLp (e i) 2 (μT T))
    {Aa Ab Ae Md : ℝ} (hAa0 : 0 ≤ Aa) (hAb0 : 0 ≤ Ab) (hAe0 : 0 ≤ Ae) (hMd0 : 0 ≤ Md)
    (hAa : (∫ t in (0:ℝ)..T, ∑ i, a i t ^ 2) ≤ Aa)
    (hAb : (∫ t in (0:ℝ)..T, ∑ i, b i t ^ 2) ≤ Ab)
    (hAe : (∫ t in (0:ℝ)..T, ∑ i, e i t ^ 2) ≤ Ae)
    (hMd : ∑ i, d i ^ 2 ≤ Md) :
    (∫ t in (0:ℝ)..T, ∑ i, (c + L * (|a i t| + |b i t|) + |d i|) * |e i t|) ≤
    c * Real.sqrt (T * Fintype.card τ * Ae)
    + L * Real.sqrt ((2 * Aa + 2 * Ab) * Ae)
    + Real.sqrt (T * Md * Ae) := by
  have i1' : IntervalIntegrable (fun t => ∑ i, |(1 : ℝ)| * |e i t|) volume 0 T :=
    ii_of hT (integrable_finsetSum _ fun i _ => ((he i).abs.integrable one_le_two).const_mul |(1:ℝ)|)
  have i2 : IntervalIntegrable (fun t => ∑ i, |(|a i t| + |b i t|)| * |e i t|) volume 0 T :=
    ii_of hT (integrable_finsetSum _ fun i _ => ((ha i).abs.add (hb i).abs).abs.integrable_mul (he i).abs)
  have i3 : IntervalIntegrable (fun t => ∑ i, |d i| * |e i t|) volume 0 T :=
    ii_of hT (integrable_finsetSum _ fun i _ => ((he i).abs.integrable one_le_two).const_mul |d i|)
  have heq : (∫ t in (0:ℝ)..T, ∑ i, (c + L * (|a i t| + |b i t|) + |d i|) * |e i t|) =
      c * (∫ t in (0:ℝ)..T, ∑ i, |(1 : ℝ)| * |e i t|)
      + L * (∫ t in (0:ℝ)..T, ∑ i, |(|a i t| + |b i t|)| * |e i t|)
      + (∫ t in (0:ℝ)..T, ∑ i, |d i| * |e i t|) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1'.const_mul c) (i2.const_mul L),
      ← intervalIntegral.integral_add ((i1'.const_mul c).add (i2.const_mul L)) i3]
    refine integral_congr fun t _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_one, abs_of_nonneg (add_nonneg (abs_nonneg (a i t)) (abs_nonneg (b i t)))]; ring
  rw [heq]
  have b1 : (∫ t in (0:ℝ)..T, ∑ i, |(1 : ℝ)| * |e i t|) ≤ Real.sqrt (T * Fintype.card τ * Ae) := by
    refine int_sum_abs_mul_le hT (u := fun _ _ => (1 : ℝ)) (v := e) (fun _ => memLp_const 1) he ?_ hAe
      (by positivity) hAe0
    simp [intervalIntegral.integral_const, smul_eq_mul]
  have b2 : (∫ t in (0:ℝ)..T, ∑ i, |(|a i t| + |b i t|)| * |e i t|) ≤ Real.sqrt ((2 * Aa + 2 * Ab) * Ae) := by
    refine int_sum_abs_mul_le hT (u := fun i t => |a i t| + |b i t|) (v := e)
      (fun i => (ha i).abs.add (hb i).abs) he ?_ hAe (by positivity) hAe0
    have ia2 : IntervalIntegrable (fun t => ∑ i, a i t ^ 2) volume 0 T :=
      ii_of hT (integrable_finsetSum _ fun i _ => (ha i).integrable_sq)
    have ib2 : IntervalIntegrable (fun t => ∑ i, b i t ^ 2) volume 0 T :=
      ii_of hT (integrable_finsetSum _ fun i _ => (hb i).integrable_sq)
    have iab : IntervalIntegrable (fun t => ∑ i, (|a i t| + |b i t|) ^ 2) volume 0 T :=
      ii_of hT (integrable_finsetSum _ fun i _ => ((ha i).abs.add (hb i).abs).integrable_sq)
    have hm := intervalIntegral.integral_mono_on hT.le iab ((ia2.const_mul 2).add (ib2.const_mul 2)) fun t _ => by
      have : ∑ i, (|a i t| + |b i t|) ^ 2 ≤ ∑ i, (2 * a i t ^ 2 + 2 * b i t ^ 2) :=
        Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (|a i t| - |b i t|), sq_abs (a i t), sq_abs (b i t)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at this
      exact this
    rw [intervalIntegral.integral_add (ia2.const_mul 2) (ib2.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    linarith
  have b3 : (∫ t in (0:ℝ)..T, ∑ i, |d i| * |e i t|) ≤ Real.sqrt (T * Md * Ae) := by
    refine int_sum_abs_mul_le hT (u := fun i _ => d i) (v := e) (fun i => memLp_const (d i)) he ?_ hAe
      (by positivity) hAe0
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hMd hT.le
  nlinarith [mul_le_mul_of_nonneg_left b1 hc, mul_le_mul_of_nonneg_left b2 hL]

/-- **Core stability bound for `|actRed zK|` when `z` is a gradient-flow path (`actRed z = 0`)**:
every term is controlled by `√(pathL2 T (zK.sub z))` and `√(∑ (wK(T) - w(T))^2)`. -/
theorem abs_actRed_le_of_flow {X : ι → κ → ℝ} {ψ r r' : ℝ → ℝ} {T s L : ℝ}
    (hT : 0 < T) (hs : 0 ≤ s) (hL : 0 ≤ L) (hX : OpB X s)
    (ξ : ι → ℝ)
    (hdψ : ∀ u, HasDerivAt ψ (iteratedDeriv 1 ψ u) u)
    (hLψ : ∀ a b, |iteratedDeriv 1 ψ a - iteratedDeriv 1 ψ b| ≤ L * |a - b|)
    (hdr : ∀ u, HasDerivAt r (r' u) u)
    (hLr : ∀ a b, |r' a - r' b| ≤ L * |a - b|)
    {zK z : Path ι κ} (hK : zK.Adm T) (hz : z.Adm T)
    (hv12 : z.v1 = z.v2) (hρw : ∀ j t, z.ρ j t = -z.w j t)
    (hact0 : actRed X (fun i v => ψ v + ξ i * v) r r' T z = 0)
    {D E DT ET Mξ : ℝ} (hD0 : 0 ≤ D) (hE0 : 0 ≤ E) (hDT0 : 0 ≤ DT) (hET0 : 0 ≤ ET) (hMξ0 : 0 ≤ Mξ)
    (hD : pathL2 T (zK.sub z) ≤ D) (hE : pathL2 T z ≤ E)
    (hDT : ∑ j, (zK.w j T - z.w j T) ^ 2 ≤ DT) (hET : ∑ j, z.w j T ^ 2 ≤ ET)
    (hξ : ∑ i, ξ i ^ 2 ≤ Mξ) :
    |actRed X (fun i v => ψ v + ξ i * v) r r' T zK| ≤
      s * (Real.sqrt (D * (2 * D + 2 * E)) + Real.sqrt (E * D))
      + 2 * (|iteratedDeriv 1 ψ 0| * Real.sqrt (T * Fintype.card ι * D)
          + L * Real.sqrt (4 * (2 * D + 2 * E) * D)
          + Real.sqrt (T * Mξ * D))
      + 2 * (|r' 0| * Real.sqrt (T * Fintype.card κ * D)
          + L * Real.sqrt (4 * (2 * D + 2 * E) * D))
      + (|r' 0| * Real.sqrt (T * Fintype.card κ * D)
          + L * Real.sqrt ((4 * D + 6 * E) * D))
      + 1 / 2 * Real.sqrt ((2 * DT + 8 * ET) * DT) := by
  have hE_K : pathL2 T zK ≤ 2 * D + 2 * E := (pathL2_le_two_add hT hK hz).trans (by linarith)
  have hEK0 : 0 ≤ 2 * D + 2 * E := by positivity
  obtain ⟨hwD, hv2D, hv1D, hρD⟩ := pathL2_parts hT (hK.sub hz)
  obtain ⟨hwK, hv2K, hv1K, hρK⟩ := pathL2_parts hT hK
  obtain ⟨hwz, hv2z, hv1z, hρz⟩ := pathL2_parts hT hz
  have hwK_m := fun j => memLp_prim hT (hK.a j)
  have hwz_m := fun j => memLp_prim hT (hz.a j)
  have hwD_m := fun j => memLp_prim hT ((hK.sub hz).a j)
  have hMLr : ML r' (-L) L := ml_of_lip hLr
  conv_lhs => rw [← sub_zero (actRed X (fun i v => ψ v + ξ i * v) r r' T zK), ← hact0]
  unfold actRed
  have iK := int_lagRed (X := X) hT hL ξ hdψ hLψ hdr hLr hK
  have iz := int_lagRed (X := X) hT hL ξ hdψ hLψ hdr hLr hz
  -- Split `actRed zK - actRed z` into 5 integrals + terminal term
  have hterm : |1 / 2 * ∑ j, (zK.w j T ^ 2 - z.w j T ^ 2)| ≤ 1 / 2 * Real.sqrt ((2 * DT + 8 * ET) * DT) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 : |∑ j, (zK.w j T ^ 2 - z.w j T ^ 2)| ≤ ∑ j, |zK.w j T + z.w j T| * |zK.w j T - z.w j T| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← abs_mul, sq_sub_sq]
    refine h1.trans (le_sqrt_mul_of_amgm (by positivity) hDT0 fun r hr => ?_)
    have h2 : ∑ j, |zK.w j T + z.w j T| * |zK.w j T - z.w j T| ≤
        (r * ∑ j, (zK.w j T + z.w j T) ^ 2 + r⁻¹ * ∑ j, (zK.w j T - z.w j T) ^ 2) / 2 := by
      have := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        abs_mul_le_amgm hr (zK.w j T + z.w j T) (zK.w j T - z.w j T)
      simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum] at this
      exact this
    have h3 : ∑ j, (zK.w j T + z.w j T) ^ 2 ≤ 2 * DT + 8 * ET := by
      have : ∑ j, (zK.w j T + z.w j T) ^ 2 ≤ ∑ j, (2 * (zK.w j T - z.w j T) ^ 2 + 8 * z.w j T ^ 2) :=
        Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (zK.w j T - 3 * z.w j T)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at this
      linarith
    have hr' : 0 ≤ r⁻¹ := inv_nonneg.2 hr.le
    nlinarith [mul_le_mul_of_nonneg_left h3 hr.le, mul_le_mul_of_nonneg_left hDT hr']
  -- Integrability of the 4 difference terms
  have it1 : IntervalIntegrable (fun t => BENP.bil X (fun i => zK.v1 i t) (fun j => zK.w j t) -
      BENP.bil X (fun i => z.v1 i t) (fun j => z.w j t)) volume 0 T :=
    (ii_of hT (integrable_finsetSum _ fun i _ =>
      (hK.v1 i).integrable_mul (memLp_finsetSum _ fun j _ => (hwK_m j).const_mul _))).sub
    (ii_of hT (integrable_finsetSum _ fun i _ =>
      (hz.v1 i).integrable_mul (memLp_finsetSum _ fun j _ => (hwz_m j).const_mul _)))
  have it2 : IntervalIntegrable (fun t => ∑ i, ((ψ (zK.v2 i t) - ψ (zK.v1 i t)) +
      ξ i * (zK.v2 i t - zK.v1 i t))) volume 0 T :=
    ii_of hT (integrable_finsetSum _ fun i _ =>
      ((integrable_comp_of_lip hdψ hLψ hL (hK.v2 i)).sub (integrable_comp_of_lip hdψ hLψ hL (hK.v1 i))).add
        (((hK.v2 i).sub (hK.v1 i)).integrable one_le_two |>.const_mul (ξ i)))
  have it3 : IntervalIntegrable (fun t => ∑ j, (r (zK.w j t) - r (-zK.ρ j t))) volume 0 T :=
    ii_of hT (integrable_finsetSum _ fun j _ =>
      (integrable_comp_of_lip hdr hLr hL (hwK_m j)).sub (integrable_comp_of_lip hdr hLr hL (hK.ρ j).neg))
  have it4 : IntervalIntegrable (fun t => ∑ j, ((-zK.ρ j t) * r' (-zK.ρ j t) - (-z.ρ j t) * r' (-z.ρ j t)))
      volume 0 T :=
    ii_of hT (integrable_finsetSum _ fun j _ =>
      ((hK.ρ j).neg.integrable_mul (hMLr.memLp (hK.ρ j).neg)).sub
        ((hz.ρ j).neg.integrable_mul (hMLr.memLp (hz.ρ j).neg)))
  -- Equality of `lagRed zK - lagRed z` with the sum of the 4 terms
  have hlag_eq : ∀ t, lagRed X (fun i v => ψ v + ξ i * v) r r' zK t -
      lagRed X (fun i v => ψ v + ξ i * v) r r' z t =
      (BENP.bil X (fun i => zK.v1 i t) (fun j => zK.w j t) - BENP.bil X (fun i => z.v1 i t) (fun j => z.w j t))
      + (∑ i, ((ψ (zK.v2 i t) - ψ (zK.v1 i t)) + ξ i * (zK.v2 i t - zK.v1 i t)))
      + (∑ j, (r (zK.w j t) - r (-zK.ρ j t)))
      + (∑ j, ((-zK.ρ j t) * r' (-zK.ρ j t) - (-z.ρ j t) * r' (-z.ρ j t))) := fun t => by
    have hz_psi : -∑ i, (ψ (z.v1 i t) + ξ i * z.v1 i t) + ∑ i, (ψ (z.v2 i t) + ξ i * z.v2 i t) = 0 := by
      rw [hv12]; ring
    have hz_r : ∑ j, r (z.w j t) - ∑ j, r (-z.ρ j t) = 0 := by
      have : ∑ j, r (-z.ρ j t) = ∑ j, r (z.w j t) := Finset.sum_congr rfl fun j _ => by rw [hρw, neg_neg]
      rw [this, sub_self]
    have hpsi : -∑ i, (ψ (zK.v1 i t) + ξ i * zK.v1 i t) + ∑ i, (ψ (zK.v2 i t) + ξ i * zK.v2 i t) =
        ∑ i, ((ψ (zK.v2 i t) - ψ (zK.v1 i t)) + ξ i * (zK.v2 i t - zK.v1 i t)) := by
      rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hr1 : ∑ j, r (zK.w j t) - ∑ j, r (-zK.ρ j t) = ∑ j, (r (zK.w j t) - r (-zK.ρ j t)) :=
      (Finset.sum_sub_distrib _ _).symm
    have hr2 : -(∑ j, r' (-zK.ρ j t) * zK.ρ j t) - (-(∑ j, r' (-z.ρ j t) * z.ρ j t)) =
        ∑ j, ((-zK.ρ j t) * r' (-zK.ρ j t) - (-z.ρ j t) * r' (-z.ρ j t)) := by
      rw [neg_sub_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    unfold lagRed
    linarith
  have hsplit : ((∫ t in (0:ℝ)..T, lagRed X (fun i v => ψ v + ξ i * v) r r' zK t) + 1 / 2 * ∑ j, zK.w j T ^ 2) -
      ((∫ t in (0:ℝ)..T, lagRed X (fun i v => ψ v + ξ i * v) r r' z t) + 1 / 2 * ∑ j, z.w j T ^ 2) =
      (∫ t in (0:ℝ)..T, (BENP.bil X (fun i => zK.v1 i t) (fun j => zK.w j t) -
          BENP.bil X (fun i => z.v1 i t) (fun j => z.w j t)))
      + (∫ t in (0:ℝ)..T, ∑ i, ((ψ (zK.v2 i t) - ψ (zK.v1 i t)) + ξ i * (zK.v2 i t - zK.v1 i t)))
      + (∫ t in (0:ℝ)..T, ∑ j, (r (zK.w j t) - r (-zK.ρ j t)))
      + (∫ t in (0:ℝ)..T, ∑ j, ((-zK.ρ j t) * r' (-zK.ρ j t) - (-z.ρ j t) * r' (-z.ρ j t)))
      + 1 / 2 * ∑ j, (zK.w j T ^ 2 - z.w j T ^ 2) := by
    have e1 : (∫ t in (0:ℝ)..T, lagRed X (fun i v => ψ v + ξ i * v) r r' zK t) -
        (∫ t in (0:ℝ)..T, lagRed X (fun i v => ψ v + ξ i * v) r r' z t) =
        ∫ t in (0:ℝ)..T, (lagRed X (fun i v => ψ v + ξ i * v) r r' zK t -
          lagRed X (fun i v => ψ v + ξ i * v) r r' z t) := (intervalIntegral.integral_sub iK iz).symm
    have e2 : (∫ t in (0:ℝ)..T, (lagRed X (fun i v => ψ v + ξ i * v) r r' zK t -
          lagRed X (fun i v => ψ v + ξ i * v) r r' z t)) =
        (∫ t in (0:ℝ)..T, (BENP.bil X (fun i => zK.v1 i t) (fun j => zK.w j t) -
            BENP.bil X (fun i => z.v1 i t) (fun j => z.w j t)))
        + (∫ t in (0:ℝ)..T, ∑ i, ((ψ (zK.v2 i t) - ψ (zK.v1 i t)) + ξ i * (zK.v2 i t - zK.v1 i t)))
        + (∫ t in (0:ℝ)..T, ∑ j, (r (zK.w j t) - r (-zK.ρ j t)))
        + (∫ t in (0:ℝ)..T, ∑ j, ((-zK.ρ j t) * r' (-zK.ρ j t) - (-z.ρ j t) * r' (-z.ρ j t))) := by
      rw [← intervalIntegral.integral_add it1 it2, ← intervalIntegral.integral_add (it1.add it2) it3,
        ← intervalIntegral.integral_add ((it1.add it2).add it3) it4]
      exact integral_congr fun t _ => hlag_eq t
    rw [Finset.sum_sub_distrib]
    linarith
  -- Bound each of the 4 integrals separately!
  have hI1 : |∫ t in (0:ℝ)..T, (BENP.bil X (fun i => zK.v1 i t) (fun j => zK.w j t) -
      BENP.bil X (fun i => z.v1 i t) (fun j => z.w j t))| ≤
      s * (Real.sqrt (D * (2 * D + 2 * E)) + Real.sqrt (E * D)) := by
    have hDw' : (∫ t in (0:ℝ)..T, ∑ j, (zK.w j t - z.w j t) ^ 2) ≤ D := by
      have e : (∫ t in (0:ℝ)..T, ∑ j, (zK.w j t - z.w j t) ^ 2) =
          ∫ t in (0:ℝ)..T, ∑ j, (zK.sub z).w j t ^ 2 :=
        integral_congr fun t ht => Finset.sum_congr rfl fun j _ => by
          rw [uIcc_of_le hT.le] at ht; rw [Path.w_sub hT hK hz j ht]
      rw [e]; exact hwD.trans hD
    exact abs_int_bil_sub_le hT hs hX hK.v1 hz.v1 hwK_m hwz_m hE0 hEK0 hD0 hD0
      (hv1z.trans hE) (hwK.trans hE_K) (hv1D.trans hD) hDw'
  have hI2 : |∫ t in (0:ℝ)..T, ∑ i, ((ψ (zK.v2 i t) - ψ (zK.v1 i t)) + ξ i * (zK.v2 i t - zK.v1 i t))| ≤
      2 * (|iteratedDeriv 1 ψ 0| * Real.sqrt (T * Fintype.card ι * D)
        + L * Real.sqrt (4 * (2 * D + 2 * E) * D) + Real.sqrt (T * Mξ * D)) := by
    have i2a : IntervalIntegrable (fun t => ∑ i, (|iteratedDeriv 1 ψ 0| + L * (|zK.v2 i t| + |zK.v1 i t|) + |ξ i|) *
        |zK.v2 i t - z.v2 i t|) volume 0 T :=
      ii_of hT (integrable_finsetSum _ fun i _ =>
        (((memLp_const _).add (((hK.v2 i).abs.add (hK.v1 i).abs).const_mul L)).add (memLp_const _)).integrable_mul
          ((hK.v2 i).sub (hz.v2 i)).abs)
    have i2b : IntervalIntegrable (fun t => ∑ i, (|iteratedDeriv 1 ψ 0| + L * (|zK.v2 i t| + |zK.v1 i t|) + |ξ i|) *
        |zK.v1 i t - z.v1 i t|) volume 0 T :=
      ii_of hT (integrable_finsetSum _ fun i _ =>
        (((memLp_const _).add (((hK.v2 i).abs.add (hK.v1 i).abs).const_mul L)).add (memLp_const _)).integrable_mul
          ((hK.v1 i).sub (hz.v1 i)).abs)
    have hm := (intervalIntegral.abs_integral_le_integral_abs hT.le).trans
      (intervalIntegral.integral_mono_on hT.le it2.abs (i2a.add i2b) fun t _ => by
        rw [← Finset.sum_add_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        have h1 := abs_sub_le_of_lip hdψ hLψ hL (zK.v2 i t) (zK.v1 i t)
        have h2 : |zK.v2 i t - zK.v1 i t| ≤ |zK.v2 i t - z.v2 i t| + |zK.v1 i t - z.v1 i t| := by
          have : zK.v2 i t - zK.v1 i t = (zK.v2 i t - z.v2 i t) - (zK.v1 i t - z.v1 i t) := by rw [hv12]; ring
          rw [this]; exact abs_sub _ _
        have h3 : |(ψ (zK.v2 i t) - ψ (zK.v1 i t)) + ξ i * (zK.v2 i t - zK.v1 i t)| ≤
            (|iteratedDeriv 1 ψ 0| + L * (|zK.v2 i t| + |zK.v1 i t|) + |ξ i|) * |zK.v2 i t - zK.v1 i t| := by
          have := (abs_add_le (ψ (zK.v2 i t) - ψ (zK.v1 i t)) (ξ i * (zK.v2 i t - zK.v1 i t))).trans
            (by rw [abs_mul])
          linarith
        have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        linarith)
    rw [intervalIntegral.integral_add i2a i2b] at hm
    have ba := int_quad_gen_le hT hL |iteratedDeriv 1 ψ 0| (abs_nonneg _) zK.v2 zK.v1
      (fun i t => zK.v2 i t - z.v2 i t) ξ hK.v2 hK.v1 (fun i => (hK.v2 i).sub (hz.v2 i))
      hEK0 hEK0 hD0 hMξ0 (hv2K.trans hE_K) (hv1K.trans hE_K) (hv2D.trans hD) hξ
    have bb := int_quad_gen_le hT hL |iteratedDeriv 1 ψ 0| (abs_nonneg _) zK.v2 zK.v1
      (fun i t => zK.v1 i t - z.v1 i t) ξ hK.v2 hK.v1 (fun i => (hK.v1 i).sub (hz.v1 i))
      hEK0 hEK0 hD0 hMξ0 (hv2K.trans hE_K) (hv1K.trans hE_K) (hv1D.trans hD) hξ
    have e4 : 2 * (2 * D + 2 * E) + 2 * (2 * D + 2 * E) = 4 * (2 * D + 2 * E) := by ring
    rw [e4] at ba bb
    linarith
  have hI3 : |∫ t in (0:ℝ)..T, ∑ j, (r (zK.w j t) - r (-zK.ρ j t))| ≤
      2 * (|r' 0| * Real.sqrt (T * Fintype.card κ * D) + L * Real.sqrt (4 * (2 * D + 2 * E) * D)) := by
    have i3a : IntervalIntegrable (fun t => ∑ j, (|r' 0| + L * (|zK.w j t| + |zK.ρ j t|) + |(0:ℝ)|) *
        |(zK.sub z).w j t|) volume 0 T :=
      ii_of hT (integrable_finsetSum _ fun j _ =>
        (((memLp_const _).add (((hwK_m j).abs.add (hK.ρ j).abs).const_mul L)).add (memLp_const _)).integrable_mul
          (hwD_m j).abs)
    have i3b : IntervalIntegrable (fun t => ∑ j, (|r' 0| + L * (|zK.w j t| + |zK.ρ j t|) + |(0:ℝ)|) *
        |zK.ρ j t - z.ρ j t|) volume 0 T :=
      ii_of hT (integrable_finsetSum _ fun j _ =>
        (((memLp_const _).add (((hwK_m j).abs.add (hK.ρ j).abs).const_mul L)).add (memLp_const _)).integrable_mul
          ((hK.ρ j).sub (hz.ρ j)).abs)
    have hm := (intervalIntegral.abs_integral_le_integral_abs hT.le).trans
      (intervalIntegral.integral_mono_on hT.le it3.abs (i3a.add i3b) fun t ht => by
        rw [← Finset.sum_add_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        have h1 := abs_sub_le_of_lip hdr hLr hL (zK.w j t) (-zK.ρ j t)
        rw [abs_neg] at h1
        have h2 : |zK.w j t - -zK.ρ j t| ≤ |(zK.sub z).w j t| + |zK.ρ j t - z.ρ j t| := by
          have : zK.w j t - -zK.ρ j t = (zK.sub z).w j t + (zK.ρ j t - z.ρ j t) := by
            rw [Path.w_sub hT hK hz j ht, hρw]; ring
          rw [this]; exact abs_add_le _ _
        have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        simp only [abs_zero, add_zero]
        linarith)
    rw [intervalIntegral.integral_add i3a i3b] at hm
    have ba := int_quad_gen_le hT hL |r' 0| (abs_nonneg _) zK.w zK.ρ (zK.sub z).w (fun _ => 0)
      hwK_m hK.ρ hwD_m hEK0 hEK0 hD0 le_rfl (hwK.trans hE_K) (hρK.trans hE_K) (hwD.trans hD) (by simp)
    have bb := int_quad_gen_le hT hL |r' 0| (abs_nonneg _) zK.w zK.ρ (fun j t => zK.ρ j t - z.ρ j t) (fun _ => 0)
      hwK_m hK.ρ (fun j => (hK.ρ j).sub (hz.ρ j)) hEK0 hEK0 hD0 le_rfl
      (hwK.trans hE_K) (hρK.trans hE_K) (hρD.trans hD) (by simp)
    simp only [mul_zero, zero_mul, Real.sqrt_zero, add_zero] at ba bb
    have e4 : 2 * (2 * D + 2 * E) + 2 * (2 * D + 2 * E) = 4 * (2 * D + 2 * E) := by ring
    rw [e4] at ba bb
    linarith
  have hI4 : |∫ t in (0:ℝ)..T, ∑ j, ((-zK.ρ j t) * r' (-zK.ρ j t) - (-z.ρ j t) * r' (-z.ρ j t))| ≤
      |r' 0| * Real.sqrt (T * Fintype.card κ * D) + L * Real.sqrt ((4 * D + 6 * E) * D) := by
    have i4 : IntervalIntegrable (fun t => ∑ j, (|r' 0| + L * (|zK.ρ j t| + |z.ρ j t|) + |(0:ℝ)|) *
        |zK.ρ j t - z.ρ j t|) volume 0 T :=
      ii_of hT (integrable_finsetSum _ fun j _ =>
        (((memLp_const _).add (((hK.ρ j).abs.add (hz.ρ j).abs).const_mul L)).add (memLp_const _)).integrable_mul
          ((hK.ρ j).sub (hz.ρ j)).abs)
    have hm := (intervalIntegral.abs_integral_le_integral_abs hT.le).trans
      (intervalIntegral.integral_mono_on hT.le it4.abs i4 fun t _ => by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        have h1 := abs_mul_deriv_sub_le hLr (-zK.ρ j t) (-z.ρ j t)
        simpa only [abs_neg, neg_sub_neg, abs_sub_comm (z.ρ j t) (zK.ρ j t), abs_zero, add_zero] using h1)
    have b4 := int_quad_gen_le hT hL |r' 0| (abs_nonneg _) zK.ρ z.ρ (fun j t => zK.ρ j t - z.ρ j t) (fun _ => 0)
      hK.ρ hz.ρ (fun j => (hK.ρ j).sub (hz.ρ j)) hEK0 hE0 hD0 le_rfl
      (hρK.trans hE_K) (hρz.trans hE) (hρD.trans hD) (by simp)
    simp only [mul_zero, zero_mul, Real.sqrt_zero, add_zero] at b4
    have e4 : 2 * (2 * D + 2 * E) + 2 * E = 4 * D + 6 * E := by ring
    rw [e4] at b4
    linarith
  rw [hsplit]
  have ha1 := abs_add_le
    ((∫ t in (0:ℝ)..T, (BENP.bil X (fun i => zK.v1 i t) (fun j => zK.w j t) -
        BENP.bil X (fun i => z.v1 i t) (fun j => z.w j t)))
      + (∫ t in (0:ℝ)..T, ∑ i, ((ψ (zK.v2 i t) - ψ (zK.v1 i t)) + ξ i * (zK.v2 i t - zK.v1 i t)))
      + (∫ t in (0:ℝ)..T, ∑ j, (r (zK.w j t) - r (-zK.ρ j t)))
      + (∫ t in (0:ℝ)..T, ∑ j, ((-zK.ρ j t) * r' (-zK.ρ j t) - (-z.ρ j t) * r' (-z.ρ j t))))
    (1 / 2 * ∑ j, (zK.w j T ^ 2 - z.w j T ^ 2))
  have ha2 := abs_add_le
    ((∫ t in (0:ℝ)..T, (BENP.bil X (fun i => zK.v1 i t) (fun j => zK.w j t) -
        BENP.bil X (fun i => z.v1 i t) (fun j => z.w j t)))
      + (∫ t in (0:ℝ)..T, ∑ i, ((ψ (zK.v2 i t) - ψ (zK.v1 i t)) + ξ i * (zK.v2 i t - zK.v1 i t)))
      + (∫ t in (0:ℝ)..T, ∑ j, (r (zK.w j t) - r (-zK.ρ j t))))
    (∫ t in (0:ℝ)..T, ∑ j, ((-zK.ρ j t) * r' (-zK.ρ j t) - (-z.ρ j t) * r' (-z.ρ j t)))
  have ha3 := abs_add_le
    ((∫ t in (0:ℝ)..T, (BENP.bil X (fun i => zK.v1 i t) (fun j => zK.w j t) -
        BENP.bil X (fun i => z.v1 i t) (fun j => z.w j t)))
      + (∫ t in (0:ℝ)..T, ∑ i, ((ψ (zK.v2 i t) - ψ (zK.v1 i t)) + ξ i * (zK.v2 i t - zK.v1 i t))))
    (∫ t in (0:ℝ)..T, ∑ j, (r (zK.w j t) - r (-zK.ρ j t)))
  have ha4 := abs_add_le
    (∫ t in (0:ℝ)..T, (BENP.bil X (fun i => zK.v1 i t) (fun j => zK.w j t) -
        BENP.bil X (fun i => z.v1 i t) (fun j => z.w j t)))
    (∫ t in (0:ℝ)..T, ∑ i, ((ψ (zK.v2 i t) - ψ (zK.v1 i t)) + ξ i * (zK.v2 i t - zK.v1 i t)))
  linarith [ha1, ha2, ha3, ha4, hI1, hI2, hI3, hI4, hterm]

end Stability

/-! ### Model value at `s = 1` equals the BEN functional -/

section ModelValue

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- `⟪clm (Emat i j) x, x⟫ / 2 = ⟪rowL (inl i) x, rowL (inr j) x⟫`. -/
lemma inner_clm_Emat_half {K : Type*} [Fintype K] [DecidableEq K] (i : ι) (j : κ)
    (x : EuclideanSpace ℝ ((ι ⊕ κ) × K)) :
    ⟪clm (Est.Emat (K := K) i j) x, x⟫ / 2 = ⟪rowL (Sum.inl i) x, rowL (Sum.inr j) x⟫ := by
  have h1 : ⟪clm (Est.Emat (K := K) i j) x, x⟫ =
      ∑ r : ι ⊕ κ, ⟪rowL r (clm (Est.Emat (K := K) i j) x), rowL r x⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
    rfl
  rw [h1, Fintype.sum_sum_type]
  have sL : ∑ i' : ι, ⟪rowL (Sum.inl i') (clm (Est.Emat (K := K) i j) x), rowL (Sum.inl i') x⟫ =
      ⟪rowL (Sum.inr j) x, rowL (Sum.inl i) x⟫ := by
    rw [Finset.sum_eq_single i (fun i' _ hi' => by
      rw [rowL_clm_E, if_neg (by intro h; exact hi' (Sum.inl.inj h)), if_neg Sum.inl_ne_inr, inner_zero_left]) (by simp)]
    rw [rowL_clm_E, if_pos rfl]
  have sR : ∑ j' : κ, ⟪rowL (Sum.inr j') (clm (Est.Emat (K := K) i j) x), rowL (Sum.inr j') x⟫ =
      ⟪rowL (Sum.inl i) x, rowL (Sum.inr j) x⟫ := by
    rw [Finset.sum_eq_single j (fun j' _ hj' => by
      rw [rowL_clm_E, if_neg Sum.inr_ne_inl, if_neg (by intro h; exact hj' (Sum.inr.inj h)), inner_zero_left]) (by simp)]
    rw [rowL_clm_E, if_neg Sum.inr_ne_inl, if_pos rfl]
  rw [sL, sR, real_inner_comm (rowL (Sum.inr j) x)]
  ring

variable {Kg : ℕ} {Q : Est.Consts ι κ} {FL : RowSide ℝ (Fin Kg ⊕ Fin Kg)} {FR : RowSide Unit (Fin Kg ⊕ Fin Kg)}
  {PL : Measure ℝ} {PR : Measure Unit}

/-- The model objective at `s = 1` evaluated at the saddle `sad S H ω`. -/
noncomputable def galVal (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (ω : ((ι → ℝ) × (κ → Unit)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ)) : ℝ :=
  (S.mdl H ω.1.1 ω.1.2).Ω (fsum (S.rsp H ω.1.1 ω.1.2)) (Frozen.Core.thS 1 ω.2) (sad S H ω)

/-- Explicit formula for `galVal` at `s = 1`. -/
lemma galVal_eq (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (ω : ((ι → ℝ) × (κ → Unit)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ)) :
    galVal S H ω =
      (∑ i, ∑ j, Xm (Tm ω) i j * ⟪rowL (Sum.inl i) (sad S H ω), rowL (Sum.inr j) (sad S H ω)⟫) +
      (∑ i, FL.f (ω.1.1 i) (rowL (Sum.inl i) (sad S H ω))) +
      (∑ j, FR.f (ω.1.2 j) (rowL (Sum.inr j) (sad S H ω))) := by
  set z := sad S H ω
  unfold galVal Frozen.Core.Ω
  simp only [th1, one_mul, zero_mul, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
  have h1 : ∑ c, ω.2 c * (⟪(S.mdl H ω.1.1 ω.1.2).M c z, z⟫ / 2) =
      ∑ i, ∑ j, Xm (Tm ω) i j * ⟪rowL (Sum.inl i) z, rowL (Sum.inr j) z⟫ := by
    rw [← (eC (ι := ι) (κ := κ) (K := Fin Kg ⊕ Fin Kg)).symm.sum_comp, Fintype.sum_sum_type]
    have z2 : ∀ l, ω.2 (eC.symm (Sum.inr l)) * (⟪(S.mdl H ω.1.1 ω.1.2).M (eC.symm (Sum.inr l)) z, z⟫ / 2) = 0 :=
      fun l => by
        have : (S.mdl H ω.1.1 ω.1.2).M (eC.symm (Sum.inr l)) = 0 := by
          show RowData.Mc (eC.symm (Sum.inr l)) = 0; simp [RowData.Mc]
        simp [this]
    rw [Finset.sum_eq_zero fun l _ => z2 l, add_zero, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hM : (S.mdl H ω.1.1 ω.1.2).M (eC.symm (Sum.inl (i, j))) =
        (Real.sqrt (Fintype.card κ))⁻¹ • clm (Est.Emat (K := Fin Kg ⊕ Fin Kg) i j) := by
      show RowData.Mc (eC.symm (Sum.inl (i, j))) = _
      simp [RowData.Mc, RowData.clm_smul']
    rw [hM, ContinuousLinearMap.smul_apply, real_inner_smul_left, mul_div_assoc,
      inner_clm_Emat_half, Xm, Tm]
    ring
  have h2 : fsum (S.rsp H ω.1.1 ω.1.2) z =
      (∑ i, FL.f (ω.1.1 i) (rowL (Sum.inl i) z)) + ∑ j, FR.f (ω.1.2 j) (rowL (Sum.inr j) z) := by
    unfold fsum
    rw [Fintype.sum_sum_type]
    rfl
  rw [h1, h2, add_assoc]

/-- `galVal` depends only on the labels and the Gaussian matrix `X`. -/
lemma galVal_inv (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (ω : ((ι → ℝ) × (κ → Unit)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ)) :
    galVal S H (Sm (Tm ω)) = galVal S H ω := by
  rw [galVal_eq, galVal_eq, sad_inv]
  have hTm : Tm (K := Fin Kg ⊕ Fin Kg) (Sm (Tm ω)) = Tm ω := by
    refine Prod.ext rfl (funext fun ij => ?_); simp [Tm, Sm]
  rw [hTm]
  rfl

/-- `galVal` is continuous in `ω`. -/
lemma continuous_galVal [IsProbabilityMeasure PL] (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR) :
    Continuous (galVal S H) := by
  have h_eq : galVal S H = fun ω =>
      (∑ i, ∑ j, Xm (Tm ω) i j * ⟪rowL (Sum.inl i) (sad S H ω), rowL (Sum.inr j) (sad S H ω)⟫) +
      (∑ i, FL.f (ω.1.1 i) (rowL (Sum.inl i) (sad S H ω))) +
      (∑ j, FR.f (ω.1.2 j) (rowL (Sum.inr j) (sad S H ω))) := funext (galVal_eq S H)
  rw [h_eq]
  have hsad : Continuous (sad S H) := GalFam.continuous_sad S H
  have hTm : Continuous (Tm (ι := ι) (κ := κ) (K := Fin Kg ⊕ Fin Kg) (Y := ℝ)) :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun ij => (continuous_apply _).comp continuous_snd)
  have h1 : Continuous fun ω => ∑ i, ∑ j, Xm (Tm ω) i j *
      ⟪rowL (Sum.inl i) (sad S H ω), rowL (Sum.inr j) (sad S H ω)⟫ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul ((continuous_apply (i, j)).comp (continuous_snd.comp hTm))).mul
        (((rowL (Sum.inl i)).continuous.comp hsad).inner ((rowL (Sum.inr j)).continuous.comp hsad))
  have h2 : Continuous fun ω => ∑ i, FL.f (ω.1.1 i) (rowL (Sum.inl i) (sad S H ω)) :=
    continuous_finsetSum _ fun i _ =>
      FL.hfcont.comp (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).prodMk
        ((rowL (Sum.inl i)).continuous.comp hsad))
  have h3 : Continuous fun ω => ∑ j, FR.f (ω.1.2 j) (rowL (Sum.inr j) (sad S H ω)) :=
    continuous_finsetSum _ fun j _ =>
      FR.hfcont.comp (((continuous_apply j).comp (continuous_snd.comp continuous_fst)).prodMk
        ((rowL (Sum.inr j)).continuous.comp hsad))
  exact (h1.add h2).add h3

/-- **`galVal` equals the BEN functional `act` at the Galerkin path `cpath T yL yR`.** -/
theorem galVal_eq_act {ψ r : ℝ → ℝ} (hψ : Continuous ψ) (hr : Continuous r) {T : ℝ} (hT : 0 < T)
    (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hfL : FL.f = fL ψ T)
    (hfR : ∀ y, FR.f () y = (∫ t in (0:ℝ)..T, (r (wpath T (Ac T y) t) - r (-ser T (Rc y) t)
      + ser T (Rc y) t * ser T (Ac T y) t)) + wpath T (Ac T y) T ^ 2 / 2)
    (ω : ((ι → ℝ) × (κ → Unit)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ)) :
    galVal S H ω =
      act (Xm (Tm ω)) (fun i v => ψ v + ω.1.1 i * v) r T
        (cpath T (fun i => rowL (Sum.inl i) (sad S H ω)) (fun j => rowL (Sum.inr j) (sad S H ω))) := by
  set yL := fun i => rowL (Sum.inl i) (sad S H ω)
  set yR := fun j => rowL (Sum.inr j) (sad S H ω)
  set zK := cpath T yL yR
  have h1 := galVal_eq S H ω
  have h2 := coupling_eq hT (Xm (Tm ω)) yL yR
  have h3 : ∀ i, FL.f (ω.1.1 i) (yL i) =
      ∫ t in (0:ℝ)..T, (ψ (zK.v2 i t) + ω.1.1 i * zK.v2 i t - (ψ (zK.v1 i t) + ω.1.1 i * zK.v1 i t)) := fun i => by
    rw [hfL, fL_eq hψ hT]
    refine integral_congr fun t _ => ?_
    change ψ (ser T (Rc (yL i)) t) - ψ (ser T (Lc (yL i)) t) -
      ω.1.1 i * (ser T (Lc (yL i)) t - ser T (Rc (yL i)) t) =
      ψ (ser T (Rc (yL i)) t) + ω.1.1 i * ser T (Rc (yL i)) t -
      (ψ (ser T (Lc (yL i)) t) + ω.1.1 i * ser T (Lc (yL i)) t)
    ring
  have h4 : ∀ j, FR.f (ω.1.2 j) (yR j) =
      (∫ t in (0:ℝ)..T, (r (zK.w j t) - r (-zK.ρ j t) + zK.ρ j t * zK.a j t)) + zK.w j T ^ 2 / 2 := fun j => by
    have hu : ω.1.2 j = () := rfl
    rw [hu, hfR]
    rfl
  rw [h1, h2,
    show (∑ i, FL.f (ω.1.1 i) (rowL (Sum.inl i) (sad S H ω))) =
      ∑ i, ∫ t in (0:ℝ)..T, (ψ (zK.v2 i t) + ω.1.1 i * zK.v2 i t - (ψ (zK.v1 i t) + ω.1.1 i * zK.v1 i t))
      from Finset.sum_congr rfl fun i _ => h3 i,
    show (∑ j, FR.f (ω.1.2 j) (rowL (Sum.inr j) (sad S H ω))) =
      ∑ j, ((∫ t in (0:ℝ)..T, (r (zK.w j t) - r (-zK.ρ j t) + zK.ρ j t * zK.a j t)) + zK.w j T ^ 2 / 2)
      from Finset.sum_congr rfl fun j _ => h4 j]
  have cs := fun c : Fin Kg → ℝ => continuous_ser T c
  have cw := fun c : Fin Kg → ℝ => continuous_wpath hT c
  have ic1 : IntervalIntegrable (fun t => BENP.bil (Xm (Tm ω)) (fun i => zK.v1 i t) (fun j => zK.w j t) +
      BENP.bil (Xm (Tm ω)) (fun i => zK.v2 i t) (fun j => zK.ρ j t)) volume 0 T :=
    ((cont_bil (Xm (Tm ω)) (fun i => cs (Lc (yL i))) (fun j => cw (Ac T (yR j)))).add
      (cont_bil (Xm (Tm ω)) (fun i => cs (Rc (yL i))) (fun j => cs (Rc (yR j))))).intervalIntegrable _ _
  have ic2 : ∀ i, IntervalIntegrable (fun t => ψ (zK.v2 i t) + ω.1.1 i * zK.v2 i t -
      (ψ (zK.v1 i t) + ω.1.1 i * zK.v1 i t)) volume 0 T := fun i =>
    (((hψ.comp (cs (Rc (yL i)))).add (continuous_const.mul (cs (Rc (yL i))))).sub
      ((hψ.comp (cs (Lc (yL i)))).add (continuous_const.mul (cs (Lc (yL i)))))).intervalIntegrable _ _
  have ic3 : ∀ j, IntervalIntegrable (fun t => r (zK.w j t) - r (-zK.ρ j t) + zK.ρ j t * zK.a j t) volume 0 T :=
    fun j => (((hr.comp (cw (Ac T (yR j)))).sub (hr.comp (cs (Rc (yR j))).neg)).add
      ((cs (Rc (yR j))).mul (cs (Ac T (yR j))))).intervalIntegrable _ _
  have hsum2 : ∑ i, ∫ t in (0:ℝ)..T, (ψ (zK.v2 i t) + ω.1.1 i * zK.v2 i t - (ψ (zK.v1 i t) + ω.1.1 i * zK.v1 i t)) =
      ∫ t in (0:ℝ)..T, ∑ i, (ψ (zK.v2 i t) + ω.1.1 i * zK.v2 i t - (ψ (zK.v1 i t) + ω.1.1 i * zK.v1 i t)) :=
    (intervalIntegral.integral_finsetSum (fun i _ => ic2 i)).symm
  have hsum3 : ∑ j, ∫ t in (0:ℝ)..T, (r (zK.w j t) - r (-zK.ρ j t) + zK.ρ j t * zK.a j t) =
      ∫ t in (0:ℝ)..T, ∑ j, (r (zK.w j t) - r (-zK.ρ j t) + zK.ρ j t * zK.a j t) :=
    (intervalIntegral.integral_finsetSum (fun j _ => ic3 j)).symm
  have ic2s : IntervalIntegrable (fun t => ∑ i, (ψ (zK.v2 i t) + ω.1.1 i * zK.v2 i t -
      (ψ (zK.v1 i t) + ω.1.1 i * zK.v1 i t))) volume 0 T :=
    (continuous_finsetSum _ fun i _ =>
      (((hψ.comp (cs (Rc (yL i)))).add (continuous_const.mul (cs (Rc (yL i))))).sub
        ((hψ.comp (cs (Lc (yL i)))).add (continuous_const.mul (cs (Lc (yL i))))))).intervalIntegrable _ _
  have ic3s : IntervalIntegrable (fun t => ∑ j, (r (zK.w j t) - r (-zK.ρ j t) + zK.ρ j t * zK.a j t)) volume 0 T :=
    (continuous_finsetSum _ fun j _ =>
      (((hr.comp (cw (Ac T (yR j)))).sub (hr.comp (cs (Rc (yR j))).neg)).add
        ((cs (Rc (yR j))).mul (cs (Ac T (yR j)))))).intervalIntegrable _ _
  rw [Finset.sum_add_distrib, hsum2, hsum3, ← add_assoc,
    ← intervalIntegral.integral_add ic1 ic2s,
    ← intervalIntegral.integral_add (ic1.add ic2s) ic3s]
  unfold act
  congr 1
  · refine integral_congr fun t _ => ?_
    simp only [lag, BENP.bil, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  · rw [← Finset.sum_div]; ring

end ModelValue

/-! ### Decoupled limit value `v₀ + c⋆` and convergence in probability for fixed `K` -/

section FixedK

variable {ι κ ι' κ' K : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] [DecidableEq K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]

/-- The decoupled limit value `v₀ + c⋆` of a population fixed point `S`. -/
noncomputable def _root_.FrozenCGMT.Bridge.PopSol.valLim {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) : ℝ :=
  (∫ ξ, ωL (FL.withT S.tL) S.QR ξ ∂PL + Q.α⁻¹ * ∫ ς, ωL (FR.withT S.tR) (Q.α • S.QL) ς ∂PR) +
    (Matrix.trace (S.χR * S.QL) + Matrix.trace (S.χL * S.QR)) / 2

/-- `S.valLim` equals `v0 + cstar` of `S.family`. -/
lemma _root_.FrozenCGMT.Bridge.PopSol.valLim_eq [Nonempty ι] [Nonempty κ]
    [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR] [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
    {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (w₀ : (ι → ΞL) × (κ → ΞR)) :
    v0 (S.family H w₀).C₀ Q (FL.withT S.tL) (FR.withT S.tR) PL PR + cstar (S.family H w₀).C₀ = S.valLim := rfl

/-- `valLim` is invariant under `PopSol.transfer`. -/
lemma _root_.FrozenCGMT.Bridge.PopSol.valLim_transfer {Q : Est.Consts ι κ} {Q' : Est.Consts ι' κ'} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (h : SameScalars Q' Q) :
    (S.transfer Q' h).valLim = S.valLim := by
  have hχL : (S.transfer Q' h).χL = S.χL := rfl
  have hχR : (S.transfer Q' h).χR = S.χR := by
    ext a b; show ∫ ς, Yχ (FR.withT S.tR) (Q'.α • S.QL) a b ς ∂PR = _
    rw [h.hα]; rfl
  simp only [PopSol.valLim, hχL, hχR]
  simp only [PopSol.transfer, h.hα]

lemma CvE_congr {N N' : ℕ} {Λ Λ' : Type*} [Fintype Λ] [Fintype Λ']
    {m : Frozen.Model (EuclideanSpace ℝ ((ι ⊕ κ) × K)) N} (C : Coords m Λ) {Q : Est.Consts ι κ}
    {m' : Frozen.Model (EuclideanSpace ℝ ((ι' ⊕ κ') × K)) N'} (C' : Coords m' Λ') {Q' : Est.Consts ι' κ'}
    (hQ : SameScalars Q Q') (hL : C.QL = C'.QL) (hR : C.QR = C'.QR) (hm : m.μ = m'.μ) (c₀ Eb : ℝ) :
    CvE C Q K c₀ Eb = CvE C' Q' K c₀ Eb := by
  unfold CvE
  rw [KΦ_congr C C' hQ hL hR hm, KΨ_congr C C' hQ hL hR hm, Cvar_congr hQ, hL, hR, hm, hQ.hα, hQ.hμ]

lemma KV_congr {N N' : ℕ} {Λ Λ' : Type*} [Fintype Λ] [Fintype Λ']
    {m : Frozen.Model (EuclideanSpace ℝ ((ι ⊕ κ) × K)) N} (C : Coords m Λ) {Q : Est.Consts ι κ}
    {m' : Frozen.Model (EuclideanSpace ℝ ((ι' ⊕ κ') × K)) N'} (C' : Coords m' Λ') {Q' : Est.Consts ι' κ'}
    (hQ : SameScalars Q Q') (hL : C.QL = C'.QL) (hR : C.QR = C'.QR) (M : ℝ) :
    KV C Q M = KV C' Q' M := by
  simp only [KV, G0_eq C Q, G0_eq C' Q', hQ.hα, hL, hR]

lemma err0_congr {N N' : ℕ} {Λ Λ' : Type*} [Fintype Λ] [Fintype Λ']
    {Q : Est.Consts ι κ} {Q' : Est.Consts ι' κ'} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    (F : IIDFam Q FL FR Λ N) (F' : IIDFam Q' FL FR Λ' N') (PL : Measure ΞL) (PR : Measure ΞR)
    (hQ : SameScalars Q Q') (hL : F.C₀.QL = F'.C₀.QL) (hR : F.C₀.QR = F'.C₀.QR) (d cL cR : ℝ) :
    err0 F PL PR d cL cR = err0 F' PL PR d cL cR := by
  simp only [err0, hQ.hα, hL, hR]

/-- **Convergence in probability of the normalised Galerkin value `V_K(1) / N n → v₀(K) + c⋆(K)`** for fixed `K`. -/
theorem GalFam.val_tendsto_prob {ψ r' : ℝ → ℝ} {T α : ℝ} {PL : Measure ℝ} [IsProbabilityMeasure PL]
    {N M : ℕ → ℕ} (D : GalFam ψ r' T α PL N M) (hM : Tendsto M atTop atTop) (K : ℕ)
    (hfL : FGrowth (D.FL K) PL) (hfR : FGrowth (D.FR K) (Measure.dirac ()))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
      {ω | ε ≤ |galVal ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (Sm ω) / N n -
        (D.S K).valLim|}) atTop (𝓝 0) := by
  have hNpos : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  have hMpos : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  -- Reference family at `n = 0`
  let w0 : (Fin (N 0) → ℝ) × (Fin (M 0) → Unit) := (fun _ => 0, fun _ => ())
  let F0 := (D.S K).family (D.H K) w0
  -- Choose large `d, cL, cR, d', t` for any target `η > 0`
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Bound each of the 7 error terms by `η / 8`
  set sL := ∑ a, ∑ b, (variance (YQ ((D.FL K).withT (D.S K).tL) (D.S K).QR a b) PL +
    variance (Yχ ((D.FL K).withT (D.S K).tL) (D.S K).QR a b) PL)
  set sR := ∑ a, ∑ b, (D.Q K 0).α * (variance (YQ ((D.FR K).withT (D.S K).tR) ((D.Q K 0).α • (D.S K).QL) a b)
      (Measure.dirac ()) +
    variance (Yχ ((D.FR K).withT (D.S K).tR) ((D.Q K 0).α • (D.S K).QL) a b) (Measure.dirac ()))
  set gL2 := ∫ x, ‖((D.FL K).withT (D.S K).tL).g x 0‖ ^ 2 ∂PL
  set gR2 := ∫ x, ‖((D.FR K).withT (D.S K).tR).g x 0‖ ^ 2 ∂(Measure.dirac ())
  set vL := variance (ωL ((D.FL K).withT (D.S K).tL) (D.S K).QR) PL
  set vR := (D.Q K 0).α * variance (ωL ((D.FR K).withT (D.S K).tR) ((D.Q K 0).α • (D.S K).QL)) (Measure.dirac ())
  have hsL : 0 ≤ sL := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (variance_nonneg _ _) (variance_nonneg _ _)
  have hsR : 0 ≤ sR := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (D.Q K 0).hα.le (add_nonneg (variance_nonneg _ _) (variance_nonneg _ _))
  have hgL2 : 0 ≤ gL2 := integral_nonneg fun _ => sq_nonneg _
  have hgR2 : 0 ≤ gR2 := integral_nonneg fun _ => sq_nonneg _
  have hvL : 0 ≤ vL := variance_nonneg _ _
  have hvR : 0 ≤ vR := mul_nonneg (D.Q K 0).hα.le (variance_nonneg _ _)
  let d : ℝ := Real.sqrt (8 * (sL + sR + 1) / η)
  let cL : ℝ := Real.sqrt (8 * (gL2 + 1) / η)
  let cR : ℝ := Real.sqrt (8 * (gR2 + 1) / η)
  let d' : ℝ := Real.sqrt (8 * (vL + vR + 1) / η)
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hcL : 0 < cL := Real.sqrt_pos.2 (by positivity)
  have hcR : 0 < cR := Real.sqrt_pos.2 (by positivity)
  have hd' : 0 < d' := Real.sqrt_pos.2 (by positivity)
  set kv := KV F0.C₀ (D.Q K 0) (Frozen.Model.M4 F0.m₀.μ (c0of (D.Q K 0) cL cR)
    (Matrix.trace F0.C₀.QR + Matrix.trace F0.C₀.QL))
  have hkv : 0 ≤ kv := by
    have hM4 : 0 ≤ Frozen.Model.M4 F0.m₀.μ (c0of (D.Q K 0) cL cR)
        (Matrix.trace F0.C₀.QR + Matrix.trace F0.C₀.QL) := M4c_nonneg F0.C₀ (Real.sqrt_nonneg _)
    have hG0 : 0 ≤ Bridge.G0 F0.C₀ := by
      rw [G0_eq F0.C₀ (D.Q K 0)]
      unfold Est.fro
      exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (D.Q K 0).hα.le (Real.sqrt_nonneg _))
    exact mul_nonneg (by have := (D.Q K 0).hα; linarith) hM4
  let t : ℝ := Real.sqrt (8 * (kv + 1) / η)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  -- The numerator `CvE0 / √(N n) + (1 + α⁻¹) * d' + t` is bounded by `B_num` independent of `n`
  set Cv0 := CvE F0.C₀ (D.Q K 0) (Fin (K + 1) ⊕ Fin (K + 1)) (c0of (D.Q K 0) cL cR) (Ebof F0 d cL cR)
  set Bnum : ℝ := |Cv0| + (1 + (D.Q K 0).α⁻¹) * d' + t
  have hBnum : 0 < Bnum := by have := (D.Q K 0).hα; positivity
  -- Since `√(N n) → ∞`, eventually `Bnum / √(N n) ≤ ε`
  have hs_tendsto : Tendsto (fun n => (D.Q K n).s) atTop atTop := by
    have h1 : Tendsto (fun n => Real.sqrt (N n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (D.N_tendsto hM)
    exact h1.congr fun n => by simp [Est.Consts.s, Fintype.card_fin]
  have hev : ∀ᶠ n in atTop, Bnum / ε ≤ (D.Q K n).s := hs_tendsto.eventually_ge_atTop (Bnum / ε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have : Nonempty (Fin (N n)) := hNpos n
  have : Nonempty (Fin (M n)) := hMpos n
  set Sn := (D.S K).transfer (D.Q K n) (D.same K n)
  set Hn := (D.H K).transfer (D.same K n)
  let wn : (Fin (N n) → ℝ) × (Fin (M n) → Unit) := (fun _ => 0, fun _ => ())
  let Fn := Sn.family Hn wn
  have hsc : SameScalars (D.Q K n) (D.Q K 0) := D.same K n
  -- Apply `ValueFluct` from `PopSol.concl`
  have hconcl : Concl Fn PL (Measure.dirac ()) :=
    Sn.concl Hn (D.h4L K) (D.h4R K) hfL hfR wn
  have hvfl := hconcl.valueFluct d cL cR d' t hd hcL hcR hd' ht
  -- Congruence of constants between `Fn` and `F0`
  have hc0_eq : c0of (D.Q K n) cL cR = c0of (D.Q K 0) cL cR := by simp [c0of, hsc.hα]
  have hKbc_eq : Kbc Fn.C₀ (D.Q K n) (Fin (K + 1) ⊕ Fin (K + 1)) (c0of (D.Q K n) cL cR) =
      Kbc F0.C₀ (D.Q K 0) (Fin (K + 1) ⊕ Fin (K + 1)) (c0of (D.Q K 0) cL cR) := by
    rw [hc0_eq]; exact Kbc_congr Fn.C₀ F0.C₀ hsc rfl rfl hsc.hμ _
  have hEb_eq : Ebof Fn d cL cR = Ebof F0 d cL cR := by simp [Ebof, hKbc_eq]
  have hCv_eq : CvE Fn.C₀ (D.Q K n) (Fin (K + 1) ⊕ Fin (K + 1)) (c0of (D.Q K n) cL cR) (Ebof Fn d cL cR) = Cv0 := by
    rw [hc0_eq, hEb_eq]; exact CvE_congr Fn.C₀ F0.C₀ hsc rfl rfl hsc.hμ _ _
  have hKV_eq : KV Fn.C₀ (D.Q K n) (Frozen.Model.M4 Fn.m₀.μ (c0of (D.Q K n) cL cR)
      (Matrix.trace Fn.C₀.QR + Matrix.trace Fn.C₀.QL)) = kv := by
    have hμm : Fn.m₀.μ = F0.m₀.μ := hsc.hμ
    rw [hc0_eq, hμm]; exact KV_congr Fn.C₀ F0.C₀ hsc rfl rfl _
  have herr0_eq : err0 Fn PL (Measure.dirac ()) d cL cR = err0 F0 PL (Measure.dirac ()) d cL cR :=
    err0_congr Fn F0 PL (Measure.dirac ()) hsc rfl rfl d cL cR
  have hlim_eq : v0 Fn.C₀ (D.Q K n) ((D.FL K).withT Sn.tL) ((D.FR K).withT Sn.tR) PL (Measure.dirac ()) +
      cstar Fn.C₀ = (D.S K).valLim := by
    rw [Sn.valLim_eq Hn wn, (D.S K).valLim_transfer (D.same K n)]
  -- Threshold `(Cv0 / s + (1 + α⁻¹) d' + t) / s ≤ ε`
  have hs_pos : 0 < (D.Q K n).s := by
    have : (1 : ℝ) ≤ N n := by exact_mod_cast D.N_pos n
    have : (1 : ℝ) ≤ (D.Q K n).s := by
      simp only [Est.Consts.s, Fintype.card_fin]; exact Real.one_le_sqrt.2 this
    linarith
  have hs_ge1 : 1 ≤ (D.Q K n).s := by
    simp only [Est.Consts.s, Fintype.card_fin]
    exact Real.one_le_sqrt.2 (by exact_mod_cast D.N_pos n)
  have hthresh : (CvE Fn.C₀ (D.Q K n) (Fin (K + 1) ⊕ Fin (K + 1)) (c0of (D.Q K n) cL cR) (Ebof Fn d cL cR) /
      (D.Q K n).s + (1 + (D.Q K n).α⁻¹) * d' + t) / (D.Q K n).s ≤ ε := by
    rw [hCv_eq, hsc.hα]
    have h1 : Cv0 / (D.Q K n).s ≤ |Cv0| := by
      calc Cv0 / (D.Q K n).s ≤ |Cv0| / (D.Q K n).s := div_le_div_of_nonneg_right (le_abs_self _) hs_pos.le
        _ ≤ |Cv0| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hs_ge1
        _ = |Cv0| := div_one _
    have h2 : (Cv0 / (D.Q K n).s + (1 + (D.Q K 0).α⁻¹) * d' + t) / (D.Q K n).s ≤ Bnum / (D.Q K n).s :=
      div_le_div_of_nonneg_right (by linarith) hs_pos.le
    have h3 : Bnum / (D.Q K n).s ≤ ε := (div_le_iff₀ hs_pos).2 (by
      have := (div_le_iff₀ hε).1 (hN₀ n hn); linarith)
    exact h2.trans h3
  -- Transfer event from `Pc` to `PJ Fn`
  let Z : ((Fin (N n) → ℝ) × (Fin (M n) → Unit)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => galVal Sn Hn ω / N n
  have hZ : Continuous Z := (continuous_galVal Sn Hn).div_const _
  have htr := transfer PL hZ (fun ω => by simp only [Z, galVal_inv]) (D.S K).valLim ε
  rw [measureReal_def, htr]
  have hsub : {ω | ε ≤ |Z ω - (D.S K).valLim|} ⊆
      {p | (CvE Fn.C₀ (D.Q K n) (Fin (K + 1) ⊕ Fin (K + 1)) (c0of (D.Q K n) cL cR) (Ebof Fn d cL cR) /
          (D.Q K n).s + (1 + (D.Q K n).α⁻¹) * d' + t) / (D.Q K n).s ≤
        |(Fn.m p.1).Ω (fsum (Fn.R p.1)) (Frozen.Core.thS 1 p.2) ((Fn.m p.1).X (Frozen.Core.thS 1 p.2)) /
          (Fintype.card (Fin (N n)) : ℝ) -
          (v0 Fn.C₀ (D.Q K n) ((D.FL K).withT Sn.tL) ((D.FR K).withT Sn.tR) PL (Measure.dirac ()) +
            cstar Fn.C₀)|} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    rw [hlim_eq, Fintype.card_fin]
    exact hthresh.trans hp
  have hle : PJ Fn PL (Measure.dirac ()) {ω | ε ≤ |Z ω - (D.S K).valLim|} ≤
      ((err0 F0 PL (Measure.dirac ()) d cL cR + ENNReal.ofReal (vL / d' ^ 2)) +
        ENNReal.ofReal (vR / d' ^ 2)) + ENNReal.ofReal (kv / t ^ 2) := by
    refine (measure_mono hsub).trans (hvfl.trans (le_of_eq ?_))
    rw [herr0_eq, hKV_eq, hsc.hα]
    rfl
  -- Bound the RHS in `ℝ` by `7 * η / 8 < η`
  have hfin : ((err0 F0 PL (Measure.dirac ()) d cL cR + ENNReal.ofReal (vL / d' ^ 2)) +
      ENNReal.ofReal (vR / d' ^ 2)) + ENNReal.ofReal (kv / t ^ 2) ≠ ⊤ := by
    unfold err0; simp
  have hreal : (PJ Fn PL (Measure.dirac ()) {ω | ε ≤ |Z ω - (D.S K).valLim|}).toReal ≤
      (sL / d ^ 2 + gL2 / cL ^ 2) + (sR / d ^ 2 + gR2 / cR ^ 2) + vL / d' ^ 2 + vR / d' ^ 2 + kv / t ^ 2 := by
    have h1 := ENNReal.toReal_mono hfin hle
    have hsum_d1 : ∑ a, ∑ b, (variance (YQ ((D.FL K).withT (D.S K).tL) F0.C₀.QR a b) PL +
        variance (Yχ ((D.FL K).withT (D.S K).tL) F0.C₀.QR a b) PL) / d ^ 2 = sL / d ^ 2 := by
      simp only [sL, Finset.sum_div]; rfl
    have hsum_d2 : ∑ a, ∑ b, (D.Q K 0).α * (variance (YQ ((D.FR K).withT (D.S K).tR) ((D.Q K 0).α • F0.C₀.QL) a b)
        (Measure.dirac ()) + variance (Yχ ((D.FR K).withT (D.S K).tR) ((D.Q K 0).α • F0.C₀.QL) a b)
        (Measure.dirac ())) / d ^ 2 = sR / d ^ 2 := by
      simp only [sR, Finset.sum_div]; rfl
    unfold err0 at h1
    rw [hsum_d1, hsum_d2] at h1
    change (PJ Fn PL (Measure.dirac ()) {ω | ε ≤ |Z ω - (D.S K).valLim|}).toReal ≤
      (((ENNReal.ofReal (sL / d ^ 2) + ENNReal.ofReal (gL2 / cL ^ 2)) +
        (ENNReal.ofReal (sR / d ^ 2) + ENNReal.ofReal (gR2 / cR ^ 2)) +
        ENNReal.ofReal (vL / d' ^ 2)) +
        ENNReal.ofReal (vR / d' ^ 2) + ENNReal.ofReal (kv / t ^ 2)).toReal at h1
    repeat rw [ENNReal.toReal_add (by simp) (by simp)] at h1
    rw [ENNReal.toReal_ofReal (div_nonneg hsL (sq_nonneg _)),
      ENNReal.toReal_ofReal (div_nonneg hgL2 (sq_nonneg _)),
      ENNReal.toReal_ofReal (div_nonneg hsR (sq_nonneg _)),
      ENNReal.toReal_ofReal (div_nonneg hgR2 (sq_nonneg _)),
      ENNReal.toReal_ofReal (div_nonneg hvL (sq_nonneg _)),
      ENNReal.toReal_ofReal (div_nonneg hvR (sq_nonneg _)),
      ENNReal.toReal_ofReal (div_nonneg hkv (sq_nonneg _))] at h1
    linarith
  have hd2 : d ^ 2 = 8 * (sL + sR + 1) / η := Real.sq_sqrt (by positivity)
  have hcL2 : cL ^ 2 = 8 * (gL2 + 1) / η := Real.sq_sqrt (by positivity)
  have hcR2 : cR ^ 2 = 8 * (gR2 + 1) / η := Real.sq_sqrt (by positivity)
  have hd'2 : d' ^ 2 = 8 * (vL + vR + 1) / η := Real.sq_sqrt (by positivity)
  have ht2 : t ^ 2 = 8 * (kv + 1) / η := Real.sq_sqrt (by positivity)
  have b1 : (sL + sR) / d ^ 2 ≤ η / 8 := by
    rw [hd2, div_le_iff₀ (by positivity)]
    have : η / 8 * (8 * (sL + sR + 1) / η) = sL + sR + 1 := by field_simp [hη.ne']
    linarith
  have b2 : gL2 / cL ^ 2 ≤ η / 8 := by
    rw [hcL2, div_le_iff₀ (by positivity)]
    have : η / 8 * (8 * (gL2 + 1) / η) = gL2 + 1 := by field_simp [hη.ne']
    linarith
  have b3 : gR2 / cR ^ 2 ≤ η / 8 := by
    rw [hcR2, div_le_iff₀ (by positivity)]
    have : η / 8 * (8 * (gR2 + 1) / η) = gR2 + 1 := by field_simp [hη.ne']
    linarith
  have b4 : (vL + vR) / d' ^ 2 ≤ η / 8 := by
    rw [hd'2, div_le_iff₀ (by positivity)]
    have : η / 8 * (8 * (vL + vR + 1) / η) = vL + vR + 1 := by field_simp [hη.ne']
    linarith
  have b5 : kv / t ^ 2 ≤ η / 8 := by
    rw [ht2, div_le_iff₀ (by positivity)]
    have : η / 8 * (8 * (kv + 1) / η) = kv + 1 := by field_simp [hη.ne']
    linarith
  have e_sr : sL / d ^ 2 + sR / d ^ 2 = (sL + sR) / d ^ 2 := (add_div _ _ _).symm
  have e_vr : vL / d' ^ 2 + vR / d' ^ 2 = (vL + vR) / d' ^ 2 := (add_div _ _ _).symm
  show (PJ Fn PL (Measure.dirac ()) {ω | ε ≤ |Z ω - (D.S K).valLim|}).toReal < η
  linarith

end FixedK

/-! ### Uniform-in-`n` Galerkin value bound and `lim_K (v₀(K) + c⋆(K)) = 0` -/

section MainTheorem

/-- **General continuous-time BEN value theorem**:
1. On the good event `G_n`, `|V_K(1; ω) / N n| ≤ C_val / √((2(K+1)−1)(2(K+1)+1))` uniformly in `n`.
2. For every `K`, `|v₀(K) + c⋆(K)| ≤ C_val / √((2(K+1)−1)(2(K+1)+1))`.
3. **`lim_{K → ∞} (v₀(K) + c⋆(K)) = 0`**. -/
theorem GalFam.ct_value {ψ lp r r' : ℝ → ℝ} {T α A κ' B₃ B₄ μ L : ℝ} {PL : Measure ℝ} [IsProbabilityMeasure PL]
    {N M : ℕ → ℕ} (D : GalFam ψ r' T α PL N M) (hM : Tendsto M atTop atTop) (hT : 0 < T)
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (hμ : 0 < μ) (hL : 0 < L)
    (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r')
    (hdr : ∀ u, HasDerivAt r (r' u) u) (hSCr : SC r r' μ)
    (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL)
    (hfL : ∀ K, (D.FL K).f = fL ψ T)
    (hfR : ∀ K y, (D.FR K).f () y = (∫ t in (0:ℝ)..T, (r (wpath T (Ac T y) t) - r (-ser T (Rc y) t)
      + ser T (Rc y) t * ser T (Ac T y) t)) + wpath T (Ac T y) T ^ 2 / 2)
    (hGL : ∀ K, FGrowth (D.FL K) PL) (hGR : ∀ K, FGrowth (D.FR K) (Measure.dirac ())) :
    Tendsto (fun K => (D.S K).valLim) atTop (𝓝 0) := by
  have hα := D.α_pos
  set s : ℝ := √α + 2
  have hs : 0 ≤ s := by positivity
  set m : ℝ := (∫ ξ, ξ ^ 2 ∂PL) + 1
  have hm : 0 ≤ m := add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  have hA := H.hA
  set B₀ : ℝ := B0c α m A (lp 0) s (r' 0)
  have hB₀ : 0 ≤ B₀ := by simp only [B₀]; unfold B0c V0c; positivity
  set B₁ : ℝ := B1c α m A (lp 0) s (r' 0) T
  have hB₁ : 0 ≤ B₁ := by simp only [B₁]; unfold B1c B0c V0c; positivity
  set cd : ℝ := T * (T ^ 2 * (A * s ^ 2 + L) ^ 2 + 2 * (A * s) ^ 2 + 1)
  have hcd : 0 ≤ cd := by positivity
  set dK : ℕ → ℝ := fun K => T ^ 2 * (cd * B₀) / ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1))
  have hden : ∀ K : ℕ, ((K : ℝ) + 1) ≤ (2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1) := fun K => by
    push_cast; nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hden0 : ∀ K : ℕ, (0 : ℝ) < (2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1) := fun K =>
    lt_of_lt_of_le (by positivity) (hden K)
  have hdK0 : ∀ K : ℕ, 0 ≤ dK K := fun K => div_nonneg (by positivity) (hden0 K).le
  have hdK : Tendsto dK atTop (𝓝 0) :=
    (tendsto_atTop_mono hden (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_div_atTop _
  set c1 : ℝ := 2 * ((L + s) ^ 2 / μ ^ 2) + 2
  set c2 : ℝ := (L + s) ^ 2 / (2 * μ)
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  set E0 : ℝ := 2 * T * (T ^ 2 * B₀) + 2 * T * B₁
  have hE0 : 0 ≤ E0 := by positivity
  set ET0 : ℝ := T ^ 2 * B₀
  have hET0 : 0 ≤ ET0 := by positivity
  -- Dimension-free upper bound function `Bval K → 0`
  let Bval : ℕ → ℝ := fun K =>
    α⁻¹ * (s * (Real.sqrt (c1 * dK K * (2 * (c1 * dK K) + 2 * E0)) + Real.sqrt (E0 * (c1 * dK K)))
      + 2 * (|iteratedDeriv 1 ψ 0| * Real.sqrt (T * α * (c1 * dK K))
          + L * Real.sqrt (4 * (2 * (c1 * dK K) + 2 * E0) * (c1 * dK K))
          + Real.sqrt (T * (m * α) * (c1 * dK K)))
      + 2 * (|r' 0| * Real.sqrt (T * (c1 * dK K))
          + L * Real.sqrt (4 * (2 * (c1 * dK K) + 2 * E0) * (c1 * dK K)))
      + (|r' 0| * Real.sqrt (T * (c1 * dK K))
          + L * Real.sqrt ((4 * (c1 * dK K) + 6 * E0) * (c1 * dK K)))
      + 1 / 2 * Real.sqrt ((2 * (c2 * dK K) + 8 * ET0) * (c2 * dK K)))
  have hBval_tendsto : Tendsto Bval atTop (𝓝 0) := by
    have h0 : Tendsto (fun K => c1 * dK K) atTop (𝓝 0) := by simpa using hdK.const_mul c1
    have h0' : Tendsto (fun K => c2 * dK K) atTop (𝓝 0) := by simpa using hdK.const_mul c2
    have hsq : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 0) → Tendsto (fun K => Real.sqrt (f K)) atTop (𝓝 0) := fun hf => by
      have h := (Real.continuous_sqrt.tendsto 0).comp hf
      rw [Real.sqrt_zero] at h
      exact h
    have t1 : Tendsto (fun K => Real.sqrt (c1 * dK K * (2 * (c1 * dK K) + 2 * E0))) atTop (𝓝 0) :=
      hsq (by simpa using h0.mul ((h0.const_mul 2).add tendsto_const_nhds))
    have t2 : Tendsto (fun K => Real.sqrt (E0 * (c1 * dK K))) atTop (𝓝 0) :=
      hsq (by simpa using h0.const_mul E0)
    have t3 : Tendsto (fun K => Real.sqrt (T * α * (c1 * dK K))) atTop (𝓝 0) :=
      hsq (by simpa using h0.const_mul (T * α))
    have t4 : Tendsto (fun K => Real.sqrt (4 * (2 * (c1 * dK K) + 2 * E0) * (c1 * dK K))) atTop (𝓝 0) :=
      hsq (by simpa using (((h0.const_mul 2).add tendsto_const_nhds).const_mul 4).mul h0)
    have t5 : Tendsto (fun K => Real.sqrt (T * (m * α) * (c1 * dK K))) atTop (𝓝 0) :=
      hsq (by simpa using h0.const_mul (T * (m * α)))
    have t6 : Tendsto (fun K => Real.sqrt (T * (c1 * dK K))) atTop (𝓝 0) :=
      hsq (by simpa using h0.const_mul T)
    have t7 : Tendsto (fun K => Real.sqrt ((4 * (c1 * dK K) + 6 * E0) * (c1 * dK K))) atTop (𝓝 0) :=
      hsq (by simpa using ((h0.const_mul 4).add tendsto_const_nhds).mul h0)
    have t8 : Tendsto (fun K => Real.sqrt ((2 * (c2 * dK K) + 8 * ET0) * (c2 * dK K))) atTop (𝓝 0) :=
      hsq (by simpa using ((h0'.const_mul 2).add tendsto_const_nhds).mul h0')
    have hall := (((((t1.add t2).const_mul s).add
      ((((t3.const_mul |iteratedDeriv 1 ψ 0|).add (t4.const_mul L)).add t5).const_mul 2)).add
      (((t6.const_mul |r' 0|).add (t4.const_mul L)).const_mul 2)).add
      ((t6.const_mul |r' 0|).add (t7.const_mul L))).add (t8.const_mul (1 / 2))
    simpa [Bval] using hall.const_mul α⁻¹
  -- Uniform-in-`n` bound on `good`: `|galVal / N n| ≤ Bval K`
  have hunif : ∀ K n, ∀ ω ∈ GalFam.good α PL (N n) (M n),
      |galVal ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (Sm ω) / N n| ≤
        Bval K := by
    intro K n ω hω
    have hX : OpB (Xm ω) s := hω.1
    have hnp : (Fintype.card (Fin (N n)) : ℝ) = α * Fintype.card (Fin (M n)) := by
      rw [Fintype.card_fin, Fintype.card_fin]; exact D.hNM n
    have hξ : ∑ i, ω.1 i ^ 2 ≤ m * Fintype.card (Fin (N n)) := by
      rw [Fintype.card_fin]; exact hω.2
    have hp_pos : (0 : ℝ) < M n := by exact_mod_cast D.M_pos n
    have hn_pos : (0 : ℝ) < N n := by exact_mod_cast D.N_pos n
    -- Construct the gradient flow `γ` for `(Xm ω, ω.1)`
    obtain ⟨γ, hγ⟩ := gf_exists' H hlp (X := Xm ω) (r' := r') (ξ := ω.1) hL.le hr hr1
    have hsm := gf_smooth H hlp ω.1 hr1 hγ
    have hfl := gf_flow H hlp ω.1 hr1 hγ hT
    -- Galerkin rate on `zK = cpath T yL yR` vs `z = gfPath ...`
    obtain ⟨g1, g2⟩ := galerkin_rate_path (Kg := K + 1) hμ hL hs hT (by omega) hX ω.1 hψ hr (D.hgR K)
      (D.crit K n ω) hfl hsm
    set z := gfPath (Xm ω) lp r' ω.1 γ
    set d := gfD (Xm ω) lp r' ω.1 γ
    set zK := cpath T (D.yL K n ω) (D.yR K n ω)
    have hD : pathL2 T (zK.sub z) ≤ c1 * dK K * M n := by
      have e1 := gf_dsq H hlp ω.1 hs hX hμ.le hL.le hr hr1 hγ hT
      have e2 := mul_le_mul_of_nonneg_left (gradF0_le (r' := r') H hlp ω.1 hs hX hnp hξ) hcd
      have e3 : dsq T d ≤ cd * B₀ * M n := by
        rw [Fintype.card_fin] at e2; refine e1.trans (e2.trans (le_of_eq ?_)); ring
      have hDapp : Dapp (K + 1) T d ≤ dK K * M n := by
        calc Dapp (K + 1) T d = T ^ 2 * dsq T d /
              ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) := rfl
          _ ≤ T ^ 2 * (cd * B₀ * M n) /
              ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e3 (sq_nonneg T)) (hden0 K).le
          _ = dK K * M n := by simp only [dK]; ring
      exact g1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hDapp hc1)
    have hDT : ∑ j, (zK.w j T - z.w j T) ^ 2 ≤ c2 * dK K * M n := by
      have e1 := gf_dsq H hlp ω.1 hs hX hμ.le hL.le hr hr1 hγ hT
      have e2 := mul_le_mul_of_nonneg_left (gradF0_le (r' := r') H hlp ω.1 hs hX hnp hξ) hcd
      have e3 : dsq T d ≤ cd * B₀ * M n := by
        rw [Fintype.card_fin] at e2; refine e1.trans (e2.trans (le_of_eq ?_)); ring
      have hDapp : Dapp (K + 1) T d ≤ dK K * M n := by
        calc Dapp (K + 1) T d = T ^ 2 * dsq T d /
              ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) := rfl
          _ ≤ T ^ 2 * (cd * B₀ * M n) /
              ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e3 (sq_nonneg T)) (hden0 K).le
          _ = dK K * M n := by simp only [dK]; ring
      exact g2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hDapp hc2)
    -- Energy bound `pathL2 T z ≤ E0 * M n` and terminal bound `∑ z.w j T ^ 2 ≤ ET0 * M n`
    have cγ : ∀ j, Continuous fun t => γ t j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (IsGF.cont ω.1 hγ)
    have cv : ∀ i, Continuous fun t => dualV (Xm ω) lp ω.1 (γ t) i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((dualV_contDiff (X := Xm ω) ω.1 (H.lp_contDiff hlp)).continuous.comp (IsGF.cont ω.1 hγ))
    have hE : pathL2 T z ≤ E0 * M n := by
      have hpt : ∀ t ∈ Icc 0 T, z.sq t ≤ (2 * (T ^ 2 * B₀) + 2 * B₁) * M n := fun t ht => by
        have hw1 : ∑ j, z.w j t ^ 2 ≤ T ^ 2 * B₀ * M n := by
          have := gf_sq_le H hlp ω.1 hs hX hnp hξ hμ.le hr hγ ht
          rw [Fintype.card_fin] at this
          refine (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)).trans this
          rw [gf_w H hlp ω.1 hr1 hγ j t]
        have hv1 : ∑ i, z.v2 i t ^ 2 ≤ B₁ * M n := by
          have := gf_v_sq_le H hlp ω.1 hs hX hnp hξ hμ.le hr hγ ht
          rw [Fintype.card_fin] at this; exact this
        have hv2 : ∑ i, z.v1 i t ^ 2 = ∑ i, z.v2 i t ^ 2 := by rw [hfl.v12]
        have hρ1 : ∑ j, z.ρ j t ^ 2 = ∑ j, z.w j t ^ 2 :=
          Finset.sum_congr rfl fun j _ => by rw [hfl.ρw, neg_sq]
        simp only [Path.sq]; linarith
      have hm := intervalIntegral.integral_mono_on hT.le (ii_of hT (Path.int_sq hT hfl.adm))
        intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
      exact hm.trans (le_of_eq (by simp only [E0]; ring))
    have hET : ∑ j, z.w j T ^ 2 ≤ ET0 * M n := by
      have := gf_sq_le H hlp ω.1 hs hX hnp hξ hμ.le hr hγ (right_mem_Icc.2 hT.le)
      rw [Fintype.card_fin] at this
      refine (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)).trans this
      rw [gf_w H hlp ω.1 hr1 hγ j T]
    -- Identify `galVal ... (Sm ω)` with `actRed ... zK`
    have hSCψ : ∀ i, SC (fun v => ψ v + ω.1 i * v) (fun v => iteratedDeriv 1 ψ v + ω.1 i) (1 / A) := fun i =>
      H.sc (ω.1 i)
    have hAdmK : zK.Adm T :=
      ⟨fun j => memLp_cont hT (continuous_ser T (Ac T (D.yR K n ω j))).continuousOn,
       fun i => memLp_cont hT (continuous_ser T (Rc (D.yL K n ω i))).continuousOn,
       fun i => memLp_cont hT (continuous_ser T (Lc (D.yL K n ω i))).continuousOn,
       fun j => memLp_cont hT (continuous_ser T (Rc (D.yR K n ω j))).continuousOn⟩
    have hval_act : galVal ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (Sm ω) =
        actRed (Xm ω) (fun i v => ψ v + ω.1 i * v) r r' T zK := by
      have h1 := galVal_eq_act (H.cont 0 (by norm_num)) hSCr.cont hT
        ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (hfL K) (hfR K) (Sm ω)
      rw [GalFam.Tm_Sm] at h1
      have hdK_rho := dAct_cpath_rho (H.cont 1 (by norm_num)) hr.cont hT (D.hgR K) ω.1 (D.crit K n ω)
      have h2 := act_eq_actRed (X := Xm ω) hT hSCψ hSCr hr.lip hAdmK hdK_rho
      exact h1.trans h2
    have hact0 : actRed (Xm ω) (fun i v => ψ v + ω.1 i * v) r r' T z = 0 :=
      actRed_flow (X := Xm ω) hT hSCψ hSCr hr.lip hfl
    have hξ' : ∑ i, ω.1 i ^ 2 ≤ m * α * M n := by
      have := hξ; rw [hnp, Fintype.card_fin] at this; linarith
    -- Apply `abs_actRed_le_of_flow` and divide by `N n = α * M n`
    have hdKK : 0 ≤ dK K := hdK0 K
    have hbound := abs_actRed_le_of_flow hT hs hL.le hX ω.1 H.hd0 hψ.lip hdr hr.lip
      hAdmK hfl.adm hfl.v12 hfl.ρw hact0 (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) hD hE hDT hET hξ'
    rw [Fintype.card_fin, Fintype.card_fin, D.hNM n] at hbound
    rw [hval_act, abs_div, abs_of_pos hn_pos, D.hNM n]
    -- Factor `M n` out of every square root in `hbound`
    have hpull : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        Real.sqrt ((a * M n) * (b * M n)) = Real.sqrt (a * b) * M n := fun a b ha hb => by
      have e : (a * M n) * (b * M n) = (a * b) * (M n) ^ 2 := by ring
      rw [e, Real.sqrt_mul (mul_nonneg ha hb), Real.sqrt_sq hp_pos.le]
    have e1 : Real.sqrt (c1 * dK K * M n * (2 * (c1 * dK K * M n) + 2 * (E0 * M n))) =
        Real.sqrt (c1 * dK K * (2 * (c1 * dK K) + 2 * E0)) * M n := by
      have : 2 * (c1 * dK K * M n) + 2 * (E0 * M n) = (2 * (c1 * dK K) + 2 * E0) * M n := by ring
      rw [this]; exact hpull _ _ (by positivity) (by positivity)
    have e2 : Real.sqrt (E0 * M n * (c1 * dK K * M n)) = Real.sqrt (E0 * (c1 * dK K)) * M n :=
      hpull _ _ hE0 (by positivity)
    have e3 : Real.sqrt (T * (α * M n) * (c1 * dK K * M n)) = Real.sqrt (T * α * (c1 * dK K)) * M n := by
      have : T * (α * M n) = (T * α) * M n := by ring
      rw [this]; exact hpull _ _ (by positivity) (by positivity)
    have e4 : Real.sqrt (4 * (2 * (c1 * dK K * M n) + 2 * (E0 * M n)) * (c1 * dK K * M n)) =
        Real.sqrt (4 * (2 * (c1 * dK K) + 2 * E0) * (c1 * dK K)) * M n := by
      have : 4 * (2 * (c1 * dK K * M n) + 2 * (E0 * M n)) = (4 * (2 * (c1 * dK K) + 2 * E0)) * M n := by ring
      rw [this]; exact hpull _ _ (by positivity) (by positivity)
    have e5 : Real.sqrt (T * (m * α * M n) * (c1 * dK K * M n)) = Real.sqrt (T * (m * α) * (c1 * dK K)) * M n := by
      have : T * (m * α * M n) = (T * (m * α)) * M n := by ring
      rw [this]; exact hpull _ _ (by positivity) (by positivity)
    have e6 : Real.sqrt (T * M n * (c1 * dK K * M n)) = Real.sqrt (T * (c1 * dK K)) * M n :=
      hpull _ _ hT.le (by positivity)
    have e7 : Real.sqrt ((4 * (c1 * dK K * M n) + 6 * (E0 * M n)) * (c1 * dK K * M n)) =
        Real.sqrt ((4 * (c1 * dK K) + 6 * E0) * (c1 * dK K)) * M n := by
      have : 4 * (c1 * dK K * M n) + 6 * (E0 * M n) = (4 * (c1 * dK K) + 6 * E0) * M n := by ring
      rw [this]; exact hpull _ _ (by positivity) (by positivity)
    have e8 : Real.sqrt ((2 * (c2 * dK K * M n) + 8 * (ET0 * M n)) * (c2 * dK K * M n)) =
        Real.sqrt ((2 * (c2 * dK K) + 8 * ET0) * (c2 * dK K)) * M n := by
      have : 2 * (c2 * dK K * M n) + 8 * (ET0 * M n) = (2 * (c2 * dK K) + 8 * ET0) * M n := by ring
      rw [this]; exact hpull _ _ (by positivity) (by positivity)
    rw [e1, e2, e3, e4, e5, e6, e7, e8] at hbound
    rw [div_le_iff₀ (mul_pos hα hp_pos)]
    have eB : Bval K * (α * M n) =
        (s * (Real.sqrt (c1 * dK K * (2 * (c1 * dK K) + 2 * E0)) + Real.sqrt (E0 * (c1 * dK K)))
        + 2 * (|iteratedDeriv 1 ψ 0| * Real.sqrt (T * α * (c1 * dK K))
            + L * Real.sqrt (4 * (2 * (c1 * dK K) + 2 * E0) * (c1 * dK K))
            + Real.sqrt (T * (m * α) * (c1 * dK K)))
        + 2 * (|r' 0| * Real.sqrt (T * (c1 * dK K))
            + L * Real.sqrt (4 * (2 * (c1 * dK K) + 2 * E0) * (c1 * dK K)))
        + (|r' 0| * Real.sqrt (T * (c1 * dK K))
            + L * Real.sqrt ((4 * (c1 * dK K) + 6 * E0) * (c1 * dK K)))
        + 1 / 2 * Real.sqrt ((2 * (c2 * dK K) + 8 * ET0) * (c2 * dK K))) * M n := by
      simp only [Bval]; field_simp [hα.ne']
    rw [eB]
    linarith
  -- Deduce `|(D.S K).valLim| ≤ Bval K` for every `K`
  have hlim_le : ∀ K, |(D.S K).valLim| ≤ Bval K := by
    intro K
    by_contra hgt; push Not at hgt
    set ε : ℝ := (|(D.S K).valLim| - Bval K) / 2
    have hε_def : ε = (|(D.S K).valLim| - Bval K) / 2 := rfl
    have hε : 0 < ε := by linarith
    have h1 := D.good_tendsto hM hm4
    have h2 := D.val_tendsto_prob hM K (hGL K) (hGR K) hε
    have h1' : ∀ᶠ n in atTop, (Pc (Fin (N n)) (Fin (M n)) PL).real (GalFam.good α PL (N n) (M n))ᶜ < 1 / 2 :=
      h1.eventually (gt_mem_nhds (by norm_num))
    have h2' : ∀ᶠ n in atTop, (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | ε ≤ |galVal ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (Sm ω) / N n -
          (D.S K).valLim|} < 1 / 2 :=
      h2.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨n, hn1, hn2⟩ := (h1'.and h2').exists
    -- Every `ω` lies in either `(good)ᶜ` or `{ε ≤ |V/N - valLim|}`
    have huniv : (Set.univ : Set (Ωc (Fin (N n)) (Fin (M n)))) ⊆
        (GalFam.good α PL (N n) (M n))ᶜ ∪
        {ω | ε ≤ |galVal ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (Sm ω) / N n -
          (D.S K).valLim|} := by
      intro ω _
      by_cases hg : ω ∈ GalFam.good α PL (N n) (M n)
      · right
        simp only [Set.mem_ofPred_eq]
        have hu := hunif K n ω hg
        have htri := abs_sub_abs_le_abs_sub ((D.S K).valLim)
          (galVal ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (Sm ω) / N n)
        rw [abs_sub_comm] at htri
        linarith
      · exact Or.inl hg
    have hprob1 : (Pc (Fin (N n)) (Fin (M n)) PL).real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    have hle1 := (measureReal_mono huniv (measure_ne_top (Pc (Fin (N n)) (Fin (M n)) PL) _)).trans
      (measureReal_union_le _ _)
    rw [hprob1] at hle1
    linarith
  exact squeeze_zero_norm hlim_le hBval_tendsto

/-- **Continuous-time BEN value identity (`thm:ben-ct` remark)**: `lim_{K → ∞} (v₀(K) + c⋆(K)) = 0` for
`Φ(w) = Σ_i ℓ((Xw)_i − ξ_i) + λ|w|²/2`. -/
theorem ben_ct_value {ψ lp : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄')
    (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) {T α lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    {N M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {PL : Measure ℝ} [IsProbabilityMeasure PL]
    (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL)
    (D : GalFam ψ (fun x => lam * x) T α PL N M)
    (hFL : ∀ K, D.FL K = sideL H hT hlam (Kg := K + 1))
    (hFR : ∀ K, D.FR K = sideR H hT hlam (Kg := K + 1)) :
    Tendsto (fun K => (D.S K).valLim) atTop (𝓝 0) := by
  have hSCr : SC (fun x => lam / 2 * x ^ 2) (fun x => lam * x) (min lam (1 / A)) :=
    { cont := continuous_const.mul (continuous_id.pow 2)
      low := fun a b => by
        have h1 : min lam (1 / A) ≤ lam := min_le_left _ _
        nlinarith [sq_nonneg (b - a)]
      growth := ⟨|lam / 2|, fun u => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
        nlinarith [abs_nonneg (lam / 2)]⟩ }
  exact D.ct_value hM hT H hlp (μ := min lam (1 / A)) (L := max lam κ')
    (lt_min hlam (one_div_pos.2 H.hA)) (lt_max_of_lt_left hlam)
    (H.ml.weaken (min_le_right _ _) (le_max_right _ _))
    ((ml_lin hlam.le).weaken (min_le_left _ _) (le_max_left _ _))
    (contDiff_const.mul contDiff_id)
    (fun u => by
      have := ((hasDerivAt_pow 2 u).const_mul (lam / 2))
      exact this.congr_deriv (by ring))
    hSCr (norm4 hm4)
    (fun K => by rw [hFL K]; rfl)
    (fun K y => by
      rw [hFR K]
      show 1 / 2 * ⟪QR lam T y, y⟫ = _
      rw [fR_eq lam hT y]
      congr 1
      refine integral_congr fun t _ => ?_
      have hrc : (fun l => y.ofLp (Sum.inr l)) = Rc y := rfl
      simp only [Ac, hrc, neg_sq, sq]
      ring)
    (fun K => by rw [hFL K]; exact growthL H hT hlam PL hm4)
    (fun K => by rw [hFR K]; exact growthR H hT hlam)

/-- **Continuous-time regularised BEN value identity (`thm:reg` remark)**: `lim_{K → ∞} (v₀(K) + c⋆(K)) = 0` for
`Φ(w) = Σ_i ℓ((Xw)_i − ξ_i) + Σ_j r(w_j)` with strongly convex `r`. -/
theorem reg_ct_value {ψ lp r : ℝ → ℝ} {A κ' B₃' B₄' Ar Mr B₃ B₄ : ℝ}
    (H : PsiHyp ψ A κ' B₃' B₄') (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u)
    (Hr : PsiHyp r Ar Mr B₃ B₄) {T α : ℝ} (hT : 0 < T)
    {N M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {PL : Measure ℝ} [IsProbabilityMeasure PL]
    (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL)
    (D : GalFam ψ (iteratedDeriv 1 r) T α PL N M)
    (hFL : ∀ K, D.FL K = sideL H hT Hr.inv_pos (Kg := K + 1))
    (hFR : ∀ K, D.FR K = sideRreg Hr T H.hA hT (Kg := K + 1)) :
    Tendsto (fun K => (D.S K).valLim) atTop (𝓝 0) := by
  have hSCr : SC r (iteratedDeriv 1 r) (min (1 / Ar) (1 / A)) := by
    have h0 := Hr.sc 0
    simp only [zero_mul, add_zero] at h0
    exact { cont := h0.cont
            low := fun a b => by
              have h1 := h0.low a b
              have h2 : min (1 / Ar) (1 / A) ≤ 1 / Ar := min_le_left _ _
              nlinarith [sq_nonneg (b - a)]
            growth := h0.growth }
  exact D.ct_value hM hT H hlp (μ := min (1 / Ar) (1 / A)) (L := max Mr κ')
    (lt_min Hr.inv_pos (one_div_pos.2 H.hA)) (lt_max_of_lt_left Hr.κ_pos)
    (H.ml.weaken (min_le_right _ _) (le_max_right _ _))
    (Hr.ml.weaken (min_le_left _ _) (le_max_left _ _))
    (Hr.cd1.of_le (by norm_num))
    Hr.hd0 hSCr (norm4 hm4)
    (fun K => by rw [hFL K]; rfl)
    (fun K y => by
      rw [hFR K]
      show fReg r T y = _
      exact fReg_eq (Hr.cont 0 (by norm_num)) hT y)
    (fun K => by rw [hFL K]; exact growthL H hT Hr.inv_pos PL hm4)
    (fun K => by rw [hFR K]; exact growthReg H hT Hr)

end MainTheorem

end FrozenCGMT.BENRow
