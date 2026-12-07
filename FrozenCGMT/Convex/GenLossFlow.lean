/-
**Gradient flow existence, uniform `(ε, δ)` stability (`lem:gfstab`), and Galerkin `O(1/K)` rate
(`lem:galerkin`) for arbitrary smooth convex parametric losses `ℓ(y, z)`**.

Provides the continuous-time analytic foundations for `thm:convex` with general parametric losses
`GenLossHyp ℓ A B₃ B₄` and merely convex regularisers `LossHyp r L C₃ C₄`:
* `crit_dAct_gen`, `galerkin_rate_path_gen`: **`lem:galerkin`** for parametric `L`-rows `ψ : ι → ℝ → ℝ`
  (generalising `BEN/GalerkinConcrete.galerkin_rate_path` from residual losses to arbitrary per-row conjugates).
* `ΦGen`, `GGen`, `vGen`: the empirical objective `∑_i ℓ(y_i, (Xw)_i) + ∑_j r(w_j)`, its gradient, and dual field.
* `gfstab_genLoss_exists`: global existence of the unregularised flow `w₀` and the `c = 0` regularised flow
  `w_{ε,δ}` of `ΦGen + (ε/2)‖w‖² + (δ/2)‖Xw‖²`, together with all three uniform `(ε, δ)` stability bounds of
  `lem:gfstab` and the dual-variable bound `‖v_{ε,δ}(t) − v₀(t)‖ ≤ A‖X‖‖w_{ε,δ}(t) − w₀(t)‖ + δ‖X w_{ε,δ}(t)‖`.
-/
import FrozenCGMT.Convex.GenLoss
import FrozenCGMT.Convex.GFStabExist
import FrozenCGMT.BEN.GalerkinConcrete

open MeasureTheory intervalIntegral RealInnerProductSpace Matrix Set Filter
open scoped NNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

open FrozenCGMT.Legendre FrozenCGMT.BENP

/-! ### Part 1: `lem:galerkin` for parametric `L`-rows `ψ : ι → ℝ → ℝ` -/

section GalerkinGen

variable {Kg : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

/-- **The parametric Galerkin saddle is a zero of the BEN operator on `V_K`** for arbitrary per-row
conjugates `ψ : ι → ℝ → ℝ`. -/
theorem crit_dAct_gen {X : ι → κ → ℝ} {ψ : ι → ℝ → ℝ} (hψ : ∀ i, Continuous (iteratedDeriv 1 (ψ i)))
    {r' : ℝ → ℝ} (hr : Continuous r') {gR : EB → EB} {T : ℝ} (hT : 0 < T) (hR : RPair T gR r')
    {yL : ι → EB} {yR : κ → EB} (h : Crit X (fun i => gL (ψ i) T 0) gR yL yR)
    (ηL : ι → EB) (ηR : κ → EB) :
    dAct X (fun i => iteratedDeriv 1 (ψ i)) r' T (cpath T yL yR) (cpath T ηL ηR) = 0 := by
  have cs : ∀ c : Fin Kg → ℝ, Continuous (ser T c) := fun c => continuous_ser T c
  have cw : ∀ c : Fin Kg → ℝ, Continuous (wpath T c) := fun c => continuous_wpath hT c
  have h1 : ∀ i, ⟪gL (ψ i) T 0 (yL i), Jd sL (ηL i)⟫ =
      ∫ t in (0 : ℝ)..T, (iteratedDeriv 1 (ψ i) (ser T (Rc (yL i)) t) * ser T (Rc (ηL i)) t +
        iteratedDeriv 1 (ψ i) (ser T (Lc (yL i)) t) * ser T (Lc (ηL i)) t) := fun i => by
    have hp := gL_pair (hψ i) hT 0 (yL i) (ηL i)
    simpa [add_zero] using hp
  have h2 : ∀ j, ⟪gR (yR j), Jd sR (ηR j)⟫ =
      (∫ t in (0 : ℝ)..T, (r' (wpath T (Ac T (yR j)) t) * wpath T (Ac T (ηR j)) t -
        r' (-ser T (Rc (yR j)) t) * ser T (Rc (ηR j)) t +
        (ser T (Rc (yR j)) t * ser T (Ac T (ηR j)) t - ser T (Rc (ηR j)) t * ser T (Ac T (yR j)) t))) +
      wpath T (Ac T (yR j)) T * wpath T (Ac T (ηR j)) T := fun j => hR (yR j) (ηR j)
  have hsum : ∑ i, ⟪∑ j, X i j • yR j + gL (ψ i) T 0 (yL i), Jd sL (ηL i)⟫ +
      ∑ j, ⟪∑ i, X i j • yL i + gR (yR j), Jd sR (ηR j)⟫ = 0 := by
    simp [h.l, h.r]
  have eL : ∀ i, ⟪∑ j, X i j • yR j + gL (ψ i) T 0 (yL i), Jd sL (ηL i)⟫ =
      (∑ j, X i j * ⟪yR j, Jd sL (ηL i)⟫) + ⟪gL (ψ i) T 0 (yL i), Jd sL (ηL i)⟫ := fun i => by
    simp [inner_add_left, sum_inner, real_inner_smul_left]
  have eR : ∀ j, ⟪∑ i, X i j • yL i + gR (yR j), Jd sR (ηR j)⟫ =
      (∑ i, X i j * ⟪yL i, Jd sR (ηR j)⟫) + ⟪gR (yR j), Jd sR (ηR j)⟫ := fun j => by
    simp [inner_add_left, sum_inner, real_inner_smul_left]
  simp_rw [eL, eR, Finset.sum_add_distrib] at hsum
  have cL' : ∑ i, ∑ j, X i j * ⟪yR j, Jd sL (ηL i)⟫ =
      ∫ t in (0 : ℝ)..T, (bil X (fun i => ser T (Rc (ηL i)) t) (fun j => ser T (Rc (yR j)) t) -
        bil X (fun i => ser T (Lc (ηL i)) t) (fun j => wpath T (Ac T (yR j)) t)) := by
    have e : ∀ i j, ⟪yR j, Jd sL (ηL i)⟫ = ⟪Jd sL (ηL i), yR j⟫ := fun i j => real_inner_comm _ _
    simp_rw [e]
    have hcp := coupling_eq hT X (fun i => Jd sL (ηL i)) yR
    rw [hcp]
    have hL1 : ∀ i t, ser T (Lc (Jd sL (ηL i))) t = -ser T (Lc (ηL i)) t := fun i t => by
      have : Lc (Jd sL (ηL i)) = -Lc (ηL i) := by funext l; simp [Lc, sL]
      rw [this, ser_neg]
    have hR1 : ∀ i t, ser T (Rc (Jd sL (ηL i))) t = ser T (Rc (ηL i)) t := fun i t => by
      have : Rc (Jd sL (ηL i)) = Rc (ηL i) := by funext l; simp [Rc, sL]
      rw [this]
    refine integral_congr fun t _ => ?_
    simp only [bil, cpath_w]
    simp only [cpath, hL1, hR1, neg_mul, Finset.sum_neg_distrib]; ring
  have cR' : ∑ j, ∑ i, X i j * ⟪yL i, Jd sR (ηR j)⟫ =
      ∫ t in (0 : ℝ)..T, (bil X (fun i => ser T (Lc (yL i)) t) (fun j => wpath T (Ac T (ηR j)) t) -
        bil X (fun i => ser T (Rc (yL i)) t) (fun j => ser T (Rc (ηR j)) t)) := by
    rw [Finset.sum_comm]
    have hcp := coupling_eq hT X yL (fun j => Jd sR (ηR j))
    rw [hcp]
    have hA1 : ∀ j t, wpath T (Ac T (Jd sR (ηR j))) t = wpath T (Ac T (ηR j)) t := fun j t => by
      rw [Ac_JR]
    have hR1 : ∀ j t, ser T (Rc (Jd sR (ηR j))) t = -ser T (Rc (ηR j)) t := fun j t => by
      rw [Rc_JR, ser_neg]
    refine integral_congr fun t _ => ?_
    simp only [bil, cpath_w]
    simp only [cpath, hA1, hR1, mul_neg, Finset.sum_neg_distrib]; ring
  -- combine all integrals into `dAct`
  have kL : ∀ i, Continuous fun t =>
      iteratedDeriv 1 (ψ i) (ser T (Rc (yL i)) t) * ser T (Rc (ηL i)) t +
        iteratedDeriv 1 (ψ i) (ser T (Lc (yL i)) t) * ser T (Lc (ηL i)) t := fun i =>
    (((hψ i).comp (cs _)).mul (cs _)).add (((hψ i).comp (cs _)).mul (cs _))
  have kR : ∀ j, Continuous fun t =>
      r' (wpath T (Ac T (yR j)) t) * wpath T (Ac T (ηR j)) t -
        r' (-ser T (Rc (yR j)) t) * ser T (Rc (ηR j)) t +
        (ser T (Rc (yR j)) t * ser T (Ac T (ηR j)) t - ser T (Rc (ηR j)) t * ser T (Ac T (yR j)) t) := fun j =>
    (((hr.comp (cw _)).mul (cw _)).sub ((hr.comp (cs _).neg).mul (cs _))).add
      (((cs _).mul (cs _)).sub ((cs _).mul (cs _)))
  have cb : ∀ (u : ι → ℝ → ℝ) (x : κ → ℝ → ℝ), (∀ i, Continuous (u i)) → (∀ j, Continuous (x j)) →
      Continuous fun t => bil X (fun i => u i t) (fun j => x j t) := fun u x hu hx =>
    continuous_finsetSum _ fun i _ => (hu i).mul (continuous_finsetSum _ fun j _ => continuous_const.mul (hx j))
  have k1 : Continuous fun t =>
      bil X (fun i => ser T (Rc (ηL i)) t) (fun j => ser T (Rc (yR j)) t) -
        bil X (fun i => ser T (Lc (ηL i)) t) (fun j => wpath T (Ac T (yR j)) t) :=
    (cb _ _ (fun _ => cs _) (fun _ => cs _)).sub (cb _ _ (fun _ => cs _) (fun _ => cw _))
  have k2 : Continuous fun t =>
      bil X (fun i => ser T (Lc (yL i)) t) (fun j => wpath T (Ac T (ηR j)) t) -
        bil X (fun i => ser T (Rc (yL i)) t) (fun j => ser T (Rc (ηR j)) t) :=
    (cb _ _ (fun _ => cs _) (fun _ => cw _)).sub (cb _ _ (fun _ => cs _) (fun _ => cs _))
  have ksL : Continuous fun t => ∑ i,
      (iteratedDeriv 1 (ψ i) (ser T (Rc (yL i)) t) * ser T (Rc (ηL i)) t +
        iteratedDeriv 1 (ψ i) (ser T (Lc (yL i)) t) * ser T (Lc (ηL i)) t) :=
    continuous_finsetSum _ fun i _ => kL i
  have ksR : Continuous fun t => ∑ j,
      (r' (wpath T (Ac T (yR j)) t) * wpath T (Ac T (ηR j)) t -
        r' (-ser T (Rc (yR j)) t) * ser T (Rc (ηR j)) t +
        (ser T (Rc (yR j)) t * ser T (Ac T (ηR j)) t - ser T (Rc (ηR j)) t * ser T (Ac T (yR j)) t)) :=
    continuous_finsetSum _ fun j _ => kR j
  have sL_eq : ∑ i, ⟪gL (ψ i) T 0 (yL i), Jd sL (ηL i)⟫ =
      ∫ t in (0 : ℝ)..T, ∑ i, (iteratedDeriv 1 (ψ i) (ser T (Rc (yL i)) t) * ser T (Rc (ηL i)) t +
        iteratedDeriv 1 (ψ i) (ser T (Lc (yL i)) t) * ser T (Lc (ηL i)) t) := by
    simp_rw [h1]
    exact (intervalIntegral.integral_finsetSum fun i _ => (kL i).intervalIntegrable _ _).symm
  have sR_eq : ∑ j, ⟪gR (yR j), Jd sR (ηR j)⟫ =
      (∫ t in (0 : ℝ)..T, ∑ j, (r' (wpath T (Ac T (yR j)) t) * wpath T (Ac T (ηR j)) t -
        r' (-ser T (Rc (yR j)) t) * ser T (Rc (ηR j)) t +
        (ser T (Rc (yR j)) t * ser T (Ac T (ηR j)) t - ser T (Rc (ηR j)) t * ser T (Ac T (yR j)) t))) +
      ∑ j, wpath T (Ac T (yR j)) T * wpath T (Ac T (ηR j)) T := by
    simp_rw [h2]
    rw [Finset.sum_add_distrib]
    congr 1
    exact (intervalIntegral.integral_finsetSum fun j _ => (kR j).intervalIntegrable _ _).symm
  rw [cL', cR', sL_eq, sR_eq] at hsum
  have hall : (∫ t in (0 : ℝ)..T, (bil X (fun i => ser T (Rc (ηL i)) t) (fun j => ser T (Rc (yR j)) t) -
        bil X (fun i => ser T (Lc (ηL i)) t) (fun j => wpath T (Ac T (yR j)) t))) +
      (∫ t in (0 : ℝ)..T, ∑ i, (iteratedDeriv 1 (ψ i) (ser T (Rc (yL i)) t) * ser T (Rc (ηL i)) t +
        iteratedDeriv 1 (ψ i) (ser T (Lc (yL i)) t) * ser T (Lc (ηL i)) t)) +
      ((∫ t in (0 : ℝ)..T, (bil X (fun i => ser T (Lc (yL i)) t) (fun j => wpath T (Ac T (ηR j)) t) -
        bil X (fun i => ser T (Rc (yL i)) t) (fun j => ser T (Rc (ηR j)) t))) +
      (∫ t in (0 : ℝ)..T, ∑ j, (r' (wpath T (Ac T (yR j)) t) * wpath T (Ac T (ηR j)) t -
        r' (-ser T (Rc (yR j)) t) * ser T (Rc (ηR j)) t +
        (ser T (Rc (yR j)) t * ser T (Ac T (ηR j)) t - ser T (Rc (ηR j)) t * ser T (Ac T (yR j)) t)))) =
      ∫ t in (0 : ℝ)..T, (dlag0 X (fun i => iteratedDeriv 1 (ψ i)) r' (cpath T yL yR) (cpath T ηL ηR) t +
        dcpl (cpath T yL yR) (cpath T ηL ηR) t) := by
    rw [← intervalIntegral.integral_add (k1.intervalIntegrable _ _) (ksL.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (k2.intervalIntegrable _ _) (ksR.intervalIntegrable _ _),
      ← intervalIntegral.integral_add ((k1.add ksL : Continuous fun _ => _ + _).intervalIntegrable _ _)
        ((k2.add ksR : Continuous fun _ => _ + _).intervalIntegrable _ _)]
    refine integral_congr fun t _ => ?_
    simp only [dlag0, dcpl, cpath_w]
    simp only [cpath, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [dAct]
  simp only [cpath_w]
  linarith

/-- **`lem:galerkin` for parametric `L`-rows `ψ : ι → ℝ → ℝ` and a smooth gradient flow**: the squared
`L²` distance and terminal error bound. -/
theorem galerkin_rate_path_gen {μ L s T : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hs : 0 ≤ s) (hT : 0 < T) (hK : 1 ≤ Kg)
    {X : ι → κ → ℝ} (hX : ∀ (u : ι → ℝ) (x : κ → ℝ), bil X u x ^ 2 ≤ s ^ 2 * (∑ i, u i ^ 2) * ∑ j, x j ^ 2)
    {ψ : ι → ℝ → ℝ} {r' : ℝ → ℝ} (hψ : ∀ i, ML (iteratedDeriv 1 (ψ i)) μ L) (hr : ML r' μ L)
    {gR : EB → EB} (hR : RPair T gR r') {yL : ι → EB} {yR : κ → EB}
    (h : Crit X (fun i => gL (ψ i) T 0) gR yL yR) {z d : Path ι κ}
    (hz : Flow X (fun i => iteratedDeriv 1 (ψ i)) r' T z) (hd : Smooth z d) :
    (∫ t in (0 : ℝ)..T, ((cpath T yL yR).sub z).sq t) ≤ (2 * ((L + s) ^ 2 / μ ^ 2) + 2) * Dapp Kg T d ∧
      ∑ j, ((cpath T yL yR).w j T - z.w j T) ^ 2 ≤ (L + s) ^ 2 / (2 * μ) * Dapp Kg T d := by
  set ψ' : ι → ℝ → ℝ := fun i => iteratedDeriv 1 (ψ i)
  set zK := cpath T yL yR
  set zh := cpath T (hatL (Kg := Kg) T z) (hatR T z)
  have aK : zK.Adm T := cpath_adm hT _ _
  have ah : zh.Adm T := cpath_adm hT _ _
  have hsub : zK.sub zh = cpath T (yL - hatL T z) (yR - hatR T z) := cpath_sub _ _ _ _ _
  have orth : dAct X ψ' r' T zK (zK.sub zh) = dAct X ψ' r' T z (zK.sub zh) := by
    rw [dAct_flow hT hz (aK.sub ah), hsub]
    exact crit_dAct_gen (fun i => (hψ i).cont) hr.cont hT hR h _ _
  have hD : ∫ t in (0 : ℝ)..T, dcpl (z.sub zh) (zK.sub zh) t = 0 := by
    have hzh := hat_eq (Kg := Kg) hT z
    rw [hsub]
    have k1 : ∀ j, Continuous fun t => (z.ρ j t - ser T (cf (Kg := Kg) T (z.ρ j)) t) *
        ser T (Ac T (yR j - hatR T z j)) t := fun j =>
      ((cont_of_deriv (hd.ρ j)).sub (continuous_ser _ _)).mul (continuous_ser _ _)
    have k2 : ∀ j, Continuous fun t => (z.a j t - ser T (cf (Kg := Kg) T (z.a j)) t) *
        ser T (Rc (yR j - hatR T z j)) t := fun j =>
      ((cont_of_deriv (hd.a j)).sub (continuous_ser _ _)).mul (continuous_ser _ _)
    have e : ∀ t, dcpl (z.sub zh) (cpath T (yL - hatL T z) (yR - hatR T z)) t =
        (∑ j, (z.ρ j t - ser T (cf (Kg := Kg) T (z.ρ j)) t) * ser T (Ac T (yR j - hatR T z j)) t) -
        ∑ j, (z.a j t - ser T (cf (Kg := Kg) T (z.a j)) t) * ser T (Rc (yR j - hatR T z j)) t := by
      intro t; simp only [zh, hzh, dcpl, Path.sub, cpath]; congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp_rw [e]
    rw [int_sub (continuous_finsetSum _ fun j _ => k1 j) (continuous_finsetSum _ fun j _ => k2 j),
      intervalIntegral.integral_finsetSum fun j _ => (k1 j).intervalIntegrable _ _,
      intervalIntegral.integral_finsetSum fun j _ => (k2 j).intervalIntegrable _ _,
      Finset.sum_eq_zero fun j _ => orth_ser hT (cont_of_deriv (hd.ρ j)) _,
      Finset.sum_eq_zero fun j _ => orth_ser hT (cont_of_deriv (hd.a j)) _, sub_zero]
  have hB : ∀ j, z.w j T = zh.w j T := by
    intro j
    have h0 := boundary_T hT (cont_of_deriv (hd.a j)).continuousOn hK
    simp_rw [PT_ser hT] at h0
    rw [int_sub (cont_of_deriv (hd.a j)) (continuous_ser _ _)] at h0
    have h1 : zh.a j = ser T (cf (Kg := Kg) T (z.a j)) := by simp only [zh, hat_eq hT]
    show prim (z.a j) T = prim (zh.a j) T
    rw [h1]; exact sub_eq_zero.1 h0
  have main := galerkin_path hμ hL hs hψ hr hX hT aK hz.adm ah orth hD hB
  have happ := approx_path hT hK hd
  set D := ∫ t in (0 : ℝ)..T, (z.sub zh).sq t
  set E := ∫ t in (0 : ℝ)..T, (zK.sub zh).sq t
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hT.le fun t _ => Path.sq_nonneg' _ _
  have hW : 0 ≤ ∑ j, (zK.w j T - z.w j T) ^ 2 := by positivity
  have hcD : (L + s) ^ 2 / (2 * μ) * D ≤ (L + s) ^ 2 / (2 * μ) * Dapp Kg T d :=
    mul_le_mul_of_nonneg_left happ (by positivity)
  refine ⟨?_, by nlinarith [mul_nonneg hμ.le hE]⟩
  have hEb : E ≤ (L + s) ^ 2 / μ ^ 2 * Dapp Kg T d := by
    have h1 : μ / 2 * E ≤ (L + s) ^ 2 / (2 * μ) * Dapp Kg T d := by linarith
    have h2 : (L + s) ^ 2 / μ ^ 2 * Dapp Kg T d = 2 / μ * ((L + s) ^ 2 / (2 * μ) * Dapp Kg T d) := by field_simp
    have h3 : E = 2 / μ * (μ / 2 * E) := by field_simp
    rw [h2, h3]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hpt : ∀ t ∈ Set.Icc 0 T, (zK.sub z).sq t ≤ 2 * (zK.sub zh).sq t + 2 * (z.sub zh).sq t := by
    intro t ht
    have q : ∀ a b c : ℝ, (a - b) ^ 2 ≤ 2 * (a - c) ^ 2 + 2 * (b - c) ^ 2 := fun a b c => by
      nlinarith [sq_nonneg ((a - c) + (b - c))]
    simp only [Path.sq, Path.w_sub hT aK hz.adm _ ht, Path.w_sub hT aK ah _ ht, Path.w_sub hT hz.adm ah _ ht]
    simp only [Path.sub, mul_add, Finset.mul_sum]
    have l1 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset κ)) => q (zK.w j t) (z.w j t) (zh.w j t)
    have l2 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) => q (zK.v2 j t) (z.v2 j t) (zh.v2 j t)
    have l3 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) => q (zK.v1 j t) (z.v1 j t) (zh.v1 j t)
    have l4 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset κ)) => q (zK.ρ j t) (z.ρ j t) (zh.ρ j t)
    rw [Finset.sum_add_distrib] at l1 l2 l3 l4; linarith
  have i1 := Path.int_sq hT (aK.sub hz.adm)
  have i2 := Path.int_sq hT (aK.sub ah)
  have i3 := Path.int_sq hT (hz.adm.sub ah)
  have hi := intervalIntegral.integral_mono_on hT.le (ii_of hT i1)
    (ii_of hT ((i2.const_mul 2).add (i3.const_mul 2))) hpt
  have hadd : ∫ t in (0 : ℝ)..T, (2 * (zK.sub zh).sq t + 2 * (z.sub zh).sq t) = 2 * E + 2 * D := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_add (ii_of hT (i2.const_mul 2)) (ii_of hT (i3.const_mul 2))
  linarith [hi.trans_eq hadd]

end GalerkinGen

/-! ### Part 2: Gradient flow existence & uniform `(ε, δ)` stability (`lem:gfstab`) for general `ℓ(y, z)` -/

section GFStabGen

variable {ι κ Ξ : Type*} [Fintype ι] [Fintype κ] [TopologicalSpace Ξ]

/-- Linear operator `X : ℝ^κ →L[ℝ] ℝ^ι`. -/
noncomputable def Xclm (X : ι → κ → ℝ) : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 fun i => ∑ j, X i j * w j
      map_add' := fun u v => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by ext i; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring }

/-- Empirical objective `Φ₀(w) = ∑_i ℓ(y_i, (Xw)_i) + ∑_j r(w_j)` for a parametric loss `ℓ(y, z)`. -/
noncomputable def ΦGen (ℓ : Ξ → ℝ → ℝ) (r : ℝ → ℝ) (X : ι → κ → ℝ) (y : ι → Ξ)
    (w : EuclideanSpace ℝ κ) : ℝ :=
  ∑ i, ℓ (y i) ((Xclm X w) i) + ∑ j, r (w j)

/-- Dual vector `v(u)_i = ℓ'(y_i, u_i)`. -/
noncomputable def vGen (ℓ : Ξ → ℝ → ℝ) (y : ι → Ξ) (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => iteratedDeriv 1 (ℓ (y i)) (u i)

/-- Gradient `G₀(w) = Xᵀ vGen(Xw) + r'(w)` of `ΦGen`. -/
noncomputable def GGen (ℓ : Ξ → ℝ → ℝ) (r : ℝ → ℝ) (X : ι → κ → ℝ) (y : ι → Ξ)
    (w : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  (ContinuousLinearMap.adjoint (Xclm X)) (vGen ℓ y (Xclm X w)) +
    WithLp.toLp 2 fun j => iteratedDeriv 1 r (w j)

private lemma convexOn_of_lossHyp {f : ℝ → ℝ} {A B₃ B₄ : ℝ} (H : LossHyp f A B₃ B₄) :
    ConvexOn ℝ univ f := by
  have hd1 : ∀ x, HasDerivAt f (iteratedDeriv 1 f x) x := fun x => by
    simpa [iteratedDeriv_zero] using H.hd 0 (by norm_num) x
  have ed : deriv f = iteratedDeriv 1 f := funext fun x => (hd1 x).deriv
  refine convexOn_of_deriv2_nonneg convex_univ H.hc.continuous.continuousOn
    (fun x _ => (hd1 x).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [ed]; exact (H.hd 1 (by norm_num) x).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [← iteratedDeriv_eq_iterate]; exact H.lo x)

private lemma convexOn_finset_sum {E α : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset α) {f : α → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ univ (f i)) :
    ConvexOn ℝ univ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := E))
  | insert a s ha ih =>
    have h1 : ConvexOn ℝ univ (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : ConvexOn ℝ univ (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have e : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [e]; exact h1.add h2

private lemma convexOn_ΦGen {ℓ : Ξ → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄) (X : ι → κ → ℝ) (y : ι → Ξ) :
    ConvexOn ℝ univ (ΦGen ℓ r X y) := by
  have h1 : ConvexOn ℝ univ (fun w : EuclideanSpace ℝ κ => ∑ i, ℓ (y i) ((Xclm X w) i)) := by
    refine convexOn_finset_sum Finset.univ fun i _ => ?_
    exact (convexOn_of_lossHyp (Hl.pt (y i))).comp_linearMap
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (Xclm X)).toLinearMap
  have h2 : ConvexOn ℝ univ (fun w : EuclideanSpace ℝ κ => ∑ j, r (w j)) := by
    refine convexOn_finset_sum Finset.univ fun j _ => ?_
    exact (convexOn_of_lossHyp Hr).comp_linearMap (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap
  exact h1.add h2

private lemma hasFDerivAt_ΦGen {ℓ : Ξ → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄) (X : ι → κ → ℝ) (y : ι → Ξ)
    (w : EuclideanSpace ℝ κ) :
    HasFDerivAt (ΦGen ℓ r X y) (innerSL ℝ (GGen ℓ r X y w)) w := by
  have h1 : HasFDerivAt (fun w' : EuclideanSpace ℝ κ => ∑ i, ℓ (y i) ((Xclm X w') i))
      (∑ i, (iteratedDeriv 1 (ℓ (y i)) ((Xclm X w) i)) •
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (Xclm X))) w := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have hd : HasDerivAt (ℓ (y i)) (iteratedDeriv 1 (ℓ (y i)) ((Xclm X w) i)) ((Xclm X w) i) := by
      simpa [iteratedDeriv_zero] using (Hl.pt (y i)).hd 0 (by norm_num) ((Xclm X w) i)
    exact hd.comp_hasFDerivAt w ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (Xclm X)).hasFDerivAt
  have h2 : HasFDerivAt (fun w' : EuclideanSpace ℝ κ => ∑ j, r (w' j))
      (∑ j, (iteratedDeriv 1 r (w j)) • (EuclideanSpace.proj (𝕜 := ℝ) j)) w := by
    refine HasFDerivAt.fun_sum fun j _ => ?_
    have hd : HasDerivAt r (iteratedDeriv 1 r (w j)) (w j) := by
      simpa [iteratedDeriv_zero] using Hr.hd 0 (by norm_num) (w j)
    exact hd.comp_hasFDerivAt w (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hsum := h1.add h2
  have heq : (∑ i, iteratedDeriv 1 (ℓ (y i)) ((Xclm X w) i) • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (Xclm X))) +
      (∑ j, iteratedDeriv 1 r (w j) • EuclideanSpace.proj (𝕜 := ℝ) j) = innerSL ℝ (GGen ℓ r X y w) := by
    ext v
    simp only [innerSL_apply_apply, GGen, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vGen, PiLp.proj_apply]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rwa [heq] at hsum

private lemma contDiff_GGen {ℓ : Ξ → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄) (X : ι → κ → ℝ) (y : ι → Ξ) :
    ContDiff ℝ 1 (GGen ℓ r X y) := by
  classical
  have hv : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ κ => vGen ℓ y (Xclm X w)) := by
    have e : (fun w : EuclideanSpace ℝ κ => vGen ℓ y (Xclm X w)) =
        fun w => ∑ i : ι, iteratedDeriv 1 (ℓ (y i)) ((Xclm X w) i) • EuclideanSpace.single i (1 : ℝ) := by
      funext w; ext i
      simp [vGen, Pi.single_apply]
    rw [e]
    exact ContDiff.sum fun i _ =>
      ((Hl.pt (y i)).cd1.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (Xclm X)).contDiff).smul contDiff_const
  have hr : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ κ => WithLp.toLp 2 fun j : κ => iteratedDeriv 1 r (w j)) := by
    have e : (fun w : EuclideanSpace ℝ κ => WithLp.toLp 2 fun j : κ => iteratedDeriv 1 r (w j)) =
        fun w => ∑ j : κ, iteratedDeriv 1 r (w j) • EuclideanSpace.single j (1 : ℝ) := by
      funext w; ext j
      simp [Pi.single_apply]
    rw [e]
    exact ContDiff.sum fun j _ =>
      (Hr.cd1.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).smul contDiff_const
  exact ((ContinuousLinearMap.adjoint (Xclm X)).contDiff.comp hv).add hr

private lemma lipschitzWith_GGen {ℓ : Ξ → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄) (X : ι → κ → ℝ) (y : ι → Ξ) :
    LipschitzWith (A * ‖Xclm X‖ ^ 2 + L).toNNReal (GGen ℓ r X y) := by
  have hA0 := Hl.hA
  have hL0 := Hr.hA
  have hK0 : 0 ≤ A * ‖Xclm X‖ ^ 2 + L := by positivity
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK0]
  have hv_lip : ‖vGen ℓ y (Xclm X u) - vGen ℓ y (Xclm X v)‖ ≤ A * ‖Xclm X u - Xclm X v‖ := by
    have hsq : ‖vGen ℓ y (Xclm X u) - vGen ℓ y (Xclm X v)‖ ^ 2 ≤ (A * ‖Xclm X u - Xclm X v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [PiLp.sub_apply, vGen, Real.norm_eq_abs, sq_abs]
      have hl := (Hl.pt (y i)).ml.lip ((Xclm X u) i) ((Xclm X v) i)
      rw [← sq_abs, ← sq_abs ((Xclm X u) i - (Xclm X v) i), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hl 2
    exact le_of_sq_le_sq hsq (by positivity)
  have hr_lip : ‖(WithLp.toLp 2 fun j => iteratedDeriv 1 r (u j)) -
      (WithLp.toLp 2 fun j => iteratedDeriv 1 r (v j))‖ ≤ L * ‖u - v‖ := by
    have hsq : ‖(WithLp.toLp 2 fun j => iteratedDeriv 1 r (u j)) -
        (WithLp.toLp 2 fun j => iteratedDeriv 1 r (v j))‖ ^ 2 ≤ (L * ‖u - v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hl := Hr.ml.lip (u j) (v j)
      rw [← sq_abs, ← sq_abs (u j - v j), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hl 2
    exact le_of_sq_le_sq hsq (by positivity)
  have hadj : ‖ContinuousLinearMap.adjoint (Xclm X)‖ = ‖Xclm X‖ :=
    LinearIsometryEquiv.norm_map (ContinuousLinearMap.adjoint (𝕜 := ℝ)) (Xclm X)
  have h1 : ‖(ContinuousLinearMap.adjoint (Xclm X)) (vGen ℓ y (Xclm X u)) -
      (ContinuousLinearMap.adjoint (Xclm X)) (vGen ℓ y (Xclm X v))‖ ≤
      A * ‖Xclm X‖ ^ 2 * ‖u - v‖ := by
    rw [← map_sub]
    calc ‖(ContinuousLinearMap.adjoint (Xclm X)) (vGen ℓ y (Xclm X u) - vGen ℓ y (Xclm X v))‖
        ≤ ‖ContinuousLinearMap.adjoint (Xclm X)‖ * ‖vGen ℓ y (Xclm X u) - vGen ℓ y (Xclm X v)‖ :=
          (ContinuousLinearMap.adjoint (Xclm X)).le_opNorm _
      _ = ‖Xclm X‖ * ‖vGen ℓ y (Xclm X u) - vGen ℓ y (Xclm X v)‖ := by rw [hadj]
      _ ≤ ‖Xclm X‖ * (A * ‖Xclm X u - Xclm X v‖) := mul_le_mul_of_nonneg_left hv_lip (norm_nonneg _)
      _ ≤ ‖Xclm X‖ * (A * (‖Xclm X‖ * ‖u - v‖)) := by
          rw [← map_sub]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((Xclm X).le_opNorm _) hA0) (norm_nonneg _)
      _ = A * ‖Xclm X‖ ^ 2 * ‖u - v‖ := by ring
  have hsub : GGen ℓ r X y u - GGen ℓ r X y v =
      ((ContinuousLinearMap.adjoint (Xclm X)) (vGen ℓ y (Xclm X u)) -
        (ContinuousLinearMap.adjoint (Xclm X)) (vGen ℓ y (Xclm X v))) +
      ((WithLp.toLp 2 fun j => iteratedDeriv 1 r (u j)) -
        (WithLp.toLp 2 fun j => iteratedDeriv 1 r (v j))) := by
    simp only [GGen]; abel
  rw [hsub]
  calc ‖_‖ ≤ _ := norm_add_le _ _
    _ ≤ A * ‖Xclm X‖ ^ 2 * ‖u - v‖ + L * ‖u - v‖ := add_le_add h1 hr_lip
    _ = (A * ‖Xclm X‖ ^ 2 + L) * ‖u - v‖ := by ring

/-- **Global gradient flow existence and uniform `(ε, δ)` stability (`lem:gfstab`) for arbitrary
smooth convex parametric losses `ℓ(y, z)` and merely convex regularisers `r`** (`c = 0`). -/
theorem gfstab_genLoss_exists {ℓ : Ξ → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄) (X : ι → κ → ℝ) (y : ι → Ξ)
    {ε δ T : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ∃ w0 w1 : ℝ → EuclideanSpace ℝ κ, w0 0 = 0 ∧ w1 0 = 0 ∧
      (∀ t, HasDerivAt w0 (-GGen ℓ r X y (w0 t)) t) ∧
      (∀ t, HasDerivAt w1 (-(GGen ℓ r X y (w1 t) + ε • w1 t +
        δ • (ContinuousLinearMap.adjoint (Xclm X)) (Xclm X (w1 t)))) t) ∧
      (∀ t ∈ Icc 0 T, ‖w1 t - w0 t‖ ≤ ∫ s in (0 : ℝ)..t, (ε * ‖w1 s‖ + δ * ‖Xclm X‖ * ‖Xclm X (w1 s)‖)) ∧
      (∀ t ∈ Icc 0 T, ‖w1 t‖ ≤ t * ‖GGen ℓ r X y 0‖) ∧
      (δ ≤ 1 → ∀ t ∈ Icc 0 T, ‖w1 t - w0 t‖ ≤
        T * (T * (1 + ‖Xclm X‖) * (1 + ‖Xclm X‖ ^ 2) + ‖Xclm X‖) * (ε + δ) * ‖GGen ℓ r X y 0‖) ∧
      (∀ t, ‖(vGen ℓ y (Xclm X (w1 t)) + δ • Xclm X (w1 t)) - vGen ℓ y (Xclm X (w0 t))‖ ≤
        A * ‖Xclm X‖ * ‖w1 t - w0 t‖ + δ * ‖Xclm X (w1 t)‖) := by
  obtain ⟨w0, w1, h00, h10, hd0, hd1, g1, g2, g3⟩ :=
    gfstab_exists (convexOn_ΦGen Hl Hr X y) (hasFDerivAt_ΦGen Hl Hr X y) (contDiff_GGen Hl Hr X y)
      (lipschitzWith_GGen Hl Hr X y) (Xclm X) 0 (T := T) hε hδ
  simp only [sub_zero, norm_zero, mul_zero, add_zero] at hd1 g1 g2 g3
  refine ⟨w0, w1, h00, h10, hd0, hd1, g1, g2, g3, fun t => ?_⟩
  have h1 : ‖vGen ℓ y (Xclm X (w1 t)) - vGen ℓ y (Xclm X (w0 t))‖ ≤ A * ‖Xclm X‖ * ‖w1 t - w0 t‖ := by
    have hv_lip : ‖vGen ℓ y (Xclm X (w1 t)) - vGen ℓ y (Xclm X (w0 t))‖ ≤
        A * ‖Xclm X (w1 t) - Xclm X (w0 t)‖ := by
      have hsq : ‖vGen ℓ y (Xclm X (w1 t)) - vGen ℓ y (Xclm X (w0 t))‖ ^ 2 ≤
          (A * ‖Xclm X (w1 t) - Xclm X (w0 t)‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [PiLp.sub_apply, vGen, Real.norm_eq_abs, sq_abs]
        have hl := (Hl.pt (y i)).ml.lip ((Xclm X (w1 t)) i) ((Xclm X (w0 t)) i)
        rw [← sq_abs, ← sq_abs ((Xclm X (w1 t)) i - (Xclm X (w0 t)) i), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hl 2
      exact le_of_sq_le_sq hsq (by have := Hl.hA; positivity)
    rw [← map_sub] at hv_lip
    calc ‖vGen ℓ y (Xclm X (w1 t)) - vGen ℓ y (Xclm X (w0 t))‖
        ≤ A * ‖Xclm X (w1 t - w0 t)‖ := hv_lip
      _ ≤ A * (‖Xclm X‖ * ‖w1 t - w0 t‖) := mul_le_mul_of_nonneg_left ((Xclm X).le_opNorm _) Hl.hA
      _ = A * ‖Xclm X‖ * ‖w1 t - w0 t‖ := by ring
  have e : vGen ℓ y (Xclm X (w1 t)) + δ • Xclm X (w1 t) - vGen ℓ y (Xclm X (w0 t)) =
      (vGen ℓ y (Xclm X (w1 t)) - vGen ℓ y (Xclm X (w0 t))) + δ • Xclm X (w1 t) := by abel
  rw [e]
  calc ‖_‖ ≤ ‖vGen ℓ y (Xclm X (w1 t)) - vGen ℓ y (Xclm X (w0 t))‖ + ‖δ • Xclm X (w1 t)‖ := norm_add_le _ _
    _ = ‖vGen ℓ y (Xclm X (w1 t)) - vGen ℓ y (Xclm X (w0 t))‖ + δ * ‖Xclm X (w1 t)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
    _ ≤ _ := add_le_add h1 le_rfl

end GFStabGen

end FrozenCGMT.BENRow
