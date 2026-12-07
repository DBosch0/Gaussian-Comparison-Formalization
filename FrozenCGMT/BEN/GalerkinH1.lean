/-
**`lem:galerkin` with sources in `H¹(0, T)`, by density.**

`BEN/GradFlowH1` proves `lem:galerkin` for `C¹` sources, with the constant in their `H¹` seminorm. Here the sources are
only continuous with `h(t) = h(0) + ∫₀ᵗ g`, `g ∈ L²(0, T)` (that is, `h ∈ H¹(0, T)`), as in the paper.
* `perr_sq_le`, `perrP_pert`: the Legendre projection is an `L²` contraction, so the projection error of a path is
  stable under uniform perturbations: `E(z) ≤ (1+ε)E(z') + (1+1/ε)·W η²` if `z, z'` are `η`-close on `[0, T]`.
* `galerkin_rate_path_src'`: `lem:galerkin` with sources from any bound on the projection error of the flow path.
* `gs_flowSrc'`: the flow with continuous sources solves the BEN system with sources.
* `flow_src_close`, `gs_close`: flows (and their paths) with `η`-close sources are `Cη`-close on `[0, T]`
  (Mathlib's Grönwall comparison `dist_le_of_approx_trajectories_ODE`).
* `exists_C1_approx`: `H¹` sources are uniformly approximated by `C¹` sources with bounded derivative, the same
  value at `0` and `∫‖h'‖² ≤ (1+δ)∫‖g‖² + O(δ)` (bounded continuous functions are dense in `L²(0, T)`).
* **`galerkin_rate_H1`**, **`galerkin_rate_H1_norm`**: `lem:galerkin` with `H¹` sources, with the constant `C1norm` of the
  `C¹` case (`galerkin_rate_h1_norm`) evaluated at the `L²` norms of the derivatives.
The flow with merely continuous sources is taken as given (as in `galerkin_rate_h1`); its existence is the global
Picard–Lindelöf theorem, of which Mathlib has only the local form.
-/
import FrozenCGMT.BEN.GalerkinSrcProb

open MeasureTheory intervalIntegral RealInnerProductSpace Polynomial Set Filter Topology
open scoped NNReal BoundedContinuousFunction

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.BENRow

open FrozenCGMT.Legendre FrozenCGMT.BENP

variable {Kg : ℕ}

local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

/-! ### Stability of the projection error -/

section Proj

variable {T : ℝ}

lemma cf_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cf (Kg := Kg) T (fun t => f t - g t) = cf T f - cf T g := by
  funext l
  have hc : ∀ u : ℝ → ℝ, Continuous u → Continuous fun x => u (T * x) * (Lp (l : ℕ)).eval x := fun u hu =>
    (hu.comp (continuous_const.mul continuous_id)).mul (Polynomial.continuous _)
  simp only [cf, mom, ip, Pi.sub_apply]
  rw [← mul_sub, ← mul_sub, ← intervalIntegral.integral_sub ((hc f hf).intervalIntegrable _ _)
    ((hc g hg).intervalIntegrable _ _)]
  congr 3
  funext x; ring

lemma ser_sub' (c c' : Fin Kg → ℝ) (t : ℝ) : ser T (c - c') t = ser T c t - ser T c' t := by
  simp only [ser, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- The projection error `f − P_K f`. -/
noncomputable def perr (T : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f t - ser T (cf (Kg := Kg) T f) t

lemma perr_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (perr (Kg := Kg) T f) :=
  hf.sub (continuous_ser _ _)

lemma perr_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    perr (Kg := Kg) T f t = perr (Kg := Kg) T g t + perr (Kg := Kg) T (fun t => f t - g t) t := by
  simp only [perr, cf_sub hf hg, ser_sub']; ring

/-- **The projection is a contraction**: `∫₀ᵀ (f − Pf)² ≤ ∫₀ᵀ f²`. -/
lemma perr_sq_le (hT : 0 < T) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ t in (0:ℝ)..T, perr (Kg := Kg) T f t ^ 2 ≤ ∫ t in (0:ℝ)..T, f t ^ 2 := by
  have ho := orth_ser (Kg := Kg) hT hf (cf T f)
  set P := ser T (cf (Kg := Kg) T f)
  have cP : Continuous P := continuous_ser _ _
  have ce : Continuous (perr (Kg := Kg) T f) := perr_cont hf
  have e : ∀ t, f t ^ 2 = perr (Kg := Kg) T f t ^ 2 + 2 * ((f t - P t) * P t) + P t ^ 2 := fun t => by
    simp only [perr, P]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (f := fun t => perr (Kg := Kg) T f t ^ 2 + 2 * ((f t - P t) * P t))
      (g := fun t => P t ^ 2) (((ce.pow 2).add (continuous_const.mul ((hf.sub cP).mul cP))).intervalIntegrable _ _)
      ((cP.pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun t => perr (Kg := Kg) T f t ^ 2) (g := fun t => 2 * ((f t - P t) * P t))
      ((ce.pow 2).intervalIntegrable _ _) ((continuous_const.mul ((hf.sub cP).mul cP)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, ho]
  have : 0 ≤ ∫ t in (0:ℝ)..T, P t ^ 2 := intervalIntegral.integral_nonneg hT.le fun t _ => sq_nonneg _
  linarith

lemma sq_add_le_eps (a b : ℝ) {ε : ℝ} (hε : 0 < ε) : (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 := by
  have h : (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 - (a + b) ^ 2 = (ε * a - b) ^ 2 / ε := by
    field_simp; ring
  have : 0 ≤ (ε * a - b) ^ 2 / ε := by positivity
  linarith

lemma int_sq_add_le (hT : 0 ≤ T) {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) {ε : ℝ} (hε : 0 < ε) :
    ∫ t in (0:ℝ)..T, (u t + v t) ^ 2 ≤
      (1 + ε) * (∫ t in (0:ℝ)..T, u t ^ 2) + (1 + 1 / ε) * ∫ t in (0:ℝ)..T, v t ^ 2 := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (f := fun t => (1 + ε) * u t ^ 2) (g := fun t => (1 + 1 / ε) * v t ^ 2)
      ((continuous_const.mul (hu.pow 2)).intervalIntegrable _ _) ((continuous_const.mul (hv.pow 2)).intervalIntegrable _ _)]
  exact intervalIntegral.integral_mono_on hT (((hu.add hv).pow 2).intervalIntegrable _ _)
    (((continuous_const.mul (hu.pow 2)).add (continuous_const.mul (hv.pow 2))).intervalIntegrable _ _)
    fun t _ => sq_add_le_eps _ _ hε

/-- The error of `f` is close to that of `g`. -/
lemma perr_pert (hT : 0 < T) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∫ t in (0:ℝ)..T, perr (Kg := Kg) T f t ^ 2 ≤
      (1 + ε) * (∫ t in (0:ℝ)..T, perr (Kg := Kg) T g t ^ 2) + (1 + 1 / ε) * ∫ t in (0:ℝ)..T, (f t - g t) ^ 2 := by
  simp_rw [perr_sub (Kg := Kg) (T := T) hf hg]
  refine (int_sq_add_le hT.le (perr_cont hg) (perr_cont (hf.sub hg)) hε).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (perr_sq_le hT (hf.sub hg)) (by positivity))

/-- The same for the primitive of the error. -/
lemma perrw_pert (hT : 0 < T) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∫ t in (0:ℝ)..T, prim (perr (Kg := Kg) T f) t ^ 2 ≤
      (1 + ε) * (∫ t in (0:ℝ)..T, prim (perr (Kg := Kg) T g) t ^ 2) +
        (1 + 1 / ε) * (T ^ 2 * ∫ t in (0:ℝ)..T, (f t - g t) ^ 2) := by
  have e : ∀ t, prim (perr (Kg := Kg) T f) t =
      prim (perr (Kg := Kg) T g) t + prim (perr (Kg := Kg) T (fun t => f t - g t)) t := fun t => by
    simp only [prim]
    simp_rw [perr_sub (Kg := Kg) (T := T) hf hg]
    exact int_add (perr_cont hg) (perr_cont (hf.sub hg)) _ _
  have cp : ∀ u : ℝ → ℝ, Continuous u → Continuous (prim u) := fun u hu =>
    continuous_primitive (fun a b => hu.intervalIntegrable a b) 0
  simp_rw [e]
  refine (int_sq_add_le hT.le (cp _ (perr_cont hg)) (cp _ (perr_cont (hf.sub hg))) hε).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (prim_bound hT (perr_cont (hf.sub hg))).trans
    (mul_le_mul_of_nonneg_left (perr_sq_le hT (hf.sub hg)) (sq_nonneg T))

lemma int_sq_le_of_close (hT : 0 ≤ T) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {η : ℝ}
    (h : ∀ t ∈ Icc 0 T, |f t - g t| ≤ η) : ∫ t in (0:ℝ)..T, (f t - g t) ^ 2 ≤ T * η ^ 2 := by
  have := intervalIntegral.integral_mono_on (f := fun t => (f t - g t) ^ 2) (g := fun _ => η ^ 2) hT
    (((hf.sub hg).pow 2).intervalIntegrable _ _) (intervalIntegrable_const (μ := volume)) fun t ht => by
      have := h t ht
      have h0 := abs_nonneg (f t - g t)
      show (f t - g t) ^ 2 ≤ η ^ 2
      rw [← sq_abs]; nlinarith
  refine this.trans (le_of_eq ?_)
  simp [intervalIntegral.integral_const]

end Proj

/-! ### The projection error of a path -/

section PathProj

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ℝ}

/-- A path with continuous components. -/
structure PCont (z : Path ι κ) : Prop where
  a : ∀ j, Continuous (z.a j)
  v2 : ∀ i, Continuous (z.v2 i)
  v1 : ∀ i, Continuous (z.v1 i)
  ρ : ∀ j, Continuous (z.ρ j)

/-- Two paths uniformly `η`-close on `[0, T]`, componentwise. -/
structure Close (z z' : Path ι κ) (T η : ℝ) : Prop where
  a : ∀ j, ∀ t ∈ Icc 0 T, |z.a j t - z'.a j t| ≤ η
  v2 : ∀ i, ∀ t ∈ Icc 0 T, |z.v2 i t - z'.v2 i t| ≤ η
  v1 : ∀ i, ∀ t ∈ Icc 0 T, |z.v1 i t - z'.v1 i t| ≤ η
  ρ : ∀ j, ∀ t ∈ Icc 0 T, |z.ρ j t - z'.ρ j t| ≤ η

lemma int_sum_sq (T : ℝ) {τ : Type*} [Fintype τ] (f : τ → ℝ → ℝ) (hf : ∀ c, Continuous (f c)) :
    ∫ t in (0:ℝ)..T, ∑ c, f c t ^ 2 = ∑ c, ∫ t in (0:ℝ)..T, f c t ^ 2 :=
  intervalIntegral.integral_finsetSum (f := fun c t => f c t ^ 2) fun c _ => ((hf c).pow 2).intervalIntegrable _ _

/-- The squared `L²` projection error of a path. -/
noncomputable def perrP (T : ℝ) (z : Path ι κ) : ℝ :=
  ∫ t in (0:ℝ)..T, (z.sub (cpath T (hatL (Kg := Kg) T z) (hatR T z))).sq t

lemma perrP_eq (hT : 0 < T) {z : Path ι κ} (hz : PCont z) :
    perrP (Kg := Kg) T z = (∑ j, ∫ t in (0:ℝ)..T, prim (perr (Kg := Kg) T (z.a j)) t ^ 2) +
      (∑ i, ∫ t in (0:ℝ)..T, perr (Kg := Kg) T (z.v2 i) t ^ 2) +
      (∑ i, ∫ t in (0:ℝ)..T, perr (Kg := Kg) T (z.v1 i) t ^ 2) +
      ∑ j, ∫ t in (0:ℝ)..T, perr (Kg := Kg) T (z.ρ j) t ^ 2 := by
  have cp : ∀ u : ℝ → ℝ, Continuous u → Continuous (prim u) := fun u hu =>
    continuous_primitive (fun a b => hu.intervalIntegrable a b) 0
  have ca : ∀ j, Continuous (prim (perr (Kg := Kg) T (z.a j))) := fun j => cp _ (perr_cont (hz.a j))
  have c2 : ∀ i, Continuous (perr (Kg := Kg) T (z.v2 i)) := fun i => perr_cont (hz.v2 i)
  have c1 : ∀ i, Continuous (perr (Kg := Kg) T (z.v1 i)) := fun i => perr_cont (hz.v1 i)
  have cρ : ∀ j, Continuous (perr (Kg := Kg) T (z.ρ j)) := fun j => perr_cont (hz.ρ j)
  have sw : Continuous fun t => ∑ j, prim (perr (Kg := Kg) T (z.a j)) t ^ 2 :=
    continuous_finsetSum _ fun j _ => (ca j).pow 2
  have s2 : Continuous fun t => ∑ i, perr (Kg := Kg) T (z.v2 i) t ^ 2 := continuous_finsetSum _ fun j _ => (c2 j).pow 2
  have s1 : Continuous fun t => ∑ i, perr (Kg := Kg) T (z.v1 i) t ^ 2 := continuous_finsetSum _ fun j _ => (c1 j).pow 2
  have sρ : Continuous fun t => ∑ j, perr (Kg := Kg) T (z.ρ j) t ^ 2 := continuous_finsetSum _ fun j _ => (cρ j).pow 2
  have e1 : perrP (Kg := Kg) T z = ∫ t in (0:ℝ)..T, ((∑ j, prim (perr (Kg := Kg) T (z.a j)) t ^ 2 +
      ∑ i, perr (Kg := Kg) T (z.v2 i) t ^ 2) + ∑ i, perr (Kg := Kg) T (z.v1 i) t ^ 2) +
      ∑ j, perr (Kg := Kg) T (z.ρ j) t ^ 2 := by
    rw [perrP, hat_eq hT]; rfl
  rw [e1, int_add (f := fun t => ∑ j, prim (perr (Kg := Kg) T (z.a j)) t ^ 2 + ∑ i, perr (Kg := Kg) T (z.v2 i) t ^ 2 +
      ∑ i, perr (Kg := Kg) T (z.v1 i) t ^ 2) ((sw.add s2).add s1) sρ,
    int_add (f := fun t => ∑ j, prim (perr (Kg := Kg) T (z.a j)) t ^ 2 + ∑ i, perr (Kg := Kg) T (z.v2 i) t ^ 2)
      (sw.add s2) s1, int_add sw s2, int_sum_sq T _ ca,
    int_sum_sq T _ c2, int_sum_sq T _ c1, int_sum_sq T _ cρ]

lemma perr_pert_c (hT : 0 < T) {ε η : ℝ} (hε : 0 < ε) {τ : Type*} (f f' : τ → ℝ → ℝ)
    (hf : ∀ c, Continuous (f c)) (hf' : ∀ c, Continuous (f' c)) (h : ∀ c, ∀ t ∈ Icc 0 T, |f c t - f' c t| ≤ η)
    (c : τ) : ∫ t in (0:ℝ)..T, perr (Kg := Kg) T (f c) t ^ 2 ≤
      (1 + ε) * (∫ t in (0:ℝ)..T, perr (Kg := Kg) T (f' c) t ^ 2) + (1 + 1 / ε) * (T * η ^ 2) :=
  (perr_pert hT (hf c) (hf' c) hε).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (int_sq_le_of_close hT.le (hf c) (hf' c) (h c)) (by positivity)))

/-- **The projection error is stable under uniform perturbations.** -/
theorem perrP_pert (hT : 0 < T) {z z' : Path ι κ} (hz : PCont z) (hz' : PCont z') {η : ℝ} (hc : Close z z' T η)
    {ε : ℝ} (hε : 0 < ε) :
    perrP (Kg := Kg) T z ≤ (1 + ε) * perrP (Kg := Kg) T z' +
      (1 + 1 / ε) * ((T ^ 3 * Fintype.card κ + 2 * T * Fintype.card ι + T * Fintype.card κ) * η ^ 2) := by
  rw [perrP_eq hT hz, perrP_eq hT hz']
  have pa : ∀ j, ∫ t in (0:ℝ)..T, prim (perr (Kg := Kg) T (z.a j)) t ^ 2 ≤
      (1 + ε) * (∫ t in (0:ℝ)..T, prim (perr (Kg := Kg) T (z'.a j)) t ^ 2) + (1 + 1 / ε) * (T ^ 3 * η ^ 2) :=
    fun j => (perrw_pert hT (hz.a j) (hz'.a j) hε).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (int_sq_le_of_close hT.le (hz.a j) (hz'.a j) (hc.a j)) (sq_nonneg T)).trans
        (le_of_eq (by ring))) (by positivity)))
  have sa := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => pa j
  have s2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => perr_pert_c (Kg := Kg) hT hε z.v2 z'.v2 hz.v2 hz'.v2 hc.v2 i
  have s1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => perr_pert_c (Kg := Kg) hT hε z.v1 z'.v1 hz.v1 hz'.v1 hc.v1 i
  have sρ := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => perr_pert_c (Kg := Kg) hT hε z.ρ z'.ρ hz.ρ hz'.ρ hc.ρ j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sa s2 s1 sρ
  nlinarith [sa, s2, s1, sρ]

end PathProj

section Rate

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **`lem:galerkin` with sources, from a bound `D` on the projection error of the path** (in place of its smoothness). -/
theorem galerkin_rate_path_src' {μ L s T : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hs : 0 ≤ s) (hT : 0 < T) (hK : 1 ≤ Kg)
    {X : ι → κ → ℝ} (hX : ∀ (u : ι → ℝ) (x : κ → ℝ), bil X u x ^ 2 ≤ s ^ 2 * (∑ i, u i ^ 2) * ∑ j, x j ^ 2)
    {ψ : ℝ → ℝ} {r' : ℝ → ℝ} (ξ : ι → ℝ) (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L)
    {gR : EB → EB} (hR : RPair T gR r') {hsL : ι → ℝ → ℝ} {hRs : κ → ℝ → ℝ} (chL : ∀ i, Continuous (hsL i))
    (chR : ∀ j, Continuous (hRs j)) {yL : ι → EB} {yR : κ → EB}
    (hcL : ∀ i, (∑ j, X i j • yR j) + gL ψ T (ξ i) (yL i) + bLs T (hsL i) (chL i) = 0)
    (hcR : ∀ j, (∑ i, X i j • yL i) + gR (yR j) + bRs hT (hRs j) (chR j) = 0) {z : Path ι κ}
    (hz : FlowSrc X (fun i v => iteratedDeriv 1 ψ v + ξ i) r' hsL hRs T z) (hza : ∀ j, Continuous (z.a j))
    (hzρ : ∀ j, Continuous (z.ρ j)) {Dp : ℝ} (happ : perrP (Kg := Kg) T z ≤ Dp) :
    (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub z).sq t) ≤ (2 * ((L + s) ^ 2 / μ ^ 2) + 2) * Dp ∧
      ∑ j, ((cpath T yL yR).w j T - z.w j T) ^ 2 ≤ (L + s) ^ 2 / (2 * μ) * Dp := by
  set ψ' : ι → ℝ → ℝ := fun i v => iteratedDeriv 1 ψ v + ξ i
  have hψ' : ∀ i, ML (ψ' i) μ L := fun i =>
    ⟨fun a b => by simpa [ψ'] using hψ.mono a b, fun a b => by simpa [ψ'] using hψ.lip a b⟩
  set zK := cpath T yL yR
  set zh := cpath T (hatL (Kg := Kg) T z) (hatR T z)
  have aK : zK.Adm T := cpath_adm hT _ _
  have ah : zh.Adm T := cpath_adm hT _ _
  have hsub : zK.sub zh = cpath T (yL - hatL T z) (yR - hatR T z) := cpath_sub _ _ _ _ _
  have orth : dAct X ψ' r' T zK (zK.sub zh) = dAct X ψ' r' T z (zK.sub zh) := by
    rw [dAct_flowSrc hT hz (fun i => memLp_cont hT (chL i).continuousOn)
      (fun j => memLp_cont hT (chR j).continuousOn) (aK.sub ah), hsub,
      dAct_cpath hψ.cont hr.cont hT hR ξ, src_cpath hT chL chR]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [eq_neg_of_add_eq_zero_left (hcL i), inner_bLs]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [eq_neg_of_add_eq_zero_left (hcR j), inner_bRs]
  have hD : ∫ t in (0:ℝ)..T, dcpl (z.sub zh) (zK.sub zh) t = 0 := by
    have hzh := hat_eq (Kg := Kg) hT z
    rw [hsub]
    have k1 : ∀ j, Continuous fun t => (z.ρ j t - ser T (cf (Kg := Kg) T (z.ρ j)) t) *
        ser T (Ac T (yR j - hatR T z j)) t := fun j =>
      ((hzρ j).sub (continuous_ser _ _)).mul (continuous_ser _ _)
    have k2 : ∀ j, Continuous fun t => (z.a j t - ser T (cf (Kg := Kg) T (z.a j)) t) *
        ser T (Rc (yR j - hatR T z j)) t := fun j =>
      ((hza j).sub (continuous_ser _ _)).mul (continuous_ser _ _)
    have e : ∀ t, dcpl (z.sub zh) (cpath T (yL - hatL T z) (yR - hatR T z)) t =
        (∑ j, (z.ρ j t - ser T (cf (Kg := Kg) T (z.ρ j)) t) * ser T (Ac T (yR j - hatR T z j)) t) -
        ∑ j, (z.a j t - ser T (cf (Kg := Kg) T (z.a j)) t) * ser T (Rc (yR j - hatR T z j)) t := by
      intro t
      simp only [zh, hzh]
      simp only [dcpl, Path.sub, cpath]
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp_rw [e]
    rw [int_sub (continuous_finsetSum _ fun j _ => k1 j) (continuous_finsetSum _ fun j _ => k2 j),
      intervalIntegral.integral_finsetSum fun j _ => (k1 j).intervalIntegrable _ _,
      intervalIntegral.integral_finsetSum fun j _ => (k2 j).intervalIntegrable _ _,
      Finset.sum_eq_zero fun j _ => orth_ser hT (hzρ j) _,
      Finset.sum_eq_zero fun j _ => orth_ser hT (hza j) _, sub_zero]
  have hB : ∀ j, z.w j T = zh.w j T := by
    intro j
    have h0 := boundary_T hT (hza j).continuousOn hK
    simp_rw [PT_ser hT] at h0
    rw [int_sub (hza j) (continuous_ser _ _)] at h0
    have h1 : zh.a j = ser T (cf (Kg := Kg) T (z.a j)) := by simp only [zh, hat_eq hT]
    show prim (z.a j) T = prim (zh.a j) T
    rw [h1]
    exact sub_eq_zero.1 h0
  have main := galerkin_path hμ hL hs hψ' hr hX hT aK hz.adm ah orth hD hB
  set D := ∫ t in (0:ℝ)..T, (z.sub zh).sq t
  set E := ∫ t in (0:ℝ)..T, (zK.sub zh).sq t
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hT.le fun t _ => Path.sq_nonneg' _ _
  have hW : 0 ≤ ∑ j, (zK.w j T - z.w j T) ^ 2 := by positivity
  have hDD : D ≤ Dp := happ
  have hcD : (L + s) ^ 2 / (2 * μ) * D ≤ (L + s) ^ 2 / (2 * μ) * Dp :=
    mul_le_mul_of_nonneg_left (show D ≤ Dp from happ) (by positivity)
  refine ⟨?_, by nlinarith [mul_nonneg hμ.le hE]⟩
  have hEb : E ≤ (L + s) ^ 2 / μ ^ 2 * Dp := by
    have h1 : μ / 2 * E ≤ (L + s) ^ 2 / (2 * μ) * Dp := by linarith
    have h2 : (L + s) ^ 2 / μ ^ 2 * Dp = 2 / μ * ((L + s) ^ 2 / (2 * μ) * Dp) := by
      field_simp
    have h3 : E = 2 / μ * (μ / 2 * E) := by field_simp
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  -- `|z_K − z|² ≤ 2|e|² + 2|δ|²`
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
    rw [Finset.sum_add_distrib] at l1 l2 l3 l4
    linarith
  have i1 := Path.int_sq hT (aK.sub hz.adm)
  have i2 := Path.int_sq hT (aK.sub ah)
  have i3 := Path.int_sq hT (hz.adm.sub ah)
  have hi := intervalIntegral.integral_mono_on hT.le (ii_of hT i1)
    (ii_of hT ((i2.const_mul 2).add (i3.const_mul 2))) hpt
  have hadd : ∫ t in (0:ℝ)..T, (2 * (zK.sub zh).sq t + 2 * (z.sub zh).sq t) = 2 * E + 2 * D := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_add (ii_of hT (i2.const_mul 2)) (ii_of hT (i3.const_mul 2))
  have hi' := hi.trans_eq hadd
  linarith

end Rate

/-! ### The flow with continuous sources, and its stability in the sources -/

section Flow

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "Ew" => EuclideanSpace ℝ κ
local notation "Ev" => EuclideanSpace ℝ ι

lemma coord_le {τ : Type*} [Fintype τ] (x : EuclideanSpace ℝ τ) (j : τ) : |x j| ≤ ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [sq_abs, nsq]
  exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)

variable {X : ι → κ → ℝ} {s A μ L : ℝ} {dψ lp r' : ℝ → ℝ} (H : DLossHyp lp A)
  (hlp : ∀ u, dψ (lp u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s) (hX : OpB X s)
  (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r')

include H in
lemma Vs_cont' {hsL : ι → ℝ → ℝ} (cL : ∀ i, Continuous (hsL i)) :
    Continuous fun p : ℝ × Ew => Vs X lp ξ hsL p.1 p.2 := by
  refine (EuclideanSpace.equiv ι ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  have pk : ∀ k : κ, Continuous fun p : ℝ × Ew => p.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
  show Continuous fun p : ℝ × Ew => lp (∑ k, X i k * p.2 k - (ξ i - hsL i p.1))
  exact H.cd.continuous.comp ((continuous_finsetSum _ fun k _ => continuous_const.mul (pk k)).sub
    (continuous_const.sub ((cL i).comp continuous_fst)))

include H in
lemma Gs_cont' {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ} (hr' : Continuous r') (cL : ∀ i, Continuous (hsL i))
    (cR : ∀ j, Continuous (hsR j)) : Continuous fun p : ℝ × Ew => Gs X lp r' ξ hsL hsR p.1 p.2 := by
  refine (EuclideanSpace.equiv κ ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
  have pk : ∀ k : κ, Continuous fun p : ℝ × Ew => p.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
  have hv : ∀ i, Continuous fun p : ℝ × Ew => Vs X lp ξ hsL p.1 p.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (Vs_cont' (X := X) H ξ cL)
  show Continuous fun p : ℝ × Ew => (∑ i, X i j * Vs X lp ξ hsL p.1 p.2 i + r' (p.2 j)) + hsR j p.1
  exact ((continuous_finsetSum _ fun i _ => continuous_const.mul (hv i)).add (hr'.comp (pk j))).add
    ((cR j).comp continuous_fst)

variable {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ} (cL : ∀ i, Continuous (hsL i)) (cR : ∀ j, Continuous (hsR j))
  {γ : ℝ → EuclideanSpace ℝ κ} (h0 : γ 0 = 0) (hγ : ∀ t, HasDerivAt γ (-Gs X lp r' ξ hsL hsR t (γ t)) t)

include H hr cL cR hγ in
/-- The path of the flow with continuous sources has continuous components. -/
lemma gs_pcont : PCont (gsPath X lp r' ξ hsL hsR γ) := by
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have cp : Continuous fun t => ((t : ℝ), γ t) := continuous_id.prodMk hc
  have cG := (Gs_cont' (X := X) H ξ hr.cont cL cR).comp cp
  have cV := (Vs_cont' (X := X) H ξ cL).comp cp
  refine ⟨fun j => ?_, fun i => ?_, fun i => ?_, fun j => ?_⟩
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp cG).neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp cV
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp cV
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hc).neg

include H hr cL cR h0 hγ in
lemma gs_w' (j : κ) (t : ℝ) : (gsPath X lp r' ξ hsL hsR γ).w j t = γ t j := by
  have hc := (gs_pcont H ξ hr cL cR hγ).a j
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => (hasDerivAt_coord (hγ s) j).congr_deriv
      (show _ = (gsPath X lp r' ξ hsL hsR γ).a j s from rfl))
    (hc.intervalIntegrable _ _)
  show ∫ s in (0:ℝ)..t, (gsPath X lp r' ξ hsL hsR γ).a j s = _
  rw [h, h0]; simp

include H hlp hr cL cR h0 hγ in
/-- **The path of the flow with continuous sources solves the BEN system with sources.** -/
theorem gs_flowSrc' {T : ℝ} (hT : 0 < T) :
    FlowSrc X (fun i v => dψ v + ξ i) r' hsL hsR T (gsPath X lp r' ξ hsL hsR γ) where
  adm := by
    have h := gs_pcont H ξ hr cL cR hγ
    exact ⟨fun j => memLp_cont hT (h.a j).continuousOn, fun i => memLp_cont hT (h.v2 i).continuousOn,
      fun i => memLp_cont hT (h.v1 i).continuousOn, fun j => memLp_cont hT (h.ρ j).continuousOn⟩
  dual t _ i := by
    simp_rw [gs_w' H ξ hr cL cR h0 hγ]
    show dψ (lp (∑ j, X i j * γ t j - (ξ i - hsL i t))) + ξ i = _
    rw [hlp]; ring
  grad t _ j := by
    rw [gs_w' H ξ hr cL cR h0 hγ]
    show -(∑ i, X i j * Vs X lp ξ hsL t (γ t) i + r' (γ t j) + hsR j t) =
      -(∑ i, X i j * Vs X lp ξ hsL t (γ t) i) - r' (γ t j) - hsR j t
    ring
  v12 := rfl
  ρw j t := by rw [gs_w' H ξ hr cL cR h0 hγ]; rfl

omit cL cR h0 hγ

include H hs hX in
/-- `‖v(t, x) − v'(t, x)‖ ≤ A‖h^L(t) − h'^L(t)‖` for two source vectors. -/
lemma Vs_src_le (hL' : ι → ℝ → ℝ) (t : ℝ) (x : Ew) :
    ‖Vs X lp ξ hsL t x - Vs X lp ξ hL' t x‖ ≤ A * ‖svec hsL t - svec hL' t‖ := by
  have := dualV_xi_lip (X := X) H.hA (H.lip) (xiT ξ hsL t) (xiT ξ hL' t) x
  have e : (WithLp.toLp 2 (xiT ξ hsL t) : Ev) - WithLp.toLp 2 (xiT ξ hL' t) = -(svec hsL t - svec hL' t) := by
    ext i; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.toLp_apply, xiT, svec]; ring
  rwa [e, norm_neg] at this

include H hs hX in
/-- `‖G(t, x) − G'(t, x)‖ ≤ As‖h^L(t) − h'^L(t)‖ + ‖h^R(t) − h'^R(t)‖` for two pairs of sources. -/
lemma Gs_src_le (hL' : ι → ℝ → ℝ) (hR' : κ → ℝ → ℝ) (t : ℝ) (x : Ew) :
    ‖Gs X lp r' ξ hsL hsR t x - Gs X lp r' ξ hL' hR' t x‖ ≤
      s * A * ‖svec hsL t - svec hL' t‖ + ‖svec hsR t - svec hR' t‖ := by
  have e : Gs X lp r' ξ hsL hsR t x - Gs X lp r' ξ hL' hR' t x =
      (WithLp.toLp 2 (fun j => ∑ i, X i j * (Vs X lp ξ hsL t x - Vs X lp ξ hL' t x) i) : Ew) +
        (svec hsR t - svec hR' t) := by
    ext j
    simp only [Gs, svec, Vs, gradF, PiLp.add_apply, PiLp.sub_apply, PiLp.toLp_apply, mul_sub,
      Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := (XTu_le hs hX _).trans (mul_le_mul_of_nonneg_left (Vs_src_le (hsL := hsL) H ξ hs hX hL' t x) hs)
  linarith [show s * (A * ‖svec hsL t - svec hL' t‖) = s * A * ‖svec hsL t - svec hL' t‖ by ring]

lemma gronwallBound_zero_eq (K ε x : ℝ) : gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  by_cases hK : K = 0
  · subst hK; simp [gronwallBound_K0]
  · simp only [gronwallBound_of_K_ne_0 hK]; ring

/-- The Grönwall factor `Gb = (e^{KT} − 1)/K`, `K = As² + L`. -/
noncomputable def Gb (A s L T : ℝ) : ℝ := gronwallBound 0 (A * s ^ 2 + L) 1 T

lemma Gb_nonneg {A s L T : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hT : 0 ≤ T) : 0 ≤ Gb A s L T := by
  have h := gronwallBound_mono (δ := 0) (K := A * s ^ 2 + L) (ε := 1) le_rfl zero_le_one (by positivity) hT
  rwa [gronwallBound_x0] at h

variable {hL' : ι → ℝ → ℝ} {hR' : κ → ℝ → ℝ} {γ' : ℝ → EuclideanSpace ℝ κ}

include H hlp hs hX hL hr in
/-- **Stability of the flow in the sources**: if the sources are `η`-close on `[0, T]`, the flows from `0` are
`(As + 1)η·Gb`-close there. -/
theorem flow_src_close {T η : ℝ} (hT : 0 ≤ T) (hη : 0 ≤ η) (h0 : γ 0 = 0)
    (hγ : ∀ t, HasDerivAt γ (-Gs X lp r' ξ hsL hsR t (γ t)) t) (h0' : γ' 0 = 0)
    (hγ' : ∀ t, HasDerivAt γ' (-Gs X lp r' ξ hL' hR' t (γ' t)) t)
    (dL : ∀ t ∈ Icc 0 T, ‖svec hsL t - svec hL' t‖ ≤ η) (dR : ∀ t ∈ Icc 0 T, ‖svec hsR t - svec hR' t‖ ≤ η) :
    ∀ t ∈ Icc 0 T, ‖γ' t - γ t‖ ≤ (s * A + 1) * η * Gb A s L T := by
  have hA := H.hA
  set K : ℝ≥0 := ⟨A * s ^ 2 + L, by positivity⟩
  have hlip : ∀ t, LipschitzWith K (fun x => -Gs X lp r' ξ hsL hsR t x) := fun t =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, ← norm_neg, neg_sub_neg, neg_sub]
      exact Gs_lipx H hlp ξ hs hX hL hr t x y
  have cγ : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have cγ' : Continuous γ' := continuous_iff_continuousAt.2 fun t => (hγ' t).continuousAt
  intro t ht
  have := dist_le_of_approx_trajectories_ODE (v := fun t x => -Gs X lp r' ξ hsL hsR t x) (εf := 0)
    (εg := (s * A + 1) * η) (δ := 0) hlip cγ.continuousOn (fun t _ => (hγ t).hasDerivWithinAt)
    (fun t _ => by simp) cγ'.continuousOn (fun t _ => (hγ' t).hasDerivWithinAt)
    (fun t ht' => by
      rw [dist_eq_norm, neg_sub_neg]
      have h1 := Gs_src_le (hsL := hsL) (hsR := hsR) H ξ hs hX (r' := r') hL' hR' t (γ' t)
      have h2 := dL t (Ico_subset_Icc_self ht')
      have h3 := dR t (Ico_subset_Icc_self ht')
      have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hs hA)
      linarith [show (s * A + 1) * η = s * A * η + η by ring])
    (by rw [h0, h0', dist_self]) t ht
  rw [dist_comm, dist_eq_norm, sub_zero, zero_add, gronwallBound_zero_eq] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact gronwallBound_mono le_rfl zero_le_one (by positivity) ht.2

/-- The path of the flow with nearby sources is uniformly close. -/
noncomputable def Cc (A s L T : ℝ) : ℝ := (s * A + 1) * (1 + (A * s ^ 2 + L + A * s + 1) * Gb A s L T) + A

include H hlp hs hX hL hr in
theorem gs_close {T η : ℝ} (hT : 0 ≤ T) (hη : 0 ≤ η) (h0 : γ 0 = 0)
    (hγ : ∀ t, HasDerivAt γ (-Gs X lp r' ξ hsL hsR t (γ t)) t) (h0' : γ' 0 = 0)
    (hγ' : ∀ t, HasDerivAt γ' (-Gs X lp r' ξ hL' hR' t (γ' t)) t)
    (dL : ∀ t ∈ Icc 0 T, ‖svec hsL t - svec hL' t‖ ≤ η) (dR : ∀ t ∈ Icc 0 T, ‖svec hsR t - svec hR' t‖ ≤ η) :
    Close (gsPath X lp r' ξ hL' hR' γ') (gsPath X lp r' ξ hsL hsR γ) T (Cc A s L T * η) := by
  have hA := H.hA
  have hG := Gb_nonneg (s := s) hA hL hT
  have hd := flow_src_close H hlp ξ hs hX hL hr hT hη h0 hγ h0' hγ' dL dR
  set d := (s * A + 1) * η * Gb A s L T
  have hd0 : 0 ≤ d := by positivity
  have hC : Cc A s L T * η = (s * A + 1) * η + (A * s ^ 2 + L) * d + (A * s * d + d) + A * η := by
    simp only [Cc, d]; ring
  have hGs : ∀ t ∈ Icc 0 T, ‖Gs X lp r' ξ hL' hR' t (γ' t) - Gs X lp r' ξ hsL hsR t (γ t)‖ ≤
      (s * A + 1) * η + (A * s ^ 2 + L) * d := fun t ht => by
    have e : Gs X lp r' ξ hL' hR' t (γ' t) - Gs X lp r' ξ hsL hsR t (γ t) =
        (Gs X lp r' ξ hL' hR' t (γ' t) - Gs X lp r' ξ hsL hsR t (γ' t)) +
          (Gs X lp r' ξ hsL hsR t (γ' t) - Gs X lp r' ξ hsL hsR t (γ t)) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := Gs_src_le (hsL := hsL) (hsR := hsR) H ξ hs hX (r' := r') hL' hR' t (γ' t)
    rw [norm_sub_rev] at h1
    have h2 := Gs_lipx H hlp ξ hs hX hL hr (hsL := hsL) (hsR := hsR) t (γ' t) (γ t)
    have h3 := mul_le_mul_of_nonneg_left (dL t ht) (mul_nonneg hs hA)
    have h4 := mul_le_mul_of_nonneg_left (hd t ht) (by positivity : (0:ℝ) ≤ A * s ^ 2 + L)
    linarith [dR t ht, show (s * A + 1) * η = s * A * η + η by ring]
  have hVs : ∀ t ∈ Icc 0 T, ‖Vs X lp ξ hL' t (γ' t) - Vs X lp ξ hsL t (γ t)‖ ≤ A * η + A * s * d := fun t ht => by
    have e : Vs X lp ξ hL' t (γ' t) - Vs X lp ξ hsL t (γ t) =
        (Vs X lp ξ hL' t (γ' t) - Vs X lp ξ hsL t (γ' t)) + (Vs X lp ξ hsL t (γ' t) - Vs X lp ξ hsL t (γ t)) := by
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := Vs_src_le (hsL := hsL) H ξ hs hX hL' t (γ' t)
    rw [norm_sub_rev] at h1
    have h2 := dualV_lip (X := X) (lp := lp) (xiT ξ hsL t) hs hX hA H.lip (γ' t) (γ t)
    have h3 := mul_le_mul_of_nonneg_left (dL t ht) hA
    have h4 := mul_le_mul_of_nonneg_left (hd t ht) (mul_nonneg hA hs)
    have : ‖Vs X lp ξ hsL t (γ' t) - Vs X lp ξ hsL t (γ t)‖ ≤ A * s * ‖γ' t - γ t‖ := h2
    linarith
  have hAη : 0 ≤ A * η := mul_nonneg hA hη
  have hη1 : 0 ≤ (s * A + 1) * η := by positivity
  have hLd : 0 ≤ (A * s ^ 2 + L) * d := by positivity
  have hsd : 0 ≤ A * s * d := by positivity
  refine ⟨fun j t ht => ?_, fun i t ht => ?_, fun i t ht => ?_, fun j t ht => ?_⟩
  · have := (coord_le _ j).trans (hGs t ht)
    simp only [gsPath]
    rw [← abs_neg, show -(-Gs X lp r' ξ hL' hR' t (γ' t) j - -Gs X lp r' ξ hsL hsR t (γ t) j) =
      (Gs X lp r' ξ hL' hR' t (γ' t) - Gs X lp r' ξ hsL hsR t (γ t)) j by simp; ring, hC]
    linarith
  · have := (coord_le _ i).trans (hVs t ht)
    simp only [gsPath]
    rw [show Vs X lp ξ hL' t (γ' t) i - Vs X lp ξ hsL t (γ t) i =
      (Vs X lp ξ hL' t (γ' t) - Vs X lp ξ hsL t (γ t)) i by simp, hC]
    linarith
  · have := (coord_le _ i).trans (hVs t ht)
    simp only [gsPath]
    rw [show Vs X lp ξ hL' t (γ' t) i - Vs X lp ξ hsL t (γ t) i =
      (Vs X lp ξ hL' t (γ' t) - Vs X lp ξ hsL t (γ t)) i by simp, hC]
    linarith
  · have := (coord_le _ j).trans (hd t ht)
    simp only [gsPath]
    rw [← abs_neg, show -(-γ' t j - -γ t j) = (γ' t - γ t) j by simp; ring, hC]
    linarith

end Flow

/-! ### `C¹` approximation of `H¹` sources -/

section Approx

lemma int_sq_le_of_eLpNorm {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : eLpNorm f 2 μ ≤ ENNReal.ofReal δ) : ∫ x, f x ^ 2 ∂μ ≤ δ ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.ofReal_le_ofReal_iff hδ] at h
  have e : ∀ x, ‖f x‖ ^ (2:ENNReal).toReal = f x ^ 2 := by
    intro x; rw [show (2:ENNReal).toReal = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  simp_rw [e] at h
  rw [show ((2:ENNReal).toReal)⁻¹ = (1/2:ℝ) by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_le_iff] at h
  exact h.2

/-- Cauchy–Schwarz on `[0, t]`. -/
lemma cs_interval {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hi : IntervalIntegrable f volume 0 t)
    (hi2 : IntervalIntegrable (fun s => f s ^ 2) volume 0 t) :
    (∫ s in (0:ℝ)..t, f s) ^ 2 ≤ t * ∫ s in (0:ℝ)..t, f s ^ 2 := by
  have h0 : 0 ≤ ∫ s in (0:ℝ)..t, (f s - (∫ r in (0:ℝ)..t, f r) / t) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s _ => sq_nonneg _
  rcases ht.eq_or_lt with h | h
  · subst h; simp
  set m := ∫ r in (0:ℝ)..t, f r
  have e : ∫ s in (0:ℝ)..t, (f s - m / t) ^ 2 = (∫ s in (0:ℝ)..t, f s ^ 2) - 2 * (m / t) * m + (m / t) ^ 2 * t := by
    have : (fun s => (f s - m / t) ^ 2) = fun s => f s ^ 2 - 2 * (m / t) * f s + (m / t) ^ 2 := by
      funext s; ring
    rw [this, intervalIntegral.integral_add (hi2.sub (hi.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 (hi.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp; ring
  rw [e] at h0
  have : (m / t) ^ 2 * t = m ^ 2 / t := by field_simp
  rw [this] at h0
  have h2 : m ^ 2 / t ≤ ∫ s in (0:ℝ)..t, f s ^ 2 := by
    have : 2 * (m / t) * m = 2 * (m ^ 2 / t) := by ring
    linarith
  rw [div_le_iff₀ h] at h2; linarith

/-- `(∫₀ᵗ f)² ≤ T∫₀ᵀ f²` for `f ∈ L²(0, T)` and `t ∈ [0, T]`. -/
lemma cs_L2 {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : MemLp f 2 (μT T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0:ℝ)..t, f s) ^ 2 ≤ T * ∫ s in (0:ℝ)..T, f s ^ 2 := by
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2
  have i1 : IntervalIntegrable f volume 0 T := ii_memLp hT hf
  have i2 : IntervalIntegrable (fun s => f s ^ 2) volume 0 T := ii_of hT hf.integrable_sq
  have h1 := cs_interval ht.1 (i1.mono_set hsub) (i2.mono_set hsub)
  have h2 : ∫ s in (0:ℝ)..t, f s ^ 2 ≤ ∫ s in (0:ℝ)..T, f s ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall fun s => sq_nonneg (f s)) i2
  have h3 : 0 ≤ ∫ s in (0:ℝ)..t, f s ^ 2 := intervalIntegral.integral_nonneg ht.1 fun s _ => sq_nonneg _
  nlinarith [ht.2]

lemma norm_le_of_coord {τ : Type*} [Fintype τ] (x : EuclideanSpace ℝ τ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |x i| ≤ c) : ‖x‖ ≤ √(Fintype.card τ) * c := by
  have h2 : ‖x‖ ^ 2 ≤ Fintype.card τ * c ^ 2 := by
    rw [nsq]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2)
    simpa using this
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq hc, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt h2

/-- **`C¹` approximation of an `H¹(0, T)` function**: `h = h(0) + ∫₀ᵗ g`, `g ∈ L²`, is uniformly `√T δ`-close on
`[0, T]` to a `C¹` function with bounded derivative `g'`, the same value at `0`, and `∫₀ᵀ g'² ≤ (1+δ)∫₀ᵀ g² + δ + δ²`. -/
lemma exists_C1_approx1 {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : MemLp g 2 (μT T)) (h0 : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g' : ℝ →ᵇ ℝ, (∀ t ∈ Icc 0 T, |(h0 + ∫ s in (0:ℝ)..t, g s) - (h0 + ∫ s in (0:ℝ)..t, g' s)| ≤ √T * δ) ∧
      ∫ t in (0:ℝ)..T, g' t ^ 2 ≤ (1 + δ) * (∫ t in (0:ℝ)..T, g t ^ 2) + (δ + δ ^ 2) := by
  obtain ⟨g', hn, hm⟩ := hg.exists_boundedContinuous_eLpNorm_sub_le (μ := μT T) (by norm_num)
    (ε := ENNReal.ofReal δ) (by simpa using hδ)
  have hd : MemLp (fun t => g t - g' t) 2 (μT T) := hg.sub hm
  have hI : ∫ t in (0:ℝ)..T, (g t - g' t) ^ 2 ≤ δ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT.le]
    exact int_sq_le_of_eLpNorm hd hδ.le hn
  refine ⟨g', fun t ht => ?_, ?_⟩
  · have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2
    have e : (h0 + ∫ s in (0:ℝ)..t, g s) - (h0 + ∫ s in (0:ℝ)..t, g' s) = ∫ s in (0:ℝ)..t, (g s - g' s) := by
      rw [intervalIntegral.integral_sub ((ii_memLp hT hg).mono_set hsub) (g'.continuous.intervalIntegrable _ _)]
      ring
    rw [e]
    have h1 := cs_L2 hT hd ht
    have h2 : (∫ s in (0:ℝ)..t, (g s - g' s)) ^ 2 ≤ (√T * δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hT.le]; nlinarith
    exact abs_le_of_sq_le_sq' h2 (by positivity) |> fun h => abs_le.2 h
  · have i1 : IntervalIntegrable (fun t => g t ^ 2) volume 0 T := ii_of hT hg.integrable_sq
    have i2 : IntervalIntegrable (fun t => (g' t - g t) ^ 2) volume 0 T := by
      have := ii_of hT (hm.sub hg).integrable_sq; exact this
    have hmono : ∫ t in (0:ℝ)..T, g' t ^ 2 ≤
        ∫ t in (0:ℝ)..T, ((1 + δ) * g t ^ 2 + (1 + 1 / δ) * (g' t - g t) ^ 2) :=
      intervalIntegral.integral_mono_on hT.le ((g'.continuous.pow 2).intervalIntegrable _ _)
        ((i1.const_mul (1 + δ)).add (i2.const_mul (1 + 1 / δ))) fun t _ => by
          have := sq_add_le_eps (g t) (g' t - g t) hδ
          simp only [add_sub_cancel] at this
          exact this
    rw [intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    have hI' : ∫ t in (0:ℝ)..T, (g' t - g t) ^ 2 ≤ δ ^ 2 := by
      have : (fun t => (g' t - g t) ^ 2) = fun t => (g t - g' t) ^ 2 := by funext t; ring
      rw [this]; exact hI
    have h3 := mul_le_mul_of_nonneg_left hI' (by positivity : (0:ℝ) ≤ 1 + 1 / δ)
    have h4 : (1 + 1 / δ) * δ ^ 2 = δ + δ ^ 2 := by field_simp; ring
    linarith

/-- **`C¹` approximation of a vector of `H¹(0, T)` sources.** -/
lemma exists_C1_approx {τ : Type*} [Fintype τ] {T : ℝ} (hT : 0 < T) {h g : τ → ℝ → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (μT T)) (hh : ∀ i, ∀ t ∈ Icc 0 T, h i t = h i 0 + ∫ s in (0:ℝ)..t, g i s)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ h' : τ → ℝ → ℝ, (∀ i, ContDiff ℝ 1 (h' i)) ∧
      (∃ N, 0 ≤ N ∧ ∀ t t', ‖svec h' t - svec h' t'‖ ≤ N * |t - t'|) ∧ (∀ i, h' i 0 = h i 0) ∧
      (∀ t ∈ Icc 0 T, ‖svec h t - svec h' t‖ ≤ √(Fintype.card τ) * (√T * δ)) ∧
      ∫ t in (0:ℝ)..T, ‖svec (fun i => deriv (h' i)) t‖ ^ 2 ≤
        (1 + δ) * (∑ i, ∫ t in (0:ℝ)..T, g i t ^ 2) + Fintype.card τ * (δ + δ ^ 2) := by
  choose g' hc hI using fun i => exists_C1_approx1 hT (hg i) (h i 0) hδ
  set h' : τ → ℝ → ℝ := fun i t => h i 0 + ∫ s in (0:ℝ)..t, g' i s
  have hd : ∀ i t, HasDerivAt (h' i) (g' i t) t := fun i t =>
    (((g' i).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  have hdd : ∀ i, deriv (h' i) = g' i := fun i => funext fun t => (hd i t).deriv
  refine ⟨h', fun i => contDiff_one_iff_deriv.2 ⟨fun t => (hd i t).differentiableAt, by
      rw [hdd]; exact (g' i).continuous⟩, ⟨√(Fintype.card τ) * ∑ i, ‖g' i‖, by positivity, fun t t' => ?_⟩,
    fun i => by simp [h'], fun t ht => ?_, ?_⟩
  · rw [mul_assoc]
    refine norm_le_of_coord _ (by positivity) fun i => ?_
    simp only [svec, PiLp.sub_apply, PiLp.toLp_apply, h']
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
      ((g' i).continuous.intervalIntegrable _ _) ((g' i).continuous.intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t') (b := t) (C := ‖g' i‖)
      (f := fun s => g' i s) fun x _ => (g' i).norm_coe_le_norm x
    rw [Real.norm_eq_abs] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact Finset.single_le_sum (f := fun i => ‖g' i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  · refine norm_le_of_coord _ (by positivity) fun i => ?_
    simp only [svec, PiLp.sub_apply, PiLp.toLp_apply, h']
    rw [hh i t ht]
    exact hc i t ht
  · have e : ∀ t, ‖svec (fun i => deriv (h' i)) t‖ ^ 2 = ∑ i, g' i t ^ 2 := fun t => by
      rw [nsq]; simp only [svec, PiLp.toLp_apply, hdd]
    simp_rw [e]
    rw [int_sum_sq T (fun i t => g' i t) fun i => (g' i).continuous]
    refine (Finset.sum_le_sum fun i _ => hI i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Approx

/-! ### `lem:galerkin` with `H¹` sources -/

section Main

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma Close.symm {z z' : Path ι κ} {T η : ℝ} (h : Close z z' T η) : Close z' z T η :=
  ⟨fun j t ht => abs_sub_comm (z.a j t) _ ▸ h.a j t ht, fun i t ht => abs_sub_comm (z.v2 i t) _ ▸ h.v2 i t ht,
    fun i t ht => abs_sub_comm (z.v1 i t) _ ▸ h.v1 i t ht, fun j t ht => abs_sub_comm (z.ρ j t) _ ▸ h.ρ j t ht⟩

/-- The bound `Φ(δ)` of the density argument; `Φ(0)` is the bound for `C¹` sources. -/
noncomputable def PhiH1 (N M T G0 dL dR A s L c1 c2 den δ : ℝ) : ℝ :=
  (1 + δ) * (T ^ 2 * (C1norm G0 ((1 + δ) * dL + M * (δ + δ ^ 2) / N) ((1 + δ) * dR + N * (δ + δ ^ 2) / N) A s L T * N)
    / den) + (δ + δ ^ 2) * (c1 * c2)

lemma PhiH1_cont (N M T G0 dL dR A s L c1 c2 den : ℝ) : Continuous (PhiH1 N M T G0 dL dR A s L c1 c2 den) := by
  unfold PhiH1 C1norm U1src
  fun_prop

lemma PhiH1_zero (N M T G0 dL dR A s L c1 c2 den : ℝ) :
    PhiH1 N M T G0 dL dR A s L c1 c2 den 0 = T ^ 2 * (C1norm G0 dL dR A s L T * N) / den := by
  simp [PhiH1]

/-- **`lem:galerkin` with sources in `H¹(0, T)`**: for continuous sources `h(t) = h(0) + ∫₀ᵗ g`, `g ∈ L²(0, T)`, with
`‖G(0, 0)‖² ≤ G₀p`, `Σ_i∫₀ᵀ (g^L_i)² ≤ d_Lp`, `Σ_j∫₀ᵀ (g^R_j)² ≤ d_Rp` (`p = |κ|`), every solution `w` of the flow with
these sources from `0` gives a path solving the BEN system with sources, and every Galerkin saddle with these sources is
within `(2(L+s)²/μ² + 2)·T²C₁p/((2K−1)(2K+1))` of it in `L²(0, T)` (endpoint: `(L+s)²/(2μ)·…`), with
`C₁ = C1norm G₀ d_L d_R`: the constant of the `C¹` case (`galerkin_rate_h1_norm`), now for `H¹` sources. The proof
approximates the sources by `C¹` sources in `H¹`, and uses the stability of the flow (Grönwall) and of the projection
error. -/
theorem galerkin_rate_H1 {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L T G0 dL dR : ℝ} {ψ lp r' : ℝ → ℝ}
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s)
    (hX : OpB X s) (hμ : 0 < μ) (hL : 0 < L) (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L)
    (hr1 : ContDiff ℝ 1 r') {hsL dhL : ι → ℝ → ℝ} {hsR dhR : κ → ℝ → ℝ}
    (cL : ∀ i, Continuous (hsL i)) (cR : ∀ j, Continuous (hsR j))
    (mL : ∀ i, MemLp (dhL i) 2 (μT T)) (mR : ∀ j, MemLp (dhR j) 2 (μT T))
    (eL : ∀ i, ∀ t ∈ Icc 0 T, hsL i t = hsL i 0 + ∫ u in (0:ℝ)..t, dhL i u)
    (eR : ∀ j, ∀ t ∈ Icc 0 T, hsR j t = hsR j 0 + ∫ u in (0:ℝ)..t, dhR j u)
    (hT : 0 < T) (hK : 1 ≤ Kg) (hp : 0 < Fintype.card κ)
    (hG0 : ‖Gs X lp r' ξ hsL hsR 0 0‖ ^ 2 ≤ G0 * Fintype.card κ)
    (hdL : ∑ i, ∫ t in (0:ℝ)..T, dhL i t ^ 2 ≤ dL * Fintype.card κ)
    (hdR : ∑ j, ∫ t in (0:ℝ)..T, dhR j t ^ 2 ≤ dR * Fintype.card κ)
    {gR : EB → EB} (hR : RPair T gR r') {yL : ι → EB} {yR : κ → EB}
    (hcL : ∀ i, (∑ j, X i j • yR j) + gL ψ T (ξ i) (yL i) + bLs T (hsL i) (cL i) = 0)
    (hcR : ∀ j, (∑ i, X i j • yL i) + gR (yR j) + bRs hT (hsR j) (cR j) = 0)
    {γ : ℝ → EuclideanSpace ℝ κ} (h0 : γ 0 = 0) (hγ : ∀ t, HasDerivAt γ (-Gs X lp r' ξ hsL hsR t (γ t)) t) :
    FlowSrc X (fun i v => iteratedDeriv 1 ψ v + ξ i) r' hsL hsR T (gsPath X lp r' ξ hsL hsR γ) ∧
      (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPath X lp r' ξ hsL hsR γ)).sq t) ≤
        (2 * ((L + s) ^ 2 / μ ^ 2) + 2) *
          (T ^ 2 * (C1norm G0 dL dR A s L T * Fintype.card κ) / ((2 * Kg - 1) * (2 * Kg + 1))) ∧
      ∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2 ≤ (L + s) ^ 2 / (2 * μ) *
        (T ^ 2 * (C1norm G0 dL dR A s L T * Fintype.card κ) / ((2 * Kg - 1) * (2 * Kg + 1))) := by
  have HL := H.loss hlp
  set z := gsPath X lp r' ξ hsL hsR γ
  have hz := gs_flowSrc' HL hlp ξ hr cL cR h0 hγ hT
  have pz := gs_pcont HL ξ hr cL cR hγ
  set N : ℝ := (Fintype.card κ : ℝ)
  set M : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 hp
  set den : ℝ := (2 * Kg - 1) * (2 * Kg + 1)
  have hden : 0 < den := by
    have hk : (1 : ℝ) ≤ Kg := by exact_mod_cast hK
    simp only [den]; nlinarith
  set c0 := √(M + N) * √T
  set W := T ^ 3 * N + 2 * T * M + T * N
  set Φ := PhiH1 N M T G0 dL dR A s L W ((Cc A s L T * c0) ^ 2) den
  have key : ∀ δ > 0, perrP (Kg := Kg) T z ≤ Φ δ := by
    intro δ hδ
    obtain ⟨hL', cL', ⟨NL, hNL, lL⟩, hL0, dLc, dLd⟩ := exists_C1_approx hT mL eL hδ
    obtain ⟨hR', cR', ⟨NR, hNR, lR⟩, hR0, dRc, dRd⟩ := exists_C1_approx hT mR eR hδ
    obtain ⟨γ', h0', hγ'⟩ := gs_exists HL hlp ξ hs hX hμ.le hL.le hr hr1 cL' cR' hNL hNR lL lR
    set z' := gsPath X lp r' ξ hL' hR' γ'
    have pz' := gs_pcont HL ξ hr (fun i => (cL' i).continuous) (fun j => (cR' j).continuous) hγ'
    -- the projection error of the approximating flow
    have hG0' : ‖Gs X lp r' ξ hL' hR' 0 0‖ ^ 2 ≤ G0 * N := by
      have e : Gs X lp r' ξ hL' hR' 0 0 = Gs X lp r' ξ hsL hsR 0 0 := by
        have e1 : xiT ξ hL' 0 = xiT ξ hsL 0 := funext fun i => by simp [xiT, hL0 i]
        simp only [Gs, e1, hR0]
      rw [e]; exact hG0
    have hdL' : ∫ t in (0:ℝ)..T, ‖svec (fun i => deriv (hL' i)) t‖ ^ 2 ≤
        ((1 + δ) * dL + M * (δ + δ ^ 2) / N) * N := by
      refine dLd.trans (le_of_eq_of_le rfl ?_)
      have := mul_le_mul_of_nonneg_left hdL (by positivity : (0:ℝ) ≤ 1 + δ)
      have e : ((1 + δ) * dL + M * (δ + δ ^ 2) / N) * N = (1 + δ) * (dL * N) + M * (δ + δ ^ 2) := by
        field_simp
      rw [e]; linarith
    have hdR' : ∫ t in (0:ℝ)..T, ‖svec (fun j => deriv (hR' j)) t‖ ^ 2 ≤
        ((1 + δ) * dR + N * (δ + δ ^ 2) / N) * N := by
      refine dRd.trans (le_of_eq_of_le rfl ?_)
      have := mul_le_mul_of_nonneg_left hdR (by positivity : (0:ℝ) ≤ 1 + δ)
      have e : ((1 + δ) * dR + N * (δ + δ ^ 2) / N) * N = (1 + δ) * (dR * N) + N * (δ + δ ^ 2) := by
        field_simp
      rw [e]; linarith
    have hP' : perrP (Kg := Kg) T z' ≤
        T ^ 2 * (C1norm G0 ((1 + δ) * dL + M * (δ + δ ^ 2) / N) ((1 + δ) * dR + N * (δ + δ ^ 2) / N) A s L T * N) /
          den := by
      have h1 := approx_path hT hK (gs_smooth HL hlp ξ hr1 cL' cR' hγ')
      have h2 := gs_dsq_h1 HL hlp ξ hs hX hμ.le hL.le hr hr1 cL' cR' h0' hγ' hT
      have h3 := C1src_le (A := A) (s := s) (L := L) ξ cL' cR' hT.le hG0' hdL' hdR'
      refine h1.trans ?_
      simp only [Dapp]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h2.trans h3) (sq_nonneg T)) hden.le
    -- the two flows are uniformly close
    set η := c0 * δ
    have hη : 0 ≤ η := by positivity
    have sM : √M ≤ √(M + N) := Real.sqrt_le_sqrt (by linarith)
    have sN : √N ≤ √(M + N) := Real.sqrt_le_sqrt (by have : 0 ≤ M := Nat.cast_nonneg _; linarith)
    have dL'' : ∀ t ∈ Icc 0 T, ‖svec hsL t - svec hL' t‖ ≤ η := fun t ht =>
      (dLc t ht).trans (by simp only [η, c0, M]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_right sM (by positivity))
    have dR'' : ∀ t ∈ Icc 0 T, ‖svec hsR t - svec hR' t‖ ≤ η := fun t ht =>
      (dRc t ht).trans (by simp only [η, c0, N]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_right sN (by positivity))
    have hcl := (gs_close HL hlp ξ hs hX hL.le hr hT.le hη h0 hγ h0' hγ' dL'' dR'').symm
    have hp := perrP_pert (Kg := Kg) hT pz pz' hcl hδ
    refine hp.trans (le_of_le_of_eq (add_le_add (mul_le_mul_of_nonneg_left hP' (by positivity)) le_rfl) ?_)
    simp only [Φ, PhiH1, η]
    have e : (1 + 1 / δ) * (W * (Cc A s L T * (c0 * δ)) ^ 2) = (δ + δ ^ 2) * (W * (Cc A s L T * c0) ^ 2) := by
      field_simp; ring
    simp only [W] at e ⊢
    rw [e]
  have hlim : perrP (Kg := Kg) T z ≤ Φ 0 := by
    have ht : Tendsto Φ (𝓝[>] 0) (𝓝 (Φ 0)) :=
      ((PhiH1_cont _ _ _ _ _ _ _ _ _ _ _ _).tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)
  have hΦ0 : Φ 0 = T ^ 2 * (C1norm G0 dL dR A s L T * N) / den := PhiH1_zero _ _ _ _ _ _ _ _ _ _ _ _
  rw [hΦ0] at hlim
  obtain ⟨g1, g2⟩ := galerkin_rate_path_src' (Kg := Kg) hμ hL hs hT hK hX ξ hψ hr hR cL cR hcL hcR hz pz.a pz.ρ hlim
  have hw : ∀ j, z.w j T = γ T j := fun j => gs_w' HL ξ hr cL cR h0 hγ j T
  refine ⟨hz, g1, le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) g2⟩
  rw [hw j]

/-- **Normalized `lem:galerkin` with `H¹` sources**: dividing by `n = αp`, the squared `L²(0, T)` error and the terminal
error are `≤ C/((2K−1)(2K+1))`, and their square roots `≤ √C/K`, with `C` independent of `n`, `p`, `K`. -/
theorem galerkin_rate_H1_norm {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L T G0 dL dR α : ℝ} {ψ lp r' : ℝ → ℝ}
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s)
    (hX : OpB X s) (hμ : 0 < μ) (hL : 0 < L) (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L)
    (hr1 : ContDiff ℝ 1 r') {hsL dhL : ι → ℝ → ℝ} {hsR dhR : κ → ℝ → ℝ}
    (cL : ∀ i, Continuous (hsL i)) (cR : ∀ j, Continuous (hsR j))
    (mL : ∀ i, MemLp (dhL i) 2 (μT T)) (mR : ∀ j, MemLp (dhR j) 2 (μT T))
    (eL : ∀ i, ∀ t ∈ Icc 0 T, hsL i t = hsL i 0 + ∫ u in (0:ℝ)..t, dhL i u)
    (eR : ∀ j, ∀ t ∈ Icc 0 T, hsR j t = hsR j 0 + ∫ u in (0:ℝ)..t, dhR j u)
    (hT : 0 < T) (hK : 1 ≤ Kg) (hp : 0 < Fintype.card κ) (hα : 0 < α)
    (hnp : (Fintype.card ι : ℝ) = α * Fintype.card κ) (hG0n : 0 ≤ G0) (hdLn : 0 ≤ dL) (hdRn : 0 ≤ dR)
    (hG0 : ‖Gs X lp r' ξ hsL hsR 0 0‖ ^ 2 ≤ G0 * Fintype.card κ)
    (hdL : ∑ i, ∫ t in (0:ℝ)..T, dhL i t ^ 2 ≤ dL * Fintype.card κ)
    (hdR : ∑ j, ∫ t in (0:ℝ)..T, dhR j t ^ 2 ≤ dR * Fintype.card κ)
    {gR : EB → EB} (hR : RPair T gR r') {yL : ι → EB} {yR : κ → EB}
    (hcL : ∀ i, (∑ j, X i j • yR j) + gL ψ T (ξ i) (yL i) + bLs T (hsL i) (cL i) = 0)
    (hcR : ∀ j, (∑ i, X i j • yL i) + gR (yR j) + bRs hT (hsR j) (cR j) = 0)
    {γ : ℝ → EuclideanSpace ℝ κ} (h0 : γ 0 = 0) (hγ : ∀ t, HasDerivAt γ (-Gs X lp r' ξ hsL hsR t (γ t)) t) :
    let Cp := α⁻¹ * ((2 * ((L + s) ^ 2 / μ ^ 2) + 2) * (T ^ 2 * C1norm G0 dL dR A s L T))
    let Ce := α⁻¹ * ((L + s) ^ 2 / (2 * μ) * (T ^ 2 * C1norm G0 dL dR A s L T))
    (Fintype.card ι : ℝ)⁻¹ * (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPath X lp r' ξ hsL hsR γ)).sq t) ≤
        Cp / ((2 * Kg - 1) * (2 * Kg + 1)) ∧
      (Fintype.card ι : ℝ)⁻¹ * (∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2) ≤ Ce / ((2 * Kg - 1) * (2 * Kg + 1)) ∧
      Real.sqrt ((Fintype.card ι : ℝ)⁻¹ *
          (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPath X lp r' ξ hsL hsR γ)).sq t)) ≤ Real.sqrt Cp / Kg ∧
      Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * (∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2)) ≤ Real.sqrt Ce / Kg := by
  intro Cp Ce
  obtain ⟨_, g1, g2⟩ := galerkin_rate_H1 H hlp ξ hs hX hμ hL hψ hr hr1 cL cR mL mR eL eR hT hK hp hG0 hdL hdR hR
    hcL hcR h0 hγ
  have hp_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 hp
  have hn_pos : (0 : ℝ) < Fintype.card ι := by rw [hnp]; positivity
  have hk_pos : (0 : ℝ) < Kg := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hden_pos : (0 : ℝ) < (2 * Kg - 1) * (2 * Kg + 1) := by
    have hk1 : (1 : ℝ) ≤ Kg := by exact_mod_cast hK
    nlinarith
  have hC1 : 0 ≤ C1norm G0 dL dR A s L T := C1norm_nonneg hG0n hdLn hdRn hT.le
  have hdiv : ∀ c : ℝ, (Fintype.card ι : ℝ)⁻¹ *
      (c * (T ^ 2 * (C1norm G0 dL dR A s L T * Fintype.card κ) / ((2 * Kg - 1) * (2 * Kg + 1)))) =
        (α⁻¹ * (c * (T ^ 2 * C1norm G0 dL dR A s L T))) / ((2 * Kg - 1) * (2 * Kg + 1)) := fun c => by
    rw [hnp]; field_simp
  have hb1 := (mul_le_mul_of_nonneg_left g1 (inv_nonneg.2 hn_pos.le)).trans_eq (hdiv _)
  have hb2 := (mul_le_mul_of_nonneg_left g2 (inv_nonneg.2 hn_pos.le)).trans_eq (hdiv _)
  have hsqrt : ∀ x c : ℝ, 0 ≤ c → x ≤ c / ((2 * Kg - 1) * (2 * Kg + 1)) →
      Real.sqrt x ≤ Real.sqrt c / Kg := fun x c hc hx => by
    have hle : x ≤ c / (Kg : ℝ) ^ 2 := by
      refine hx.trans ?_
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_legendre_den_le hK) hc
    calc Real.sqrt x ≤ Real.sqrt (c / (Kg : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt c / Real.sqrt ((Kg : ℝ) ^ 2) := Real.sqrt_div hc _
      _ = Real.sqrt c / Kg := by rw [Real.sqrt_sq hk_pos.le]
  exact ⟨hb1, hb2, hsqrt _ _ (by positivity) hb1, hsqrt _ _ (by positivity) hb2⟩

end Main

end FrozenCGMT.BENRow
