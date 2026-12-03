/-
**`thm:main`, value bounds without the ad-hoc quadratic growth assumption on `f`.**

Under `(A1)`–`(A3)` (`IIDFam Q FL FR Λ N`), `‖∇³f(ξ, y)‖ ≤ Q.c₃` holds for every row input `ξ` and every `y ∈ ℝ^K`
(`IIDFam.norm_d2_gL_le`, `IIDFam.norm_d2_gR_le`), which yields the cubic growth bound

  `|f(ξ, y)| ≤ |f(ξ, 0)| + ‖∇f(ξ, 0)‖ ‖y‖ + ‖∇²f(ξ, 0)‖ ‖y‖² + Q.c₃ ‖y‖³`   (`abs_f_le_cubic`)

directly from the paper's assumptions. Using `E‖x_s‖⁴ < ∞` (`Zk_ann`), this closes the quadratic-growth gap in:
1. **`value_ann_cubic`**: `|E V(1) − E V(0) − n c⋆| ≤ CVa`, under only `E|f(0)| < ∞`, `E‖∇²f(0)‖² < ∞`, `E‖∇f(0)‖⁴ < ∞`.
2. **`memLp_ωL_cubic`**: `ω_L ∈ L²(P)` under `f(·, 0) ∈ L²`, `E‖∇²f(0)‖⁴ < ∞`, `E‖∇f(0)‖⁸ < ∞`.
3. **`joint_v0_fluct_cubic`** and **`joint_value_fluct_cubic`**: the joint non-asymptotic tail bounds for
   `V(0)/n − v₀` and `V(1)/n − (v₀ + c⋆)` without any quadratic growth assumption on `f`.
-/
import FrozenCGMT.Annealed.ValueAnn
import FrozenCGMT.General.AnnealedGaps

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge FrozenCGMT.Annealed
open FrozenCGMT.Est (Consts T3 vn)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.General

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "W" => (ι → ΞL) × (κ → ΞR)
local notation "θs" => Frozen.Core.thS

/-! ### 1. Cubic growth bound from `‖∇³f‖ ≤ c₃` -/

/-- If `∇f = g` is `C²` with `‖∇²g‖ ≤ c₃` globally, then
`|f(y)| ≤ |f(0)| + ‖g(0)‖ ‖y‖ + ‖fderiv g 0‖ ‖y‖² + c₃ ‖y‖³`. -/
lemma abs_f_le_cubic {f : EK → ℝ} {g : EK → EK} {c₃ : ℝ} (hc₃ : 0 ≤ c₃)
    (hf : ∀ y, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : ContDiff ℝ 2 g)
    (h3 : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ c₃) (y : EK) :
    |f y| ≤ |f 0| + ‖g 0‖ * ‖y‖ + ‖fderiv ℝ g 0‖ * ‖y‖ ^ 2 + c₃ * ‖y‖ ^ 3 := by
  have hdg : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hd2g : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hlip_dg : ∀ z : EK, ‖fderiv ℝ g z‖ ≤ ‖fderiv ℝ g 0‖ + c₃ * ‖z‖ := fun z => by
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ g) (x := 0) (y := z)
      (fun u _ => hd2g u) (fun u _ => h3 u) (Set.mem_univ _) (Set.mem_univ _)
    rw [sub_zero] at h
    have := norm_sub_norm_le (fderiv ℝ g z) (fderiv ℝ g 0)
    linarith
  have hlip_g : ∀ z : EK, ‖g z‖ ≤ ‖g 0‖ + ‖fderiv ℝ g 0‖ * ‖z‖ + c₃ * ‖z‖ ^ 2 := fun z => by
    have h := (convex_closedBall (0 : EK) ‖z‖).norm_image_sub_le_of_norm_fderiv_le (f := g) (x := 0) (y := z)
      (C := ‖fderiv ℝ g 0‖ + c₃ * ‖z‖) (fun u _ => hdg u)
      (fun u hu => by
        rw [mem_closedBall_zero_iff] at hu
        have := hlip_dg u
        have := mul_le_mul_of_nonneg_left hu hc₃
        linarith)
      (Metric.mem_closedBall_self (norm_nonneg z)) (by simp)
    rw [sub_zero] at h
    have := norm_sub_norm_le (g z) (g 0)
    linarith [show (‖fderiv ℝ g 0‖ + c₃ * ‖z‖) * ‖z‖ = ‖fderiv ℝ g 0‖ * ‖z‖ + c₃ * ‖z‖ ^ 2 by ring]
  have hf_mv := (convex_closedBall (0 : EK) ‖y‖).norm_image_sub_le_of_norm_fderiv_le (f := f) (x := 0) (y := y)
    (C := ‖g 0‖ + ‖fderiv ℝ g 0‖ * ‖y‖ + c₃ * ‖y‖ ^ 2)
    (fun z _ => (hf z).differentiableAt)
    (fun z hz => by
      rw [mem_closedBall_zero_iff] at hz
      rw [(hf z).fderiv, innerSL_apply_norm]
      have := hlip_g z
      have h1 := mul_le_mul_of_nonneg_left hz (norm_nonneg (fderiv ℝ g 0))
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 2) hc₃
      linarith)
    (Metric.mem_closedBall_self (norm_nonneg y)) (by simp)
  rw [sub_zero, Real.norm_eq_abs] at hf_mv
  have := abs_sub_abs_le_abs_sub (f y) (f 0)
  linarith [show (‖g 0‖ + ‖fderiv ℝ g 0‖ * ‖y‖ + c₃ * ‖y‖ ^ 2) * ‖y‖ =
    ‖g 0‖ * ‖y‖ + ‖fderiv ℝ g 0‖ * ‖y‖ ^ 2 + c₃ * ‖y‖ ^ 3 by ring]

/-! ### 2. Extracting `‖∇³f_r‖ ≤ Q.c₃` directly from `RowSep` + `MHyps` -/

/-- For a row-separable model satisfying `MHyps`, every row gradient `R.gr r` has `‖∇²(R.gr r) y‖ ≤ Q.c₃`. -/
lemma norm_d2_row_le {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) (R : RowSep C) (r : ι ⊕ κ) (y : EK) :
    ‖fderiv ℝ (fderiv ℝ (R.gr r)) y‖ ≤ Q.c₃ := by
  have hc₃ : 0 ≤ Q.c₃ := Q.hc₃
  -- `R.gr r = rowL r ∘ m.gf ∘ embL r`
  have hcomp : R.gr r = fun z => rowL r (m.gf (embL r z)) := by
    ext z
    rw [R.rowL_gf r (embL r z), rowL_embL_self]
  have hfd1 : ∀ z : EK, fderiv ℝ (R.gr r) z =
      (rowL r).comp ((fderiv ℝ m.gf (embL r z)).comp (embL r)) := fun z => by
    rw [hcomp]
    have h1 : HasFDerivAt m.gf (fderiv ℝ m.gf (embL r z)) (embL r z) :=
      (m.hgf.differentiable (by norm_num) (embL r z)).hasFDerivAt
    have h2 : HasFDerivAt (fun x : EK => rowL r (m.gf (embL r x)))
        ((rowL r).comp ((fderiv ℝ m.gf (embL r z)).comp (embL r))) z :=
      (rowL r).hasFDerivAt.comp z (h1.comp z (embL r).hasFDerivAt)
    exact h2.fderiv
  have hfd2 : ∀ u v : EK, fderiv ℝ (fderiv ℝ (R.gr r)) y u v =
      rowL r (m.D3 (embL r y) (embL r u) (embL r v)) := fun u v => by
    let hL : (Sp →L[ℝ] Sp) →L[ℝ] (EK →L[ℝ] EK) :=
      (ContinuousLinearMap.compL ℝ EK Sp EK (rowL r)).comp
        ((ContinuousLinearMap.compL ℝ EK Sp Sp).flip (embL r))
    have hfeq : fderiv ℝ (R.gr r) = fun z => hL (fderiv ℝ m.gf (embL r z)) := by
      ext z w; simp only [hfd1, hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.flip_apply]
    have hd1 : HasFDerivAt (fderiv ℝ m.gf) (m.D3 (embL r y)) (embL r y) :=
      ((m.hgf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) (embL r y)).hasFDerivAt
    have hd2 : HasFDerivAt (fderiv ℝ (R.gr r))
        (hL.comp ((m.D3 (embL r y)).comp (embL r))) y := by
      rw [hfeq]
      exact hL.hasFDerivAt.comp y (hd1.comp y (embL r).hasFDerivAt)
    rw [hd2.fderiv]
    simp only [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ hc₃ fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc₃ (norm_nonneg u)) fun v => ?_
  set w := fderiv ℝ (fderiv ℝ (R.gr r)) y u v
  have hinner : ⟪w, w⟫ = T3 (C.T (embL r y) r) (ofLp u) (ofLp w) (ofLp v) := by
    have hw_eq : ⟪w, w⟫ = ⟪m.D3 (embL r y) (embL r u) (embL r v), embL r w⟫ := by
      rw [real_inner_comm (embL r w) (m.D3 (embL r y) (embL r u) (embL r v)), inner_embL]
      exact congrArg (fun t => ⟪w, t⟫) (hfd2 u v)
    rw [hw_eq]
    have hD3 := C.hD3 (embL r y) (embL r u)
    have hmat : ⟪m.D3 (embL r y) (embL r u) (embL r v), embL r w⟫ =
        ∑ p : (ι ⊕ κ) × K, ∑ q : (ι ⊕ κ) × K,
          mat (m.D3 (embL r y) (embL r u)) p q * (embL r v) q * (embL r w) p := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hmv : (m.D3 (embL r y) (embL r u) (embL r v)) p =
          ∑ q, mat (m.D3 (embL r y) (embL r u)) p q * (embL r v) q := by
        conv_lhs => rw [← clm_mat (m.D3 (embL r y) (embL r u))]
        rfl
      rw [RCLike.inner_apply, conj_trivial, hmv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hmat, hD3]
    simp only [Fintype.sum_prod_type, embL_apply, Est.D3, Est.T3]
    rw [Finset.sum_eq_single r (fun r' _ hr' => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hr']) (by simp)]
    simp only [ite_true]
    have hinner_r : ∀ a : K,
        (∑ r2 : ι ⊕ κ, ∑ b : K,
          (if r = r2 then ∑ c : K, C.T (embL r y) r c a b * u.ofLp c else 0) *
            (if r2 = r then v.ofLp b else 0) * w.ofLp a) =
        ∑ b : K, ∑ c : K, C.T (embL r y) r c a b * u.ofLp c * w.ofLp a * v.ofLp b := fun a => by
      rw [Finset.sum_eq_single r (fun r2 _ hr2 => Finset.sum_eq_zero fun _ _ => by simp [hr2]) (by simp)]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hinner_r]
    -- Reorder `∑ a, ∑ b, ∑ c` to `∑ c, ∑ a, ∑ b`
    calc ∑ a : K, ∑ b : K, ∑ c : K, C.T (embL r y) r c a b * u.ofLp c * w.ofLp a * v.ofLp b
        = ∑ a : K, ∑ c : K, ∑ b : K, C.T (embL r y) r c a b * u.ofLp c * w.ofLp a * v.ofLp b :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c : K, ∑ a : K, ∑ b : K, C.T (embL r y) r c a b * u.ofLp c * w.ofLp a * v.ofLp b :=
          Finset.sum_comm
  have htri : |⟪w, w⟫| ≤ Q.c₃ * ‖u‖ * ‖v‖ * ‖w‖ := by
    rw [hinner]
    have h := H.hT (embL r y) r (ofLp u) (ofLp w) (ofLp v)
    have hvn : ∀ x : EK, vn (ofLp x) = ‖x‖ := fun x => by
      simp only [vn, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
      congr 1; simp only [dotProduct, sq]
    simp only [hvn] at h
    linarith [show Q.c₃ * ‖u‖ * ‖w‖ * ‖v‖ = Q.c₃ * ‖u‖ * ‖v‖ * ‖w‖ by ring]
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at htri
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; positivity
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    have : ‖w‖ * ‖w‖ ≤ (Q.c₃ * ‖u‖ * ‖v‖) * ‖w‖ := by rwa [sq] at htri
    exact le_of_mul_le_mul_right this hw_pos

/-- For an `IIDFam`, `‖∇³f^L(ξ, y)‖ ≤ Q.c₃` for all `ξ, y`. -/
lemma norm_d2_gL_le [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    (F : IIDFam Q FL FR Λ N) (ς₀ : ΞR) (ξ : ΞL) (y : EK) :
    ‖fderiv ℝ (fderiv ℝ (FL.g ξ)) y‖ ≤ Q.c₃ := by
  let i₀ : ι := Classical.arbitrary ι
  let w : W := (fun _ => ξ, fun _ => ς₀)
  have h := norm_d2_row_le (F.H w) (F.R w) (Sum.inl i₀) y
  rwa [(F.RI w).hgL i₀] at h

/-- For an `IIDFam`, `‖∇³f^R(ς, y)‖ ≤ Q.c₃` for all `ς, y`. -/
lemma norm_d2_gR_le [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    (F : IIDFam Q FL FR Λ N) (ξ₀ : ΞL) (ς : ΞR) (y : EK) :
    ‖fderiv ℝ (fderiv ℝ (FR.g ς)) y‖ ≤ Q.c₃ := by
  let j₀ : κ := Classical.arbitrary κ
  let w : W := (fun _ => ξ₀, fun _ => ς)
  have h := norm_d2_row_le (F.H w) (F.R w) (Sum.inr j₀) y
  rwa [(F.RI w).hgR j₀] at h

/-- Cubic growth bound for `FL.f` derived directly from `IIDFam`. -/
lemma abs_fL_le_cubic [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    (F : IIDFam Q FL FR Λ N) (ς₀ : ΞR) (ξ : ΞL) (y : EK) :
    |FL.f ξ y| ≤ |FL.f ξ 0| + ‖FL.g ξ 0‖ * ‖y‖ + ‖fderiv ℝ (FL.g ξ) 0‖ * ‖y‖ ^ 2 + Q.c₃ * ‖y‖ ^ 3 := by
  let i₀ : ι := Classical.arbitrary ι
  let w : W := (fun _ => ξ, fun _ => ς₀)
  have hfr : ∀ z, HasFDerivAt (FL.f ξ) (innerSL ℝ (FL.g ξ z)) z := fun z => by
    have := (F.R w).hfr (Sum.inl i₀) z
    rwa [(F.RI w).hfL i₀, (F.RI w).hgL i₀] at this
  have hgr : ContDiff ℝ 2 (FL.g ξ) := by
    have := ((F.R w).hgr (Sum.inl i₀)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    rwa [(F.RI w).hgL i₀] at this
  exact abs_f_le_cubic Q.hc₃ hfr hgr (norm_d2_gL_le F ς₀ ξ) y

/-- Cubic growth bound for `FR.f` derived directly from `IIDFam`. -/
lemma abs_fR_le_cubic [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    (F : IIDFam Q FL FR Λ N) (ξ₀ : ΞL) (ς : ΞR) (y : EK) :
    |FR.f ς y| ≤ |FR.f ς 0| + ‖FR.g ς 0‖ * ‖y‖ + ‖fderiv ℝ (FR.g ς) 0‖ * ‖y‖ ^ 2 + Q.c₃ * ‖y‖ ^ 3 := by
  let j₀ : κ := Classical.arbitrary κ
  let w : W := (fun _ => ξ₀, fun _ => ς)
  have hfr : ∀ z, HasFDerivAt (FR.f ς) (innerSL ℝ (FR.g ς z)) z := fun z => by
    have := (F.R w).hfr (Sum.inr j₀) z
    rwa [(F.RI w).hfR j₀, (F.RI w).hgR j₀] at this
  have hgr : ContDiff ℝ 2 (FR.g ς) := by
    have := ((F.R w).hgr (Sum.inr j₀)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    rwa [(F.RI w).hgR j₀] at this
  exact abs_f_le_cubic Q.hc₃ hfr hgr (norm_d2_gR_le F ξ₀ ς) y

/-! ### 3. `value_ann_cubic`: annealed value bound without quadratic growth -/

/-- Helper: `|f(ξ, y)| ≤ (|f(ξ, 0)| + ½‖g(ξ, 0)‖² + ½‖∇g(ξ, 0)‖²) + (1 + c₃)(1 + ‖y‖⁴)`. -/
private lemma abs_f_le_quartic {f0 g0 H0 c₃ y : ℝ} (hc₃ : 0 ≤ c₃) (hy : 0 ≤ y) :
    f0 + g0 * y + H0 * y ^ 2 + c₃ * y ^ 3 ≤
      (f0 + g0 ^ 2 / 2 + H0 ^ 2 / 2) + (1 + c₃) * (1 + y ^ 4) := by
  have h1 : g0 * y ≤ g0 ^ 2 / 2 + y ^ 2 / 2 := by nlinarith [sq_nonneg (g0 - y)]
  have h2 : H0 * y ^ 2 ≤ H0 ^ 2 / 2 + y ^ 4 / 2 := by nlinarith [sq_nonneg (H0 - y ^ 2)]
  have h3 : y ^ 2 / 2 ≤ 1 / 2 + y ^ 4 / 2 := by nlinarith [sq_nonneg (y ^ 2 - 1)]
  have h4 : y ^ 3 ≤ 1 + y ^ 4 := by
    rcases le_total y 1 with h | h
    · have : y ^ 3 ≤ 1 := pow_le_one₀ hy h
      have : 0 ≤ y ^ 4 := pow_nonneg hy 4
      linarith
    · have : y ^ 3 ≤ y ^ 4 := pow_le_pow_right₀ h (by norm_num)
      linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hc₃
  linarith

/-- `∑ r, ‖rowL r x‖ ^ 4 ≤ ‖x‖ ^ 4`. -/
private lemma sum_norm_rowL_pow4_le (x : Sp) : ∑ r : ι ⊕ κ, ‖rowL r x‖ ^ 4 ≤ ‖x‖ ^ 4 := by
  rw [show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, ← sum_norm_rowL_sq x]
  have hnonneg : ∀ r : ι ⊕ κ, 0 ≤ ‖rowL r x‖ ^ 2 := fun _ => sq_nonneg _
  have hsq : (∑ r : ι ⊕ κ, ‖rowL r x‖ ^ 2) ^ 2 =
      ∑ r : ι ⊕ κ, ‖rowL r x‖ ^ 2 * ∑ r' : ι ⊕ κ, ‖rowL r' x‖ ^ 2 := by
    rw [sq, Finset.sum_mul]
  rw [hsq]
  refine Finset.sum_le_sum fun r _ => ?_
  have hle : ‖rowL r x‖ ^ 2 ≤ ∑ r' : ι ⊕ κ, ‖rowL r' x‖ ^ 2 :=
    Finset.single_le_sum (fun r' _ => hnonneg r') (Finset.mem_univ r)
  calc ‖rowL r x‖ ^ 4 = ‖rowL r x‖ ^ 2 * ‖rowL r x‖ ^ 2 := by ring
    _ ≤ ‖rowL r x‖ ^ 2 * ∑ r' : ι ⊕ κ, ‖rowL r' x‖ ^ 2 := mul_le_mul_of_nonneg_left hle (hnonneg r)

/-- Pointwise bound on `|Vs F s p|` using only `IIDFam` (cubic growth of `f`, no quadratic growth assumption). -/
lemma abs_Vs_le_cubic [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    (F : IIDFam Q FL FR Λ N) (ξ₀ : ΞL) (ς₀ : ΞR) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (p : W × (Fin (N + 1) → ℝ)) :
    let A := (∑ c, (‖F.m₀.M c‖ + ‖F.m₀.nv c‖)) + ‖F.m₀.S0‖
    let Y := 1 + ‖(F.m p.1).X (θs s p.2)‖ ^ 2
    let hL : ΞL → ℝ := fun ξ => |FL.f ξ 0| + ‖FL.g ξ 0‖ ^ 2 / 2 + ‖fderiv ℝ (FL.g ξ) 0‖ ^ 2 / 2
    let hR : ΞR → ℝ := fun ς => |FR.f ς 0| + ‖FR.g ς 0‖ ^ 2 / 2 + ‖fderiv ℝ (FR.g ς) 0‖ ^ 2 / 2
    |Vs F s p| ≤ 2 * (∑ c, |p.2 c| * (A * Y)) + A * Y +
      (1 + Q.c₃) * ((nR + pR) + ‖(F.m p.1).X (θs s p.2)‖ ^ 4) +
      ((∑ i, hL (p.1.1 i)) + ∑ j, hR (p.1.2 j)) := by
  intro A Y hL hR
  set x := (F.m p.1).X (θs s p.2)
  set g := p.2
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hsq1 : Real.sqrt s ≤ 1 := Real.sqrt_le_one.2 hs1
  have hsq2 : Real.sqrt (1 - s) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hsq10 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
  have hsq20 : 0 ≤ Real.sqrt (1 - s) := Real.sqrt_nonneg _
  have hY0 : 0 ≤ Y := by simp only [Y]; positivity
  have hA0 : 0 ≤ A := by
    have : 0 ≤ ∑ c, (‖F.m₀.M c‖ + ‖F.m₀.nv c‖) := sum_nonneg fun c _ => by positivity
    have := norm_nonneg F.m₀.S0
    simp only [A]; linarith
  have hMc : ∀ c, ‖F.m₀.M c‖ ≤ A := fun c => by
    have h1 : ‖F.m₀.M c‖ ≤ ∑ c', (‖F.m₀.M c'‖ + ‖F.m₀.nv c'‖) :=
      le_trans (le_add_of_nonneg_right (norm_nonneg (F.m₀.nv c)))
        (Finset.single_le_sum (f := fun c' => ‖F.m₀.M c'‖ + ‖F.m₀.nv c'‖) (fun c' _ => by positivity) (Finset.mem_univ c))
    have := norm_nonneg F.m₀.S0
    simp only [A]; linarith
  have hnc : ∀ c, ‖F.m₀.nv c‖ ≤ A := fun c => by
    have h1 : ‖F.m₀.nv c‖ ≤ ∑ c', (‖F.m₀.M c'‖ + ‖F.m₀.nv c'‖) :=
      le_trans (le_add_of_nonneg_left (norm_nonneg (F.m₀.M c)))
        (Finset.single_le_sum (f := fun c' => ‖F.m₀.M c'‖ + ‖F.m₀.nv c'‖) (fun c' _ => by positivity) (Finset.mem_univ c))
    have := norm_nonneg F.m₀.S0
    simp only [A]; linarith
  have hS0 : ‖F.m₀.S0‖ ≤ A := by
    have : 0 ≤ ∑ c, (‖F.m₀.M c‖ + ‖F.m₀.nv c‖) := sum_nonneg fun c _ => by positivity
    simp only [A]; linarith
  have hxY : ‖x‖ ^ 2 ≤ Y := by simp only [Y]; linarith
  have hxY1 : ‖x‖ ≤ Y := by simp only [Y]; nlinarith [sq_nonneg (‖x‖ - 1)]
  have t1 : ∀ c, |(Real.sqrt s * g c) * (⟪F.m₀.M c x, x⟫ / 2)| ≤ |g c| * (A * Y) / 2 := fun c => by
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg hsq10, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : |⟪F.m₀.M c x, x⟫| ≤ A * Y :=
      (abs_real_inner_le_norm _ _).trans <|
        ((mul_le_mul_of_nonneg_right ((F.m₀.M c).le_opNorm x) (norm_nonneg x)).trans_eq
          (by ring)).trans (mul_le_mul (hMc c) hxY (sq_nonneg _) hA0)
    have h2 : Real.sqrt s * |g c| ≤ |g c| := mul_le_of_le_one_left (abs_nonneg _) hsq1
    have := mul_le_mul h2 (div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2)) (by positivity) (abs_nonneg _)
    linarith [show |g c| * (A * Y / 2) = |g c| * (A * Y) / 2 by ring]
  have t2 : ∀ c, |(Real.sqrt (1 - s) * g c) * ⟪F.m₀.nv c, x⟫| ≤ |g c| * (A * Y) := fun c => by
    rw [abs_mul, abs_mul, abs_of_nonneg hsq20]
    have h1 : |⟪F.m₀.nv c, x⟫| ≤ A * Y :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hnc c) hxY1 (norm_nonneg _) hA0)
    have h2 : Real.sqrt (1 - s) * |g c| ≤ |g c| := mul_le_of_le_one_left (abs_nonneg _) hsq2
    exact mul_le_mul h2 h1 (abs_nonneg _) (abs_nonneg _)
  have t3 : |Real.sqrt (1 - s) ^ 2 * (⟪F.m₀.S0 x, x⟫ / 2)| ≤ A * Y := by
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : |⟪F.m₀.S0 x, x⟫| ≤ A * Y :=
      (abs_real_inner_le_norm _ _).trans <|
        ((mul_le_mul_of_nonneg_right (F.m₀.S0.le_opNorm x) (norm_nonneg x)).trans_eq
          (by ring)).trans (mul_le_mul hS0 hxY (sq_nonneg _) hA0)
    have h2 : Real.sqrt (1 - s) ^ 2 ≤ 1 := by rw [Real.sq_sqrt (by linarith)]; linarith
    have := mul_le_mul h2 (div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2)) (by positivity) zero_le_one
    linarith [mul_nonneg hA0 hY0]
  have t4 : |fsum (F.R p.1) x| ≤
      (1 + Q.c₃) * ((nR + pR) + ‖x‖ ^ 4) + ((∑ i, hL (p.1.1 i)) + ∑ j, hR (p.1.2 j)) := by
    have hfsum : fsum (F.R p.1) x = ∑ r : ι ⊕ κ, Bridge.rowF FL FR p.1 r (rowL r x) := by
      unfold fsum
      refine Finset.sum_congr rfl fun r _ => ?_
      rcases r with i | j
      · exact congrFun ((F.RI p.1).hfL i) _
      · exact congrFun ((F.RI p.1).hfR j) _
    rw [hfsum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hr : ∀ r : ι ⊕ κ, |Bridge.rowF FL FR p.1 r (rowL r x)| ≤
        (1 + Q.c₃) * (1 + ‖rowL r x‖ ^ 4) + Sum.elim (fun i => hL (p.1.1 i)) (fun j => hR (p.1.2 j)) r := by
      rintro (i | j)
      · simp only [Bridge.rowF, Sum.elim_inl]
        have hc := abs_fL_le_cubic F ς₀ (p.1.1 i) (rowL (Sum.inl i) x)
        have hq := abs_f_le_quartic (f0 := |FL.f (p.1.1 i) 0|) (g0 := ‖FL.g (p.1.1 i) 0‖)
          (H0 := ‖fderiv ℝ (FL.g (p.1.1 i)) 0‖) Q.hc₃ (norm_nonneg (rowL (Sum.inl i) x))
        simp only [hL]; linarith
      · simp only [Bridge.rowF, Sum.elim_inr]
        have hc := abs_fR_le_cubic F ξ₀ (p.1.2 j) (rowL (Sum.inr j) x)
        have hq := abs_f_le_quartic (f0 := |FR.f (p.1.2 j) 0|) (g0 := ‖FR.g (p.1.2 j) 0‖)
          (H0 := ‖fderiv ℝ (FR.g (p.1.2 j)) 0‖) Q.hc₃ (norm_nonneg (rowL (Sum.inr j) x))
        simp only [hR]; linarith
    refine (sum_le_sum fun r _ => hr r).trans ?_
    have hsum_h : ∑ r : ι ⊕ κ, Sum.elim (fun i => hL (p.1.1 i)) (fun j => hR (p.1.2 j)) r =
        (∑ i, hL (p.1.1 i)) + ∑ j, hR (p.1.2 j) := by simp [Fintype.sum_sum_type]
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_sum, Nat.cast_add, hsum_h]
    have h4 := sum_norm_rowL_pow4_le x
    have hc₃ : 0 ≤ 1 + Q.c₃ := by have := Q.hc₃; linarith
    have := mul_le_mul_of_nonneg_left h4 hc₃
    linarith
  set S1 := ∑ c, (Real.sqrt s * g c) * (⟪F.m₀.M c x, x⟫ / 2)
  set S2 := ∑ c, (Real.sqrt (1 - s) * g c) * ⟪F.m₀.nv c, x⟫
  have e1 : |S1| ≤ ∑ c, |g c| * (A * Y) / 2 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => t1 c)
  have e2 : |S2| ≤ ∑ c, |g c| * (A * Y) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => t2 c)
  have e3 : ∑ c, |g c| * (A * Y) / 2 + ∑ c, |g c| * (A * Y) = 3 / 2 * ∑ c, |g c| * (A * Y) := by
    rw [← sum_div]; ring
  have hG0 : 0 ≤ ∑ c, |g c| * (A * Y) := sum_nonneg fun c _ => by positivity
  have e4 := abs_add_le (S1 + S2 + fsum (F.R p.1) x) (Real.sqrt (1 - s) ^ 2 * (⟪F.m₀.S0 x, x⟫ / 2))
  have e5 := abs_add_le (S1 + S2) (fsum (F.R p.1) x)
  have e6 := abs_add_le S1 S2
  have eV : Vs F s p = S1 + S2 + fsum (F.R p.1) x + Real.sqrt (1 - s) ^ 2 * (⟪F.m₀.S0 x, x⟫ / 2) := by
    show (F.m p.1).Ω (fsum (F.R p.1)) (θs s p.2) x = _
    simp only [Frozen.Core.Ω, F.lin.hM, F.lin.hnv, F.lin.hS0]
    rfl
  rw [eV]
  linarith

/-- `V(s)` is jointly integrable under `E|f(0)| < ∞`, `E‖∇²f(0)‖² < ∞`, `E‖∇f(0)‖⁴ < ∞` (no quadratic growth!). -/
lemma integrable_Vs_cubic [Nonempty ι] [Nonempty κ]
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K} (F : IIDFam Q FL FR Λ N)
    (hf0L : Integrable (fun ξ => FL.f ξ 0) PL) (hf0R : Integrable (fun ς => FR.f ς 0) PR)
    (hH0L : Integrable (fun ξ => ‖fderiv ℝ (FL.g ξ) 0‖ ^ 2) PL)
    (hH0R : Integrable (fun ς => ‖fderiv ℝ (FR.g ς) 0‖ ^ 2) PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (Vs F s) (PA ι κ PL PR N) := by
  have ⟨ξ₀⟩ : Nonempty ΞL := by
    by_contra h; rw [not_nonempty_iff] at h
    have : PL Set.univ = 1 := measure_univ; simp [Set.univ_eq_empty_iff.2 h] at this
  have ⟨ς₀⟩ : Nonempty ΞR := by
    by_contra h; rw [not_nonempty_iff] at h
    have : PR Set.univ = 1 := measure_univ; simp [Set.univ_eq_empty_iff.2 h] at this
  set A := (∑ c, (‖F.m₀.M c‖ + ‖F.m₀.nv c‖)) + ‖F.m₀.S0‖
  have hX := cont_XS F s
  set Y : W × (Fin (N + 1) → ℝ) → ℝ := fun p => 1 + ‖(F.m p.1).X (θs s p.2)‖ ^ 2
  have hYc : Continuous Y := continuous_const.add (hX.norm.pow 2)
  have hL2 : Integrable (fun ξ => g0sq FL ξ ^ 2) PL :=
    hg4L.congr (ae_of_all _ fun ξ => by simp only [g0sq]; ring)
  have hR2 : Integrable (fun ς => g0sq FR ς ^ 2) PR :=
    hg4R.congr (ae_of_all _ fun ς => by simp only [g0sq]; ring)
  obtain ⟨iZ, -⟩ := Zk_ann PL PR F 2 hL2 hR2 hs
  have hs0 := Q.s_pos
  have hX4 : Integrable (fun p : W × (Fin (N + 1) → ℝ) => ‖(F.m p.1).X (θs s p.2)‖ ^ 4) (PA ι κ PL PR N) := by
    refine (iZ.const_mul (Q.s ^ 4)).mono' (hX.norm.pow 4).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    have hZ : ‖(F.m p.1).X (θs s p.2)‖ ≤ Q.s * (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) := by
      rw [mul_add, mul_div_cancel₀ _ hs0.ne']; linarith [hs0]
    have hZ4 : ‖(F.m p.1).X (θs s p.2)‖ ^ 4 ≤ Q.s ^ 4 * (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ (2 * 2) := by
      rw [show 2 * 2 = 4 from rfl, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hZ 4
    exact hZ4
  have hY2 : MemLp Y 2 (PA ι κ PL PR N) := by
    refine (memLp_two_iff_integrable_sq hYc.aestronglyMeasurable).2 ?_
    refine ((hX4.const_mul 2).add (integrable_const (2 : ℝ))).mono' (hYc.pow 2).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    simp only [Y, Real.norm_eq_abs, Pi.add_apply]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (‖(F.m p.1).X (θs s p.2)‖ ^ 2 - 1)]
  have hAY : MemLp (fun p => A * Y p) 2 (PA ι κ PL PR N) := hY2.const_mul A
  have hgc : ∀ c, MemLp (fun p : W × (Fin (N + 1) → ℝ) => |p.2 c|) 2 (PA ι κ PL PR N) := fun c => by
    have h := ((memLp_coord_gauss c).norm).comp_measurePreserving
      (measurePreserving_snd (μ := PW ι κ PL PR) (ν := gaussPi (N + 1)))
    simpa [Function.comp_def, Real.norm_eq_abs] using h
  have i1 : Integrable (fun p : W × (Fin (N + 1) → ℝ) => 2 * ∑ c, |p.2 c| * (A * Y p)) (PA ι κ PL PR N) :=
    (integrable_finsetSum _ fun c _ => (hgc c).integrable_mul hAY).const_mul 2
  have i2 : Integrable (fun p : W × (Fin (N + 1) → ℝ) => A * Y p) (PA ι κ PL PR N) := hAY.integrable one_le_two
  have i3 : Integrable (fun p : W × (Fin (N + 1) → ℝ) =>
      (1 + Q.c₃) * ((nR + pR) + ‖(F.m p.1).X (θs s p.2)‖ ^ 4)) (PA ι κ PL PR N) :=
    ((integrable_const _).add hX4).const_mul _
  have hg2L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 2) PL :=
    ((memLp_two_iff_integrable_sq (continuous_g0sq FL).aestronglyMeasurable).2 (by
      simpa [g0sq, ← pow_mul] using hg4L)).integrable one_le_two
  have hg2R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 2) PR :=
    ((memLp_two_iff_integrable_sq (continuous_g0sq FR).aestronglyMeasurable).2 (by
      simpa [g0sq, ← pow_mul] using hg4R)).integrable one_le_two
  set hL : ΞL → ℝ := fun ξ => |FL.f ξ 0| + ‖FL.g ξ 0‖ ^ 2 / 2 + ‖fderiv ℝ (FL.g ξ) 0‖ ^ 2 / 2
  set hR : ΞR → ℝ := fun ς => |FR.f ς 0| + ‖FR.g ς 0‖ ^ 2 / 2 + ‖fderiv ℝ (FR.g ς) 0‖ ^ 2 / 2
  have ihL : Integrable hL PL := (hf0L.abs.add (hg2L.div_const 2)).add (hH0L.div_const 2)
  have ihR : Integrable hR PR := (hf0R.abs.add (hg2R.div_const 2)).add (hH0R.div_const 2)
  have mpL : ∀ i, MeasurePreserving (fun p : W × (Fin (N + 1) → ℝ) => p.1.1 i) (PA ι κ PL PR N) PL := fun i =>
    (measurePreserving_eval (fun _ : ι => PL) i).comp
      (measurePreserving_fst.comp (measurePreserving_fst (μ := PW ι κ PL PR) (ν := gaussPi (N + 1))))
  have mpR : ∀ j, MeasurePreserving (fun p : W × (Fin (N + 1) → ℝ) => p.1.2 j) (PA ι κ PL PR N) PR := fun j =>
    (measurePreserving_eval (fun _ : κ => PR) j).comp
      (measurePreserving_snd.comp (measurePreserving_fst (μ := PW ι κ PL PR) (ν := gaussPi (N + 1))))
  have i4 : Integrable (fun p : W × (Fin (N + 1) → ℝ) => (∑ i, hL (p.1.1 i)) + ∑ j, hR (p.1.2 j)) (PA ι κ PL PR N) :=
    (integrable_finsetSum _ fun i _ => ((mpL i).integrable_comp ihL.aestronglyMeasurable).2 ihL).add
      (integrable_finsetSum _ fun j _ => ((mpR j).integrable_comp ihR.aestronglyMeasurable).2 ihR)
  refine (((i1.add i2).add i3).add i4).mono' (F.continuous_value s).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs]
  exact abs_Vs_le_cubic F ξ₀ ς₀ hs p

/-- **`thm:main`, annealed value bound without any quadratic growth assumption on `f`**:
`|E V(1) − E V(0) − n c⋆| ≤ CVa`, under only `E|f(0)| < ∞`, `E‖∇²f(0)‖² < ∞`, `E‖∇f(0)‖⁴ < ∞`. -/
theorem value_ann_cubic [Nonempty K] [Nonempty ι] [Nonempty κ]
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K} (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hf0L : Integrable (fun ξ => FL.f ξ 0) PL) (hf0R : Integrable (fun ς => FR.f ς 0) PR)
    (hH0L : Integrable (fun ξ => ‖fderiv ℝ (FL.g ξ) 0‖ ^ 2) PL)
    (hH0R : Integrable (fun ς => ‖fderiv ℝ (FR.g ς) 0‖ ^ 2) PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR) :
    |∫ p, Vs F 1 p ∂(PA ι κ PL PR N) - ∫ p, Vs F 0 p ∂(PA ι κ PL PR N) - nR * cstar F.C₀| ≤ CVa PL PR F :=
  value_ann PL PR F fp hg4L hg4R
    (integrable_Vs_cubic PL PR F hf0L hf0R hH0L hH0R hg4L hg4R ⟨zero_le_one, le_rfl⟩)
    (integrable_Vs_cubic PL PR F hf0L hf0R hH0L hH0R hg4L hg4R ⟨le_rfl, zero_le_one⟩)

/-! ### 4. `memLp_ωL_cubic`, `joint_v0_fluct_cubic`, and `joint_value_fluct_cubic` -/

/-- `ωL F Sg ∈ L²(P)` under the cubic growth bound (derived from `‖∇³f‖ ≤ c₃`), with no quadratic growth assumption. -/
theorem memLp_ωL_cubic {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    [SecondCountableTopology Ξ] (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    {c₃ : ℝ} (hc₃ : 0 ≤ c₃)
    (hfb : ∀ ξ y, |F.f ξ y| ≤ |F.f ξ 0| + ‖F.g ξ 0‖ * ‖y‖ + ‖fderiv ℝ (F.g ξ) 0‖ * ‖y‖ ^ 2 + c₃ * ‖y‖ ^ 3)
    (hf0 : MemLp (fun ξ => F.f ξ 0) 2 P)
    (hH0 : Integrable (fun ξ => ‖fderiv ℝ (F.g ξ) 0‖ ^ 4) P)
    (hg8 : Integrable (fun ξ => ‖F.g ξ 0‖ ^ 8) P) :
    MemLp (ωL F Sg) 2 P := by
  have hμ := F.hμ
  set c := 2 / F.μ ^ 2
  have hc : 0 ≤ c := by positivity
  set C1 := (1 + c₃) + (1 / 2 + ‖F.S‖ / 2)
  have hC1 : 0 ≤ C1 := by positivity
  set C2 := 2 * c ^ 2 * C1
  have hC2 : 0 ≤ C2 := by positivity
  set H : Ξ → ℝ := fun ξ =>
    |F.f ξ 0| + ‖F.g ξ 0‖ ^ 2 / 2 + ‖fderiv ℝ (F.g ξ) 0‖ ^ 2 / 2 + C2 * ‖F.g ξ 0‖ ^ 4
  have hpt : ∀ ξ z, |F.omega ξ z| ≤ H ξ + (C1 + 1 / 2) + (C2 + 1 / 2) * ‖z‖ ^ 4 := fun ξ z => by
    have hs2 := sol_sq_le F ξ z
    have hs4 : ‖F.sol ξ z‖ ^ 4 ≤ 2 * c ^ 2 * (‖z‖ ^ 4 + ‖F.g ξ 0‖ ^ 4) := by
      have hsq := pow_le_pow_left₀ (sq_nonneg _) hs2 2
      have h2 : (‖z‖ ^ 2 + ‖F.g ξ 0‖ ^ 2) ^ 2 ≤ 2 * (‖z‖ ^ 4 + ‖F.g ξ 0‖ ^ 4) := by
        nlinarith [sq_nonneg (‖z‖ ^ 2 - ‖F.g ξ 0‖ ^ 2)]
      calc ‖F.sol ξ z‖ ^ 4 = (‖F.sol ξ z‖ ^ 2) ^ 2 := by ring
        _ ≤ (c * (‖z‖ ^ 2 + ‖F.g ξ 0‖ ^ 2)) ^ 2 := hsq
        _ = c ^ 2 * (‖z‖ ^ 2 + ‖F.g ξ 0‖ ^ 2) ^ 2 := by ring
        _ ≤ c ^ 2 * (2 * (‖z‖ ^ 4 + ‖F.g ξ 0‖ ^ 4)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg c)
        _ = _ := by ring
    have hfq : |F.f ξ (F.sol ξ z)| ≤
        (|F.f ξ 0| + ‖F.g ξ 0‖ ^ 2 / 2 + ‖fderiv ℝ (F.g ξ) 0‖ ^ 2 / 2) + (1 + c₃) * (1 + ‖F.sol ξ z‖ ^ 4) :=
      (hfb ξ (F.sol ξ z)).trans (abs_f_le_quartic hc₃ (norm_nonneg _))
    have e1 : |⟪z, F.sol ξ z⟫| ≤ (‖z‖ ^ 2 + ‖F.sol ξ z‖ ^ 2) / 2 := by
      have := abs_real_inner_le_norm z (F.sol ξ z)
      nlinarith [sq_nonneg (‖z‖ - ‖F.sol ξ z‖)]
    have e2 : |⟪F.S (F.sol ξ z), F.sol ξ z⟫ / 2| ≤ ‖F.S‖ / 2 * ‖F.sol ξ z‖ ^ 2 := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 := (abs_real_inner_le_norm (F.S (F.sol ξ z)) (F.sol ξ z)).trans
        (mul_le_mul_of_nonneg_right (F.S.le_opNorm _) (norm_nonneg _))
      nlinarith
    have hsq4 : ∀ t : ℝ, t ^ 2 ≤ 1 + t ^ 4 := fun t => by nlinarith [sq_nonneg (t ^ 2 - 1)]
    have hsol_le : (1 / 2 + ‖F.S‖ / 2) * ‖F.sol ξ z‖ ^ 2 ≤ (1 / 2 + ‖F.S‖ / 2) * (1 + ‖F.sol ξ z‖ ^ 4) :=
      mul_le_mul_of_nonneg_left (hsq4 _) (by positivity)
    have hsol4_mul := mul_le_mul_of_nonneg_left hs4 hC1
    have htri1 := abs_add_le (⟪z, F.sol ξ z⟫ + F.f ξ (F.sol ξ z)) (⟪F.S (F.sol ξ z), F.sol ξ z⟫ / 2)
    have htri2 := abs_add_le ⟪z, F.sol ξ z⟫ (F.f ξ (F.sol ξ z))
    have hz24 : ‖z‖ ^ 2 / 2 ≤ 1 / 2 + ‖z‖ ^ 4 / 2 := by nlinarith [sq_nonneg (‖z‖ ^ 2 - 1)]
    change |⟪z, F.sol ξ z⟫ + F.f ξ (F.sol ξ z) + ⟪F.S (F.sol ξ z), F.sol ξ z⟫ / 2| ≤ _
    simp only [H, C1, C2] at hsol4_mul ⊢
    linarith
  set ν := multivariateGaussian 0 Sg
  have hz4 : Integrable (fun z : EK => ‖z‖ ^ 4) ν := by
    have hm4 : MemLp (id : EK → EK) (4 : ENNReal) ν :=
      ProbabilityTheory.IsGaussian.memLp_id ν 4 (by norm_num)
    simpa [Real.rpow_natCast] using hm4.integrable_norm_rpow (by norm_num) (by norm_num)
  set Mz := (C1 + 1 / 2) + (C2 + 1 / 2) * ∫ z, ‖z‖ ^ 4 ∂ν
  have hω_le : ∀ ξ, |ωL F Sg ξ| ≤ H ξ + Mz := fun ξ => by
    unfold ωL Bridge.rE
    refine abs_integral_le_integral_abs.trans ?_
    have hi_rhs : Integrable (fun z : EK => H ξ + (C1 + 1 / 2) + (C2 + 1 / 2) * ‖z‖ ^ 4) ν :=
      (integrable_const _).add (hz4.const_mul _)
    have hi_lhs : Integrable (fun z : EK => |F.omega ξ z|) ν :=
      hi_rhs.mono' ((F.continuous_omega.comp (continuous_const.prodMk continuous_id)).abs.aestronglyMeasurable)
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_abs]; exact hpt ξ z)
    refine (integral_mono hi_lhs hi_rhs (hpt ξ)).trans ?_
    rw [integral_add (integrable_const _) (hz4.const_mul _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul, Mz]
    linarith
  have hH_meas : AEStronglyMeasurable H P := by
    have c1 : Continuous fun ξ => |F.f ξ 0| :=
      (F.hfcont.comp (continuous_id.prodMk continuous_const)).abs
    have c2 : Continuous fun ξ => ‖F.g ξ 0‖ ^ 2 / 2 :=
      ((F.hcont.comp (continuous_id.prodMk continuous_const)).norm.pow 2).div_const 2
    have c3 : Continuous fun ξ => ‖fderiv ℝ (F.g ξ) 0‖ ^ 2 / 2 :=
      ((F.hdcont.comp (continuous_id.prodMk continuous_const)).norm.pow 2).div_const 2
    have c4 : Continuous fun ξ => C2 * ‖F.g ξ 0‖ ^ 4 :=
      continuous_const.mul ((F.hcont.comp (continuous_id.prodMk continuous_const)).norm.pow 4)
    exact (((c1.add c2).add c3).add c4).aestronglyMeasurable
  have hH_memLp : MemLp H 2 P := by
    have m1 : MemLp (fun ξ => |F.f ξ 0|) 2 P := hf0.norm
    have m2 : MemLp (fun ξ => ‖F.g ξ 0‖ ^ 2 / 2) 2 P := by
      have h4 : Integrable (fun ξ => ‖F.g ξ 0‖ ^ 4) P := by
        refine ((integrable_const (1 : ℝ)).add hg8).mono'
          ((F.hcont.comp (continuous_id.prodMk continuous_const)).norm.pow 4).aestronglyMeasurable
          (ae_of_all _ fun ξ => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
        simp only [Pi.add_apply]
        have : ‖F.g ξ 0‖ ^ 8 = (‖F.g ξ 0‖ ^ 4) ^ 2 := by ring
        nlinarith [sq_nonneg (‖F.g ξ 0‖ ^ 4 - 1)]
      have hm : MemLp (fun ξ => ‖F.g ξ 0‖ ^ 2) 2 P :=
        (memLp_two_iff_integrable_sq
          ((F.hcont.comp (continuous_id.prodMk continuous_const)).norm.pow 2).aestronglyMeasurable).2
          (by simpa [← pow_mul] using h4)
      have heq : (fun ξ => ‖F.g ξ 0‖ ^ 2 / 2) = fun ξ => (2 : ℝ)⁻¹ * ‖F.g ξ 0‖ ^ 2 := by ext; ring
      rw [heq]; exact hm.const_mul (2 : ℝ)⁻¹
    have m3 : MemLp (fun ξ => ‖fderiv ℝ (F.g ξ) 0‖ ^ 2 / 2) 2 P := by
      have hm : MemLp (fun ξ => ‖fderiv ℝ (F.g ξ) 0‖ ^ 2) 2 P :=
        (memLp_two_iff_integrable_sq
          ((F.hdcont.comp (continuous_id.prodMk continuous_const)).norm.pow 2).aestronglyMeasurable).2
          (by simpa [← pow_mul] using hH0)
      have heq : (fun ξ => ‖fderiv ℝ (F.g ξ) 0‖ ^ 2 / 2) = fun ξ => (2 : ℝ)⁻¹ * ‖fderiv ℝ (F.g ξ) 0‖ ^ 2 := by ext; ring
      rw [heq]; exact hm.const_mul (2 : ℝ)⁻¹
    have m4 : MemLp (fun ξ => C2 * ‖F.g ξ 0‖ ^ 4) 2 P :=
      ((memLp_two_iff_integrable_sq ((F.hcont.comp (continuous_id.prodMk continuous_const)).norm.pow 4).aestronglyMeasurable).2
        (by simpa [← pow_mul] using hg8)).const_mul C2
    exact ((m1.add m2).add m3).add m4
  have hω_am : AEStronglyMeasurable (ωL F Sg) P :=
    F.continuous_omega.aestronglyMeasurable.integral_prod_right'
  have hdom : MemLp (fun ξ => H ξ + Mz) 2 P := hH_memLp.add (memLp_const Mz)
  exact hdom.mono' hω_am (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact hω_le ξ)

/-- **`thm:main`, `V(0)/n → v₀` with random row inputs, without any quadratic growth assumption on `f`**:
same non-asymptotic joint tail bound as `joint_v0_fluct`, with `hfbL`/`hfbR` derived from `IIDFam`. -/
theorem joint_v0_fluct_cubic [Nonempty K] [Nonempty ι] [Nonempty κ]
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K} (F : IIDFam Q FL FR Λ N)
    (hf0L : MemLp (fun ξ => FL.f ξ 0) 2 PL) (hf0R : MemLp (fun ς => FR.f ς 0) 2 PR)
    (hH0L : Integrable (fun ξ => ‖fderiv ℝ (FL.g ξ) 0‖ ^ 4) PL)
    (hH0R : Integrable (fun ς => ‖fderiv ℝ (FR.g ς) 0‖ ^ 4) PR)
    (hg8L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 8) PL) (hg8R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 8) PR)
    {cL cR d' t : ℝ} (hcL : 0 < cL) (hcR : 0 < cR) (hd' : 0 < d') (ht : 0 < t) :
    (PA ι κ PL PR N)
      {p | ((1 + Q.α⁻¹) * d' + t) / Q.s ≤
        |(F.m p.1).Ω (fsum (F.R p.1)) (θs 0 p.2) ((F.m p.1).X (θs 0 p.2)) / nR -
          v0 F.C₀ Q FL FR PL PR|} ≤
      ((ENNReal.ofReal ((∫ x, ‖FL.g x 0‖ ^ 2 ∂PL) / cL ^ 2) +
        ENNReal.ofReal ((∫ x, ‖FR.g x 0‖ ^ 2 ∂PR) / cR ^ 2)) +
        ENNReal.ofReal (variance (ωL FL F.C₀.QR) PL / d' ^ 2) +
        ENNReal.ofReal (Q.α * variance (ωL FR (Q.α • F.C₀.QL)) PR / d' ^ 2)) +
      ENNReal.ofReal (KV F.C₀ Q (Frozen.Model.M4 F.m₀.μ (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
        (trace F.C₀.QR + trace F.C₀.QL)) / t ^ 2) := by
  have ⟨ξ₀⟩ : Nonempty ΞL := by
    by_contra h; rw [not_nonempty_iff] at h
    have : PL Set.univ = 1 := measure_univ; simp [Set.univ_eq_empty_iff.2 h] at this
  have ⟨ς₀⟩ : Nonempty ΞR := by
    by_contra h; rw [not_nonempty_iff] at h
    have : PR Set.univ = 1 := measure_univ; simp [Set.univ_eq_empty_iff.2 h] at this
  have hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL := by
    refine ((integrable_const (1 : ℝ)).add hg8L).mono'
      ((FL.hcont.comp (continuous_id.prodMk continuous_const)).norm.pow 4).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    simp only [Pi.add_apply]
    have : ‖FL.g ξ 0‖ ^ 8 = (‖FL.g ξ 0‖ ^ 4) ^ 2 := by ring
    nlinarith [sq_nonneg (‖FL.g ξ 0‖ ^ 4 - 1)]
  have hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR := by
    refine ((integrable_const (1 : ℝ)).add hg8R).mono'
      ((FR.hcont.comp (continuous_id.prodMk continuous_const)).norm.pow 4).aestronglyMeasurable
      (ae_of_all _ fun ς => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    simp only [Pi.add_apply]
    have : ‖FR.g ς 0‖ ^ 8 = (‖FR.g ς 0‖ ^ 4) ^ 2 := by ring
    nlinarith [sq_nonneg (‖FR.g ς 0‖ ^ 4 - 1)]
  have hωL : MemLp (ωL FL F.C₀.QR) 2 PL :=
    memLp_ωL_cubic FL F.C₀.QR PL Q.hc₃ (abs_fL_le_cubic F ς₀) hf0L hH0L hg8L
  have hωR : MemLp (ωL FR (Q.α • F.C₀.QL)) 2 PR :=
    memLp_ωL_cubic FR (Q.α • F.C₀.QL) PR Q.hc₃ (abs_fR_le_cubic F ξ₀) hf0R hH0R hg8R
  have hc₀ : 0 ≤ Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α) := Real.sqrt_nonneg _
  have hcont := F.continuous_value 0
  have hA : MeasurableSet {p : W × (Fin (N + 1) → ℝ) | ((1 + Q.α⁻¹) * d' + t) / Q.s ≤
      |(F.m p.1).Ω (fsum (F.R p.1)) (θs 0 p.2) ((F.m p.1).X (θs 0 p.2)) / nR -
        v0 F.C₀ Q FL FR PL PR|} :=
    measurableSet_le measurable_const (((hcont.div_const _).sub continuous_const).abs).measurable
  set gL : (ι → ΞL) → Prop := fun ξ => ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 < cL ^ 2 * nR
  set gR : (κ → ΞR) → Prop := fun ς => ∑ j, ‖FR.g (ς j) 0‖ ^ 2 < cR ^ 2 * pR
  set qL : (ι → ΞL) → Prop := fun ξ =>
    |nR⁻¹ * ∑ i, ωL FL F.C₀.QR (ξ i) - ∫ x, ωL FL F.C₀.QR x ∂PL| ≤ d' * Q.s⁻¹
  set qR : (κ → ΞR) → Prop := fun ς =>
    |pR⁻¹ * ∑ j, ωL FR (Q.α • F.C₀.QL) (ς j) - ∫ x, ωL FR (Q.α • F.C₀.QL) x ∂PR| ≤ d' * Q.s⁻¹
  set G : Set W := {w | ((gL w.1 ∧ gR w.2) ∧ qL w.1) ∧ qR w.2}
  have hbad : (PW ι κ PL PR) Gᶜ ≤
      (ENNReal.ofReal ((∫ x, ‖FL.g x 0‖ ^ 2 ∂PL) / cL ^ 2) +
        ENNReal.ofReal ((∫ x, ‖FR.g x 0‖ ^ 2 ∂PR) / cR ^ 2)) +
      ENNReal.ofReal (variance (ωL FL F.C₀.QR) PL / d' ^ 2) +
      ENNReal.ofReal (Q.α * variance (ωL FR (Q.α • F.C₀.QL)) PR / d' ^ 2) := by
    have h1 : (PW ι κ PL PR) {w : W | gL w.1 ∧ gR w.2}ᶜ ≤
        ENNReal.ofReal ((∫ x, ‖FL.g x 0‖ ^ 2 ∂PL) / cL ^ 2) +
        ENNReal.ofReal ((∫ x, ‖FR.g x 0‖ ^ 2 ∂PR) / cR ^ 2) := by
      have hsub : {w : W | gL w.1 ∧ gR w.2}ᶜ ⊆ {w : W | ¬gL w.1} ∪ {w : W | ¬gR w.2} := by
        intro w hw; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or] at hw; exact hw
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
      · have : {w : W | ¬gL w.1} = {ξ | ¬gL ξ} ×ˢ Set.univ := by ext ⟨ξ, ς⟩; simp
        rw [this, PW, Measure.prod_prod, measure_univ, mul_one]
        exact grad_prob FL PL hg4L hcL
      · have : {w : W | ¬gR w.2} = Set.univ ×ˢ {ς | ¬gR ς} := by ext ⟨ξ, ς⟩; simp
        rw [this, PW, Measure.prod_prod, measure_univ, one_mul]
        exact grad_prob FR PR hg4R hcR
    have h2 : (PW ι κ PL PR) {w : W | (gL w.1 ∧ gR w.2) ∧ qL w.1}ᶜ ≤
        (ENNReal.ofReal ((∫ x, ‖FL.g x 0‖ ^ 2 ∂PL) / cL ^ 2) +
          ENNReal.ofReal ((∫ x, ‖FR.g x 0‖ ^ 2 ∂PR) / cR ^ 2)) +
        ENNReal.ofReal (variance (ωL FL F.C₀.QR) PL / d' ^ 2) :=
      (add_L_le _ _ _ qL).trans (add_le_add h1 (avg_prob_L Q PL hωL hd'))
    exact (add_R_le _ _ _ qR).trans (add_le_add h2 (avg_prob_R Q PR hωR hd'))
  refine (prod_le_of_sections (PW ι κ PL PR) (gaussPi (N + 1)) hA G fun w hw => ?_).trans
    (add_le_add hbad le_rfl)
  obtain ⟨⟨⟨hgL, hgR⟩, hqL⟩, hqR⟩ := hw
  have hqL' : |nR⁻¹ * ∑ i, ωL FL (F.C w).QR (w.1 i) - ∫ x, ωL FL (F.C w).QR x ∂PL| ≤ d' * Q.s⁻¹ := by
    rw [F.hQR w]; exact hqL
  have hqR' : |pR⁻¹ * ∑ j, ωL FR (Q.α • (F.C w).QL) (w.2 j) - ∫ x, ωL FR (Q.α • (F.C w).QL) x ∂PR| ≤
      d' * Q.s⁻¹ := by rw [F.hQL w]; exact hqR
  have hn := nR_pos Q
  have hs := Q.s_pos
  have hvbar := vbar_sub_v0 Q (F.RI w) hqL' hqR'
  rw [F.v0_eq w PL PR] at hvbar
  set γ := gaussPi (N + 1)
  set V0 : (Fin (N + 1) → ℝ) → ℝ := fun g => (F.m w).Ω (fsum (F.R w)) (θs 0 g) ((F.m w).X (θs 0 g))
  have hEV0 : ∫ g, V0 g ∂γ = nR * vbar (F.R w) := EV0_eq (F.R w) Q
  have hvar := var_V_le (F.H w) hc₀ (gf0_of_rows Q (F.RI w) hc₀ (hg0_of (Q := Q) hgL hgR))
    (hasFDerivAt_fsum (F.R w)) (pg_fsum (F.R w)) ⟨le_rfl, zero_le_one⟩
  rw [F.KV_eq w, F.M4_eq w] at hvar
  set K0 := KV F.C₀ Q (Frozen.Model.M4 F.m₀.μ (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
    (trace F.C₀.QR + trace F.C₀.QL))
  have hsub : {g | ((1 + Q.α⁻¹) * d' + t) / Q.s ≤ |V0 g / nR - v0 F.C₀ Q FL FR PL PR|} ⊆
      {g | t / Q.s ≤ |V0 g / nR - vbar (F.R w)|} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have htri : |V0 g / nR - v0 F.C₀ Q FL FR PL PR| ≤
        |V0 g / nR - vbar (F.R w)| + |vbar (F.R w) - v0 F.C₀ Q FL FR PL PR| := by
      simpa using abs_sub_le (V0 g / nR) (vbar (F.R w)) (v0 F.C₀ Q FL FR PL PR)
    have hdiv : ((1 + Q.α⁻¹) * d' + t) / Q.s = (1 + Q.α⁻¹) * (d' * Q.s⁻¹) + t / Q.s := by
      field_simp
    linarith
  refine (measure_mono hsub).trans ?_
  have hV0c : Continuous V0 :=
    ((F.m w).contDiff_FV (Real.sqrt 0) (Real.sqrt (1 - 0)) (hasFDerivAt_fsum (F.R w))).continuous
  have hV0i : Integrable V0 γ :=
    ((F.m w).pg_FV (Real.sqrt 0) (Real.sqrt (1 - 0)) (pg_fsum (F.R w))).integrable hV0c.aestronglyMeasurable
  have hV0i2 : Integrable (fun g => V0 g ^ 2) γ :=
    (((F.m w).pg_FV (Real.sqrt 0) (Real.sqrt (1 - 0)) (pg_fsum (F.R w))).pow 2).integrable
      (hV0c.pow 2).aestronglyMeasurable
  have hsub2 : {g | t / Q.s ≤ |V0 g / nR - vbar (F.R w)|} ⊆
      {g | (t / Q.s) ^ 2 ≤ (V0 g / nR - vbar (F.R w)) ^ 2} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [← sq_abs (V0 g / nR - vbar (F.R w))]
    exact pow_le_pow_left₀ (by positivity) hg 2
  refine (measure_mono hsub2).trans ?_
  have hsqi : Integrable (fun g => (V0 g / nR - vbar (F.R w)) ^ 2) γ := by
    have e : (fun g => (V0 g / nR - vbar (F.R w)) ^ 2) =
        fun g => (V0 g ^ 2 / nR ^ 2 - (2 * vbar (F.R w) / nR) * V0 g) + vbar (F.R w) ^ 2 := by
      funext g; ring
    rw [e]
    exact ((hV0i2.div_const _).sub (hV0i.const_mul _)).add (integrable_const _)
  have hint_sq : ∫ g, (V0 g / nR - vbar (F.R w)) ^ 2 ∂γ ≤ K0 / nR := by
    have e : (fun g => (V0 g / nR - vbar (F.R w)) ^ 2) =
        fun g => ((V0 g ^ 2 - (2 * (nR * vbar (F.R w))) * V0 g) + (nR * vbar (F.R w)) ^ 2) / nR ^ 2 := by
      funext g; field_simp; ring
    have ha : Integrable (fun g => V0 g ^ 2 - (2 * (nR * vbar (F.R w))) * V0 g) γ :=
      hV0i2.sub (hV0i.const_mul _)
    rw [e, integral_div, integral_add ha (integrable_const _),
      integral_sub hV0i2 (hV0i.const_mul _), integral_const_mul, integral_const, probReal_univ,
      one_smul, ← hEV0]
    have hnum : ∫ g, V0 g ^ 2 ∂γ - (2 * ∫ g, V0 g ∂γ) * ∫ g, V0 g ∂γ + (∫ g, V0 g ∂γ) ^ 2 =
        ∫ g, V0 g ^ 2 ∂γ - (∫ g, V0 g ∂γ) ^ 2 := by ring
    rw [hnum]
    calc (∫ g, V0 g ^ 2 ∂γ - (∫ g, V0 g ∂γ) ^ 2) / nR ^ 2
        ≤ (K0 * nR) / nR ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ = K0 / nR := by field_simp
  have hcheb := mul_meas_ge_le_integral_of_nonneg (μ := γ) (ae_of_all _ fun g => sq_nonneg _)
    hsqi ((t / Q.s) ^ 2)
  have ht2 : (0 : ℝ) < (t / Q.s) ^ 2 := by positivity
  have hle_real : γ.real {g | (t / Q.s) ^ 2 ≤ (V0 g / nR - vbar (F.R w)) ^ 2} ≤ K0 / t ^ 2 := by
    have h1 : (t / Q.s) ^ 2 * γ.real {g | (t / Q.s) ^ 2 ≤ (V0 g / nR - vbar (F.R w)) ^ 2} ≤ K0 / nR :=
      hcheb.trans hint_sq
    have h2 : γ.real {g | (t / Q.s) ^ 2 ≤ (V0 g / nR - vbar (F.R w)) ^ 2} ≤ (K0 / nR) / (t / Q.s) ^ 2 :=
      (le_div_iff₀' ht2).2 h1
    refine h2.trans (le_of_eq ?_)
    rw [div_pow, show Q.s ^ 2 = nR from Real.sq_sqrt hn.le]
    field_simp
  rw [← ENNReal.ofReal_toReal (measure_ne_top γ _)]
  exact ENNReal.ofReal_le_ofReal hle_real

/-- **`thm:main` (value fluctuation), joint over the row inputs and Gaussian variables, without any quadratic
growth assumption on `f`**: same non-asymptotic tail bound as `joint_value_fluct`, with `hfbL`/`hfbR` derived
from `IIDFam`. -/
theorem joint_value_fluct_cubic [Nonempty K] [Nonempty ι] [Nonempty κ]
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K} (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hf0L : MemLp (fun ξ => FL.f ξ 0) 2 PL) (hf0R : MemLp (fun ς => FR.f ς 0) 2 PR)
    (hH0L : Integrable (fun ξ => ‖fderiv ℝ (FL.g ξ) 0‖ ^ 4) PL)
    (hH0R : Integrable (fun ς => ‖fderiv ℝ (FR.g ς) 0‖ ^ 4) PR)
    (hg8L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 8) PL) (hg8R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 8) PR)
    {d cL cR d' : ℝ} (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR) (hd' : 0 < d') {t : ℝ} (ht : 0 < t) :
    (PA ι κ PL PR N)
      {p | (CvE F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
          ((1 + d) * Real.exp (Kbc F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)))) / Q.s +
            (1 + Q.α⁻¹) * d' + t) / Q.s ≤
        |(F.m p.1).Ω (fsum (F.R p.1)) (θs 1 p.2) ((F.m p.1).X (θs 1 p.2)) / nR -
          (v0 F.C₀ Q FL FR PL PR + cstar F.C₀)|} ≤
      ((err0 F PL PR d cL cR + ENNReal.ofReal (variance (ωL FL F.C₀.QR) PL / d' ^ 2)) +
        ENNReal.ofReal (Q.α * variance (ωL FR (Q.α • F.C₀.QL)) PR / d' ^ 2)) +
      ENNReal.ofReal (KV F.C₀ Q (Frozen.Model.M4 F.m₀.μ (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
        (trace F.C₀.QR + trace F.C₀.QL)) / t ^ 2) := by
  have ⟨ξ₀⟩ : Nonempty ΞL := by
    by_contra h; rw [not_nonempty_iff] at h
    have : PL Set.univ = 1 := measure_univ; simp [Set.univ_eq_empty_iff.2 h] at this
  have ⟨ς₀⟩ : Nonempty ΞR := by
    by_contra h; rw [not_nonempty_iff] at h
    have : PR Set.univ = 1 := measure_univ; simp [Set.univ_eq_empty_iff.2 h] at this
  have hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL := by
    refine ((integrable_const (1 : ℝ)).add hg8L).mono'
      ((FL.hcont.comp (continuous_id.prodMk continuous_const)).norm.pow 4).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    simp only [Pi.add_apply]
    have : ‖FL.g ξ 0‖ ^ 8 = (‖FL.g ξ 0‖ ^ 4) ^ 2 := by ring
    nlinarith [sq_nonneg (‖FL.g ξ 0‖ ^ 4 - 1)]
  have hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR := by
    refine ((integrable_const (1 : ℝ)).add hg8R).mono'
      ((FR.hcont.comp (continuous_id.prodMk continuous_const)).norm.pow 4).aestronglyMeasurable
      (ae_of_all _ fun ς => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    simp only [Pi.add_apply]
    have : ‖FR.g ς 0‖ ^ 8 = (‖FR.g ς 0‖ ^ 4) ^ 2 := by ring
    nlinarith [sq_nonneg (‖FR.g ς 0‖ ^ 4 - 1)]
  have hωL : MemLp (ωL FL F.C₀.QR) 2 PL :=
    memLp_ωL_cubic FL F.C₀.QR PL Q.hc₃ (abs_fL_le_cubic F ς₀) hf0L hH0L hg8L
  have hωR : MemLp (ωL FR (Q.α • F.C₀.QL)) 2 PR :=
    memLp_ωL_cubic FR (Q.α • F.C₀.QL) PR Q.hc₃ (abs_fR_le_cubic F ξ₀) hf0R hH0R hg8R
  have hc₀ : 0 ≤ Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α) := Real.sqrt_nonneg _
  have hcont := F.continuous_value 1
  have hA : MeasurableSet {p : W × (Fin (N + 1) → ℝ) | (CvE F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
          ((1 + d) * Real.exp (Kbc F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)))) / Q.s +
            (1 + Q.α⁻¹) * d' + t) / Q.s ≤
        |(F.m p.1).Ω (fsum (F.R p.1)) (θs 1 p.2) ((F.m p.1).X (θs 1 p.2)) / nR -
          (v0 F.C₀ Q FL FR PL PR + cstar F.C₀)|} :=
    measurableSet_le measurable_const (((hcont.div_const _).sub continuous_const).abs).measurable
  set qL : (ι → ΞL) → Prop := fun ξ =>
    |nR⁻¹ * ∑ i, ωL FL F.C₀.QR (ξ i) - ∫ x, ωL FL F.C₀.QR x ∂PL| ≤ d' * Q.s⁻¹
  set qR : (κ → ΞR) → Prop := fun ς =>
    |pR⁻¹ * ∑ j, ωL FR (Q.α • F.C₀.QL) (ς j) - ∫ x, ωL FR (Q.α • F.C₀.QL) x ∂PR| ≤ d' * Q.s⁻¹
  refine (prod_le_of_sections _ _ hA {w | w ∈ {w | w ∈ good0 F PL PR d cL cR ∧ qL w.1} ∧ qR w.2}
    fun w hw => ?_).trans (add_le_add ((add_R_le _ _ _ qR).trans (add_le_add
      ((add_L_le _ _ _ qL).trans (add_le_add (bad_first F PL PR hg4L hg4R hd hcL hcR)
        (avg_prob_L Q PL hωL hd')))
      (avg_prob_R Q PR hωR hd'))) le_rfl)
  obtain ⟨⟨⟨⟨hL, hgL⟩, hR, hgR⟩, hqL⟩, hqR⟩ := hw
  have hqL' : |nR⁻¹ * ∑ i, ωL FL (F.C w).QR (w.1 i) - ∫ x, ωL FL (F.C w).QR x ∂PL| ≤ d' * Q.s⁻¹ := by
    rw [F.hQR w]; exact hqL
  have hqR' : |pR⁻¹ * ∑ j, ωL FR (Q.α • (F.C w).QL) (w.2 j) - ∫ x, ωL FR (Q.α • (F.C w).QL) x ∂PR| ≤
      d' * Q.s⁻¹ := by rw [F.hQL w]; exact hqR
  have h := iid_value_fluct (F.H w) (F.RI w) (F.popFP w fp) hc₀ (hg0_of (Q := Q) hgL hgR) hd.le
    (goodL_of w hL) (goodR_of w hR) hqL' hqR' ht
  rw [F.CvE_eq, F.Kbc_eq, F.v0_eq, F.cstar_eq, F.KV_eq, F.M4_eq] at h
  exact h

end FrozenCGMT.General
