/-
**`cor:obs-smooth` in the paper's form, mean** (expectations over the row inputs, `X` and `ψ`, every `s ∈ [0,1]`):

if `‖∇ζ(x; w)‖ ≤ C_ζ n^{-1/2} V^q` and `‖∇²ζ(x; w)‖ ≤ C_ζ n⁻¹ V^q`, where `V = 1 + ‖x‖/√n + ‖w‖/√n`, and `ζ(0; ·)` is
integrable, then `|E ζ(x_s) − E ζ(x_0)| ≤ C/√n` (`obs_smooth_ann`). Here `‖w‖² = Σ a_L(ξ_i) + Σ a_R(ς_j)` for any
functions `a_L, a_R ≥ 0` whose moments are finite (`‖ξ‖²` in the paper).

Also here: the part of the variance that comes from the Gaussian variables, `Var_g ζ(x_s)` at fixed `w` (`var_g`; averaged over `w` in `VarW`, `evar_g_ann`).
-/
import FrozenCGMT.Annealed.Obs

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts fro)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Annealed

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "W" => (ι → ΞL) × (κ → ΞR)
local notation "θs" => Frozen.Core.thS

/-- The size functions of the row inputs (`‖ξ‖²` in the paper) and all the moments that are used. They are finite for
Gaussian row inputs, `a = ‖ξ‖²` and `g(·, 0)` of polynomial growth. -/
structure RowMom (FL : RowSide ΞL K) (FR : RowSide ΞR K) (PL : Measure ΞL) (PR : Measure ΞR)
    (aL : ΞL → ℝ) (aR : ΞR → ℝ) : Prop where
  cL : Continuous aL
  cR : Continuous aR
  posL : ∀ ξ, 0 ≤ aL ξ
  posR : ∀ ς, 0 ≤ aR ς
  iL : ∀ k : ℕ, Integrable (fun ξ => aL ξ ^ k) PL
  iR : ∀ k : ℕ, Integrable (fun ς => aR ς ^ k) PR
  gL : ∀ k : ℕ, Integrable (fun ξ => g0sq FL ξ ^ k) PL
  gR : ∀ k : ℕ, Integrable (fun ς => g0sq FR ς ^ k) PR

section RM

variable {PL : Measure ΞL} {PR : Measure ΞR} {aL : ΞL → ℝ} {aR : ΞR → ℝ}

lemma RowMom.g4L (h : RowMom FL FR PL PR aL aR) : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL := by
  refine (h.gL 2).congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [g0sq]; ring

lemma RowMom.g4R (h : RowMom FL FR PL PR aL aR) : Integrable (fun ξ => ‖FR.g ξ 0‖ ^ 4) PR := by
  refine (h.gR 2).congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [g0sq]; ring

end RM

/-- `V = 1 + ‖x‖/√n + ‖w‖/√n`. -/
noncomputable def Vw (Q : Consts ι κ) (aL : ΞL → ℝ) (aR : ΞR → ℝ) (w : (ι → ΞL) × (κ → ΞR))
    (z : EuclideanSpace ℝ ((ι ⊕ κ) × K)) : ℝ := 1 + ‖z‖ / Q.s + Real.sqrt (RS aL aR w)

lemma one_le_Vw (aL : ΞL → ℝ) (aR : ΞR → ℝ) (w : W) (z : Sp) : 1 ≤ Vw Q aL aR w z := by
  have := div_nonneg (norm_nonneg z) Q.s_pos.le
  have := Real.sqrt_nonneg (RS aL aR w)
  unfold Vw; linarith

/-- The normalisation of `cor:obs-smooth`. -/
structure ObsNormA (o : (ι → ΞL) × (κ → ΞR) → Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K)))
    (Q : Consts ι κ) (aL : ΞL → ℝ) (aR : ΞR → ℝ) (cζ : ℝ) (q : ℕ) : Prop where
  hg : ∀ w z, ‖(o w).gΦ z‖ ≤ cζ * Q.s⁻¹ * Vw Q aL aR w z ^ q
  hH : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ cζ * (Fintype.card ι : ℝ)⁻¹ * Vw Q aL aR w z ^ q

lemma cont_RS {aL : ΞL → ℝ} {aR : ΞR → ℝ} (hL : Continuous aL) (hR : Continuous aR) :
    Continuous fun w : W => RS aL aR w := by
  unfold RS
  exact continuous_const.mul ((continuous_finsetSum _ fun i _ => hL.comp ((continuous_apply i).comp continuous_fst)).add
    (continuous_finsetSum _ fun j _ => hR.comp ((continuous_apply j).comp continuous_snd)))

lemma cont_VS (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ} (hL : Continuous aL) (hR : Continuous aR)
    (s : ℝ) : Continuous fun p : W × (Fin (N + 1) → ℝ) => Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) := by
  unfold Vw
  exact (continuous_const.add ((cont_XS F s).norm.div_const _)).add
    (((cont_RS hL hR).comp continuous_fst).sqrt)

variable (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

/-- The moment constant of `V`. -/
noncomputable def MV (F : IIDFam Q FL FR Λ N) (aL : ΞL → ℝ) (aR : ΞR → ℝ) (k : ℕ) : ℝ :=
  2 ^ (2 * k) * (MZ PL PR F k + RSk PL PR Q.α aL aR k)

/-- `E V^{2k} ≤ C_k`, uniformly in `n` and `s`. -/
theorem V_ann (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR) (k : ℕ)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun p : W × (Fin (N + 1) → ℝ) => Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) ^ (2 * k))
        (PA ι κ PL PR N) ∧
      ∫ p, Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) ^ (2 * k) ∂(PA ι κ PL PR N) ≤ MV PL PR F aL aR k := by
  have hs0 := Q.s_pos
  obtain ⟨i1, e1⟩ := Zk_ann PL PR F k (h.gL k) (h.gR k) hs
  obtain ⟨i2, e2⟩ := RS_moment (ι := ι) (κ := κ) PL PR Q h.posL h.posR h.cL.aestronglyMeasurable
    h.cR.aestronglyMeasurable k (h.iL k) (h.iR k)
  have i2' : Integrable (fun p : W × (Fin (N + 1) → ℝ) => RS aL aR p.1 ^ k) (PA ι κ PL PR N) := i2.comp_fst _
  have e2' : ∫ p : W × (Fin (N + 1) → ℝ), RS aL aR p.1 ^ k ∂(PA ι κ PL PR N) ≤ RSk PL PR Q.α aL aR k := by
    rw [integral_fun_fst (f := fun w : W => RS aL aR w ^ k)]
    simpa using e2
  have hb : Integrable (fun p : W × (Fin (N + 1) → ℝ) => 2 ^ (2 * k) *
      ((1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ (2 * k) + RS aL aR p.1 ^ k)) (PA ι κ PL PR N) :=
    (i1.add i2').const_mul _
  have hpt : ∀ p : W × (Fin (N + 1) → ℝ), Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) ^ (2 * k) ≤
      2 ^ (2 * k) * ((1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ (2 * k) + RS aL aR p.1 ^ k) := fun p => by
    refine (add_pow_even_le (by positivity) (Real.sqrt_nonneg _) (2 * k)).trans (le_of_eq ?_)
    rw [pow_mul (Real.sqrt _), Real.sq_sqrt (RS_nonneg h.posL h.posR _)]
  have hi : Integrable (fun p : W × (Fin (N + 1) → ℝ) => Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) ^ (2 * k))
      (PA ι κ PL PR N) :=
    hb.mono' ((cont_VS F h.cL h.cR s).pow _).aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
      have := zero_le_one.trans (one_le_Vw (Q := Q) aL aR p.1 ((F.m p.1).X (θs s p.2)))
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg this _)]; exact hpt p)
  refine ⟨hi, (integral_mono hi hb hpt).trans ?_⟩
  rw [integral_const_mul, integral_add i1 i2']
  exact mul_le_mul_of_nonneg_left (add_le_add e1 e2') (by positivity)

/-- Integrability of `ζ(x_s; w)`. -/
theorem int_Φ_ann (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    {o : W → Frozen.Obs Sp} (ho : MeasObs o) {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ} (hN : ObsNormA o Q aL aR cζ q)
    (h0 : Integrable (fun w => (o w).Φ 0) (PW ι κ PL PR)) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ ((F.m p.1).X (θs s p.2))) (PA ι κ PL PR N) := by
  have hs0 := Q.s_pos
  have h0' : Integrable (fun p : W × (Fin (N + 1) → ℝ) => ‖(o p.1).Φ 0‖) (PA ι κ PL PR N) :=
    (h0.comp_fst _).norm
  have hb := h0'.add ((V_ann PL PR F h (q + 1) hs).1.const_mul cζ)
  refine hb.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · have sec : Measurable fun p : W × (Fin (N + 1) → ℝ) => (s, p) := measurable_prodMk_left
    exact ((meas_ΦJ ho F).comp sec).aestronglyMeasurable
  · show ‖(o p.1).Φ ((F.m p.1).X (θs s p.2))‖ ≤ ‖(o p.1).Φ 0‖ +
      cζ * Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) ^ (2 * (q + 1))
    set x := (F.m p.1).X (θs s p.2)
    set V := Vw Q aL aR p.1 x with hV
    have hV1 : 1 ≤ V := one_le_Vw aL aR p.1 x
    have hV0 : 0 ≤ V := zero_le_one.trans hV1
    have hC : 0 ≤ cζ * Q.s⁻¹ * V ^ q := by positivity
    have hball : ∀ z ∈ Metric.closedBall (0:Sp) ‖x‖, ‖innerSL ℝ ((o p.1).gΦ z)‖ ≤ cζ * Q.s⁻¹ * V ^ q := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      rw [innerSL_apply_norm]
      refine (hN.hg p.1 z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (zero_le_one.trans (one_le_Vw aL aR p.1 z)) ?_ q) (by positivity))
      have := div_le_div_of_nonneg_right hz hs0.le
      simp only [hV, Vw]; linarith
    have hmv := (convex_closedBall (0:Sp) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => ((o p.1).hΦ z).hasFDerivWithinAt) hball (Metric.mem_closedBall_self (norm_nonneg x))
      (by simp : x ∈ Metric.closedBall (0:Sp) ‖x‖)
    rw [sub_zero] at hmv
    have hxV : Q.s⁻¹ * ‖x‖ ≤ V := by
      have := Real.sqrt_nonneg (RS aL aR p.1)
      rw [inv_mul_eq_div]; simp only [hV, Vw]; linarith
    have hfin : cζ * Q.s⁻¹ * V ^ q * ‖x‖ ≤ cζ * V ^ (2 * (q + 1)) := by
      calc cζ * Q.s⁻¹ * V ^ q * ‖x‖ = cζ * (V ^ q * (Q.s⁻¹ * ‖x‖)) := by ring
        _ ≤ cζ * (V ^ q * V) := by gcongr
        _ = cζ * V ^ (q + 1) := by ring
        _ ≤ cζ * V ^ (2 * (q + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV1 (by omega)) hcζ
    have e : (o p.1).Φ x = (o p.1).Φ 0 + ((o p.1).Φ x - (o p.1).Φ 0) := by ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hmv.trans hfin))

/-- The constant of `obs_smooth_ann`. -/
noncomputable def KSA (F : IIDFam Q FL FR Λ N) (aL : ΞL → ℝ) (aR : ΞR → ℝ) (cζ : ℝ) (q : ℕ) : ℝ :=
  cObsA PL PR F * (cζ * (Real.sqrt (Real.sqrt (MV PL PR F aL aR (2 * q))) + Real.sqrt (MV PL PR F aL aR q)))

/-- **`cor:obs-smooth`, mean**, in the paper's form: `sup_s |E ζ(x_s) − E ζ(x_0)| ≤ C/√n`, with expectations over the
row inputs, `X` and `ψ`. -/
theorem obs_smooth_ann [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR) {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    {o : W → Frozen.Obs Sp} (ho : MeasObs o) {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ} (hN : ObsNormA o Q aL aR cζ q)
    (h0 : Integrable (fun w => (o w).Φ 0) (PW ι κ PL PR)) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |∫ p, (o p.1).Φ ((F.m p.1).X (θs s p.2)) ∂(PA ι κ PL PR N) -
        ∫ p, (o p.1).Φ ((F.m p.1).X (θs 0 p.2)) ∂(PA ι κ PL PR N)| ≤ KSA PL PR F aL aR cζ q / Q.s := by
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  set m1 := MV PL PR F aL aR (2 * q) with hm1
  set m2 := MV PL PR F aL aR q with hm2
  have pos : ∀ k, 0 ≤ MV PL PR F aL aR k := fun k =>
    (integral_nonneg fun p => by rw [pow_mul]; positivity).trans (V_ann PL PR F h k ⟨le_rfl, zero_le_one⟩).2
  have m1n : 0 ≤ m1 := pos _
  have m2n : 0 ≤ m2 := pos _
  have V0 : ∀ (s : ℝ) (p : W × (Fin (N + 1) → ℝ)), 0 ≤ Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) := fun s p =>
    zero_le_one.trans (one_le_Vw aL aR _ _)
  have b4 : ∀ (t : ℝ) (p : W × (Fin (N + 1) → ℝ)), ‖(o p.1).gΦ ((F.m p.1).X (θs t p.2))‖ ^ 4 ≤
      (cζ * Q.s⁻¹) ^ 4 * Vw Q aL aR p.1 ((F.m p.1).X (θs t p.2)) ^ (2 * (2 * q)) := fun t p => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hN.hg _ _) 4).trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul]; congr 2; ring
  have b2 : ∀ (t : ℝ) (p : W × (Fin (N + 1) → ℝ)), ‖fderiv ℝ (o p.1).gΦ ((F.m p.1).X (θs t p.2))‖ ^ 2 ≤
      (cζ * nR⁻¹) ^ 2 * Vw Q aL aR p.1 ((F.m p.1).X (θs t p.2)) ^ (2 * q) := fun t p => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hN.hH _ _) 2).trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul]; congr 2; ring
  have i4 : ∀ t ∈ Set.Ioo (0:ℝ) 1, Integrable (fun p : W × (Fin (N + 1) → ℝ) =>
      ‖(o p.1).gΦ ((F.m p.1).X (θs t p.2))‖ ^ 4) (PA ι κ PL PR N) := fun t ht => by
    have sec : Measurable fun p : W × (Fin (N + 1) → ℝ) => (t, p) := measurable_prodMk_left
    refine ((V_ann PL PR F h (2 * q) (Set.Ioo_subset_Icc_self ht)).1.const_mul ((cζ * Q.s⁻¹) ^ 4)).mono'
      (((meas_gg ho F).comp sec).pow_const 4).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact b4 t p
  have i2 : ∀ t ∈ Set.Ioo (0:ℝ) 1, Integrable (fun p : W × (Fin (N + 1) → ℝ) =>
      ‖fderiv ℝ (o p.1).gΦ ((F.m p.1).X (θs t p.2))‖ ^ 2) (PA ι κ PL PR N) := fun t ht => by
    have sec : Measurable fun p : W × (Fin (N + 1) → ℝ) => (t, p) := measurable_prodMk_left
    refine ((V_ann PL PR F h q (Set.Ioo_subset_Icc_self ht)).1.const_mul ((cζ * nR⁻¹) ^ 2)).mono'
      (((meas_hh ho F).comp sec).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact b2 t p
  have hmain := obs_ann PL PR F fp h.g4L h.g4R ho (M₁ := cζ * Q.s⁻¹ * Real.sqrt (Real.sqrt m1))
    (M₂ := cζ * nR⁻¹ * Real.sqrt m2) (by positivity) (by positivity)
    (fun t ht => int_Φ_ann PL PR F h ho hcζ hN h0 ht) i4
    (fun t ht => by
      obtain ⟨iV, eV⟩ := V_ann PL PR F h (2 * q) (Set.Ioo_subset_Icc_self ht)
      have e4 : (cζ * Q.s⁻¹ * Real.sqrt (Real.sqrt m1)) ^ 4 = (cζ * Q.s⁻¹) ^ 4 * m1 := by
        rw [mul_pow, show Real.sqrt (Real.sqrt m1) ^ 4 = ((Real.sqrt (Real.sqrt m1)) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt m1n]
      rw [e4]
      refine (integral_mono (i4 t ht) (iV.const_mul _) (b4 t)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left eV (by positivity))
    i2
    (fun t ht => by
      obtain ⟨iV, eV⟩ := V_ann PL PR F h q (Set.Ioo_subset_Icc_self ht)
      rw [mul_pow, Real.sq_sqrt m2n]
      refine (integral_mono (i2 t ht) (iV.const_mul _) (b2 t)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left eV (by positivity)) hs
  refine hmain.trans (le_of_eq ?_)
  unfold KSA
  rw [← hm1, ← hm2, ← Q.s_sq]
  field_simp

/-! ### The variance over the Gaussian variables -/

/-- `‖U‖ ≤ C_ζ n^{-1/2} V^q/μ`, for `U = H⁻¹∇ζ`. -/
lemma norm_U_V (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ} {o : W → Frozen.Obs Sp} {cζ : ℝ} {q : ℕ}
    (hN : ObsNormA o Q aL aR cζ q) (w : W) (θ : Frozen.Par N) :
    ‖(F.m w).U (o w) θ‖ ≤ cζ * Q.s⁻¹ * Vw Q aL aR w ((F.m w).X θ) ^ q * Q.μ⁻¹ := by
  refine ((F.m w).norm_U_le (o w) θ).trans ?_
  rw [← (F.H w).hμ, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hN.hg _ _) (inv_nonneg.2 Q.hμ.le)

/-- The constant of `var_g`. -/
noncomputable def KVg (F : IIDFam Q FL FR Λ N) (cζ : ℝ) : ℝ := (2 * Q.α + G0 F.C₀) * (cζ * Q.μ⁻¹) ^ 2

/-- The conditional variance, for every row input. -/
theorem var_g (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ} {o : W → Frozen.Obs Sp} {cζ : ℝ}
    (hcζ : 0 ≤ cζ) {q : ℕ} (hN : ObsNormA o Q aL aR cζ q) (w : W) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hi : Integrable (fun g => Vw Q aL aR w ((F.m w).X (θs s g)) ^ (2 * (q + 1))) (gaussPi (N + 1))) :
    ∫ g, (o w).Φ ((F.m w).X (θs s g)) ^ 2 ∂(gaussPi (N + 1)) -
        (∫ g, (o w).Φ ((F.m w).X (θs s g)) ∂(gaussPi (N + 1))) ^ 2 ≤
      KVg F cζ / nR * ∫ g, Vw Q aL aR w ((F.m w).X (θs s g)) ^ (2 * (q + 1)) ∂(gaussPi (N + 1)) := by
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have hμ := Q.hμ
  have hα := Q.hα
  have hG := G0_nonneg F.C₀
  have eG : G0 (F.C w) = G0 F.C₀ := by simp only [G0, F.hQL w, F.hQR w]
  obtain ⟨h1, h2⟩ := sqrt_s_le hs
  refine ((F.m w).var_Φ (o w) (Real.sqrt s) (Real.sqrt (1 - s))).trans ?_
  have hint : ∀ c, Integrable (fun g => (F.m w).FΦd (o w) (Real.sqrt s) (Real.sqrt (1 - s)) c g ^ 2)
      (gaussPi (N + 1)) := fun c =>
    (((F.m w).pg_FΦd (o w) _ _ c).pow 2).integrable
      ((((F.m w).contDiff_FΦd (o w) _ _ c).continuous.pow 2).aestronglyMeasurable)
  rw [← integral_finsetSum _ fun c _ => hint c, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun c _ => hint c) (hi.const_mul _) fun g => ?_
  simp_rw [(F.m w).FΦd_eq (o w), neg_sq]
  set θ := Frozen.Core.th (Real.sqrt s) (Real.sqrt (1 - s)) g
  show _ ≤ KVg F cζ / nR * Vw Q aL aR w ((F.m w).X θ) ^ (2 * (q + 1))
  set V := Vw Q aL aR w ((F.m w).X θ) with hVd
  have hV1 : 1 ≤ V := one_le_Vw aL aR w _
  have hV0 : 0 ≤ V := zero_le_one.trans hV1
  refine (gradΦ_sum (F.C w) Q θ ((F.m w).U (o w) θ) h1 h2).trans ?_
  rw [eG]
  have hxV : ‖(F.m w).X θ‖ ^ 2 ≤ nR * V ^ 2 := by
    have hx : ‖(F.m w).X θ‖ / Q.s ≤ V := by
      have := Real.sqrt_nonneg (RS aL aR w)
      simp only [hVd, Vw]; linarith
    rw [div_le_iff₀ hs0] at hx
    refine (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans (le_of_eq ?_)
    rw [mul_pow, Q.s_sq]; ring
  have hA : 2 * pR⁻¹ * ‖(F.m w).X θ‖ ^ 2 + G0 F.C₀ ≤ (2 * Q.α + G0 F.C₀) * V ^ 2 := by
    rw [pinv_eq Q]
    have hV2 : 1 ≤ V ^ 2 := one_le_pow₀ hV1
    have : 2 * (Q.α / nR) * ‖(F.m w).X θ‖ ^ 2 ≤ 2 * Q.α * V ^ 2 := by
      calc 2 * (Q.α / nR) * ‖(F.m w).X θ‖ ^ 2 ≤ 2 * (Q.α / nR) * (nR * V ^ 2) := by gcongr
        _ = 2 * Q.α * V ^ 2 := by field_simp
    nlinarith
  have hU2 := pow_le_pow_left₀ (norm_nonneg _) (norm_U_V F hN w θ) 2
  refine (mul_le_mul hA hU2 (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [← hVd, KVg, show (2 * (q + 1)) = 2 + q * 2 by ring, pow_add, pow_mul, ← Q.s_sq]
  field_simp

end FrozenCGMT.Annealed
