/-
**A priori bounds for MSR actions** (Step 3 of the proof of `thm:nonconvex`).

* `map_subfam`: a subfamily of the standard Gaussian coordinates is standard Gaussian.
* `opF A`: the operator norm of `A ∈ ℝ^{ι×κ}`. `opF_moment`: its moments under the Gaussian law of the model
  (`opnorm_moment`, transferred).
* `MProb.norm_X_mat`: `‖𝒳(g)‖ ≤ 2k‖X‖`.
* `MProb.norm_psi`: `‖ψ(g)‖ ≤ G₀^{1/2}‖g_ψ‖`.
* **`MProb.moment`**: `E W_s⁴ ≤ M` for all `s ∈ [0,1]`, where `M` depends only on `α`, `k`, `m`, the constants of the
  row functions, `‖𝒮₀‖`, `G₀` and `c₀` with `‖∇f(0)‖ ≤ c₀√n`. In particular it does not depend on `n`.
-/
import FrozenCGMT.MSR.Model
import FrozenCGMT.Gaussian.OpNormMoments

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Emat Pm bd Consts fro)

/-- A subfamily of the Gaussian coordinates is standard Gaussian. -/
lemma map_subfam {J : Type*} [Fintype J] {D : ℕ} (f : J → Fin D) (hf : Function.Injective f) :
    (gaussPi D).map (fun x j => x (f j)) = Measure.pi fun _ : J => gaussianReal 0 1 := by
  have h0 : iIndepFun (fun (i : Fin D) (x : Fin D → ℝ) => x i) (gaussPi D) :=
    iIndepFun_pi (μ := fun _ : Fin D => gaussianReal 0 1) (X := fun _ => id) fun _ => aemeasurable_id
  have h1 := h0.precomp hf
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun j => (measurable_pi_apply (f j)).aemeasurable).1 h1
  refine h2.trans ?_
  congr 1
  funext j
  exact (measurePreserving_eval (fun _ : Fin D => gaussianReal 0 1) (f j)).map_eq

section Op

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

/-- `A` as an operator, after a labelling of the indices. -/
noncomputable def opL : (ι × κ → ℝ) →ₗ[ℝ]
    (EuclideanSpace ℝ (Fin (Fintype.card κ)) →L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι))) where
  toFun A := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (Matrix.of fun i j => A ((Fintype.equivFin ι).symm i, (Fintype.equivFin κ).symm j)))
  map_add' x y := by rw [← map_add, ← map_add]; rfl
  map_smul' c x := by rw [RingHom.id_apply, ← map_smul, ← map_smul]; rfl

/-- The operator norm. -/
noncomputable def opF (A : ι × κ → ℝ) : ℝ := ‖opL A‖

lemma opF_nonneg (A : ι × κ → ℝ) : 0 ≤ opF A := norm_nonneg _

lemma continuous_opF : Continuous (opF (ι := ι) (κ := κ)) :=
  (LinearMap.continuous_of_finiteDimensional (opL (ι := ι) (κ := κ))).norm

/-- `|uᵀAv| ≤ ‖A‖‖u‖‖v‖`. -/
lemma bil_le (A : ι × κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    |∑ i, ∑ j, u i * A (i, j) * v j| ≤ opF A * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2) := by
  set u' : EuclideanSpace ℝ (Fin (Fintype.card ι)) := toLp 2 fun i => u ((Fintype.equivFin ι).symm i)
  set v' : EuclideanSpace ℝ (Fin (Fintype.card κ)) := toLp 2 fun j => v ((Fintype.equivFin κ).symm j)
  have hu : ‖u'‖ = Real.sqrt (∑ i, u i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [u', Real.norm_eq_abs, sq_abs]
    exact Equiv.sum_comp (Fintype.equivFin ι).symm fun i => u i ^ 2
  have hv : ‖v'‖ = Real.sqrt (∑ j, v j ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [v', Real.norm_eq_abs, sq_abs]
    exact Equiv.sum_comp (Fintype.equivFin κ).symm fun j => v j ^ 2
  have e : ⟪u', opL A v'⟫ = ∑ i, ∑ j, u i * A (i, j) * v j := by
    rw [← Equiv.sum_comp (Fintype.equivFin ι).symm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp (Fintype.equivFin κ).symm]
    simp only [opL, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.of_apply, u', v', sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [← e, ← hu, ← hv]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have := (opL A).le_opNorm v'
  calc ‖u'‖ * ‖opL A v'‖ ≤ ‖u'‖ * (opF A * ‖v'‖) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := by ring

/-- **Moments of `‖G‖`** for any Gaussian family indexed injectively by `ι × κ`. -/
theorem opF_moment {D : ℕ} (f : ι × κ → Fin D) (hf : Function.Injective f) (hn : 0 < Fintype.card ι)
    (hp : 0 < Fintype.card κ) {q : ℕ} (hq : 0 < q) :
    ∫ x, opF (fun w => x (f w)) ^ (2 * q) ∂(gaussPi D) ≤ 2 * 16 ^ q * gm q * (nR ^ q + pR ^ q) := by
  set n := Fintype.card ι
  set p := Fintype.card κ
  let f' : ι × κ → Fin (n * p + p + n + 1) := fun w => iG (Fintype.equivFin ι w.1) (Fintype.equivFin κ w.2)
  have hf' : Function.Injective f' := fun w w' h => by
    have h1 := Fin.castSucc_injective _ h
    have h2 := Fin.castAdd_injective _ _ h1
    have h3 := Fin.castAdd_injective _ _ h2
    have h4 := finProdFinEquiv.injective h3
    rw [Prod.mk.injEq] at h4
    exact Prod.ext ((Fintype.equivFin ι).injective h4.1) ((Fintype.equivFin κ).injective h4.2)
  have hc : Continuous fun A : ι × κ → ℝ => opF A ^ (2 * q) := continuous_opF.pow _
  have e1 : ∀ {D' : ℕ} (k : ι × κ → Fin D'), Function.Injective k →
      ∫ x, opF (fun w => x (k w)) ^ (2 * q) ∂(gaussPi D') =
        ∫ A, opF A ^ (2 * q) ∂(Measure.pi fun _ : ι × κ => gaussianReal 0 1) := fun k hk => by
    rw [← map_subfam k hk, integral_map (measurable_pi_lambda fun j => measurable_pi_apply (k j)).aemeasurable
      hc.aestronglyMeasurable]
  rw [e1 f hf, ← e1 f' hf']
  refine le_trans (le_of_eq ?_) (opnorm_moment (n := n) (p := p) hn hp hq)
  congr 1
  funext x
  congr 1
  simp only [opF, gop, opL, GxL, Gx, f', LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply]
  rfl

end Op

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)

/-- The `X`-coordinates of `g`. -/
noncomputable def gX (g : Fin (NC ι κ K + 1) → ℝ) : ι × κ → ℝ := fun w => g (eC.symm (Sum.inl w))

/-- `‖X‖`, with `X = p^{-1/2}G`. -/
noncomputable def hX (g : Fin (NC ι κ K + 1) → ℝ) : ℝ := (Real.sqrt pR)⁻¹ * opF (gX g)

/-- `‖g_ψ‖²`. -/
noncomputable def gψ (g : Fin (NC ι κ K + 1) → ℝ) : ℝ := ∑ l : Option Ix, g (eC.symm (Sum.inr l)) ^ 2

lemma hX_nonneg (g : Fin (NC ι κ K + 1) → ℝ) : 0 ≤ hX g :=
  mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (opF_nonneg _)

namespace MProb

variable (P : MProb ι κ K τ)

/-- **`‖𝒳(g)‖ ≤ 2k‖X‖`.** -/
lemma norm_X_mat (g : Fin (NC ι κ K + 1) → ℝ) : ‖∑ c, g c • P.Mc c‖ ≤ 2 * kR * hX g := by
  have hh := hX_nonneg g
  have hs : ∀ (z : Sp) (a : K), Real.sqrt (∑ i, z (Sum.inl i, a) ^ 2) ≤ ‖z‖ ∧
      Real.sqrt (∑ j, z (Sum.inr j, a) ^ 2) ≤ ‖z‖ := fun z a => by
    have e : ‖z‖ ^ 2 = ∑ b, (∑ i, z (Sum.inl i, b) ^ 2 + ∑ j, z (Sum.inr j, b) ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs]
    have h1 : ∑ i, z (Sum.inl i, a) ^ 2 + ∑ j, z (Sum.inr j, a) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [e]
      exact single_le_sum (f := fun b => ∑ i, z (Sum.inl i, b) ^ 2 + ∑ j, z (Sum.inr j, b) ^ 2)
        (fun b _ => by positivity) (mem_univ a)
    have p1 : 0 ≤ ∑ i, z (Sum.inl i, a) ^ 2 := by positivity
    have p2 : 0 ≤ ∑ j, z (Sum.inr j, a) ^ 2 := by positivity
    exact ⟨Real.sqrt_le_iff.2 ⟨norm_nonneg _, by linarith⟩, Real.sqrt_le_iff.2 ⟨norm_nonneg _, by linarith⟩⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  set y := (∑ c, g c • P.Mc c) z with hy
  have key : ⟪y, y⟫ = ∑ a, (if a ∈ P.S.A then (Real.sqrt pR)⁻¹ *
      ((∑ i, ∑ j, y (Sum.inl i, a) * gX g (i, j) * z (Sum.inr j, a)) +
        ∑ i, ∑ j, z (Sum.inl i, a) * gX g (i, j) * y (Sum.inr j, a)) else 0) := by
    have hyc : ∀ r a, y (r, a) = ∑ i, ∑ j, gX g (i, j) *
        (if a ∈ P.S.A then (Real.sqrt pR)⁻¹ * (if r = Sum.inl i then z (Sum.inr j, a) else
          if r = Sum.inr j then z (Sum.inl i, a) else 0) else 0) := fun r a => by
      rw [hy, ContinuousLinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, ← eC.symm.sum_comp,
        Fintype.sum_sum_type, Fintype.sum_prod_type]
      have h0 : ∀ l, ((g (eC.symm (Sum.inr l)) • P.Mc (eC.symm (Sum.inr l))) z) (r, a) = 0 := fun l => by
        simp [Mc]
      simp only [h0, sum_const_zero, add_zero]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [ContinuousLinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
      congr 1
      simp only [Mc, Equiv.apply_symm_apply, Sum.elim_inl]
      exact EP_apply _ _ _ _ _ _ _
    have hL : ∀ i a, y (Sum.inl i, a) = if a ∈ P.S.A then
        (Real.sqrt pR)⁻¹ * ∑ j, gX g (i, j) * z (Sum.inr j, a) else 0 := fun i a => by
      rw [hyc]
      by_cases ha : a ∈ P.S.A
      · simp only [ha, if_true, Sum.inl.injEq, reduceCtorEq, if_false]
        rw [sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp), mul_sum]
        exact sum_congr rfl fun j _ => by simp; ring
      · simp [ha]
    have hR : ∀ j a, y (Sum.inr j, a) = if a ∈ P.S.A then
        (Real.sqrt pR)⁻¹ * ∑ i, gX g (i, j) * z (Sum.inl i, a) else 0 := fun j a => by
      rw [hyc]
      by_cases ha : a ∈ P.S.A
      · simp only [ha, if_true, Sum.inr.injEq, reduceCtorEq, if_false, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp; ring
      · simp [ha]
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp only [RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type]
    by_cases ha : a ∈ P.S.A
    · simp only [ha, if_true]
      rw [mul_add]
      congr 1
      · rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        conv_lhs => arg 1; rw [hL]
        simp only [ha, if_true]
        rw [mul_assoc, sum_mul]
        congr 1
        exact sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_comm, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        conv_lhs => arg 1; rw [hR]
        simp only [ha, if_true]
        rw [mul_assoc, sum_mul]
        congr 1
        exact sum_congr rfl fun i _ => by ring
    · simp only [ha, if_false, hL, hR, mul_zero, sum_const_zero, add_zero]
  have hb : ⟪y, y⟫ ≤ 2 * kR * hX g * ‖z‖ * ‖y‖ := by
    rw [key]
    have hterm : ∀ a ∈ (univ : Finset K), (if a ∈ P.S.A then (Real.sqrt pR)⁻¹ *
      ((∑ i, ∑ j, y (Sum.inl i, a) * gX g (i, j) * z (Sum.inr j, a)) +
        ∑ i, ∑ j, z (Sum.inl i, a) * gX g (i, j) * y (Sum.inr j, a)) else 0) ≤ 2 * hX g * ‖z‖ * ‖y‖ :=
        fun a _ => by
      split_ifs
      · have b1 := (le_abs_self _).trans (bil_le (gX g) (fun i => y (Sum.inl i, a)) fun j => z (Sum.inr j, a))
        have b2 := (le_abs_self _).trans (bil_le (gX g) (fun i => z (Sum.inl i, a)) fun j => y (Sum.inr j, a))
        have ho := opF_nonneg (gX g)
        have c1 : opF (gX g) * Real.sqrt (∑ i, y (Sum.inl i, a) ^ 2) * Real.sqrt (∑ j, z (Sum.inr j, a) ^ 2) ≤
            opF (gX g) * ‖y‖ * ‖z‖ := by
          have := (hs y a).1; have := (hs z a).2
          gcongr
        have c2 : opF (gX g) * Real.sqrt (∑ i, z (Sum.inl i, a) ^ 2) * Real.sqrt (∑ j, y (Sum.inr j, a) ^ 2) ≤
            opF (gX g) * ‖z‖ * ‖y‖ := by
          have := (hs z a).1; have := (hs y a).2
          gcongr
        have hp : 0 ≤ (Real.sqrt pR)⁻¹ := by positivity
        have := mul_le_mul_of_nonneg_left (add_le_add (b1.trans c1) (b2.trans c2)) hp
        refine this.trans (le_of_eq ?_)
        unfold hX; ring
      · positivity
    refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]; ring
  rw [real_inner_self_eq_norm_sq] at hb
  rcases (norm_nonneg y).lt_or_eq with h | h
  · exact le_of_mul_le_mul_right (by nlinarith) h
  · rw [← h]; positivity

/-- **`‖ψ(g)‖ ≤ G₀^{1/2}‖g_ψ‖`.** -/
lemma norm_psi (g : Fin (NC ι κ K + 1) → ℝ) :
    ‖∑ c, g c • P.nc c‖ ≤ Real.sqrt (Mask.G0C P.coords) * Real.sqrt (gψ g) := by
  set y := ∑ c, g c • P.nc c with hy
  have hG := Mask.G0C_nonneg P.coords
  have e : ⟪y, y⟫ = ∑ l, g (eC.symm (Sum.inr l)) * ⟪y, P.nc (eC.symm (Sum.inr l))⟫ := by
    conv_lhs => arg 3; rw [hy]
    rw [inner_sum, ← eC.symm.sum_comp, Fintype.sum_sum_type]
    have h0 : ∀ w : ι × κ, ⟪y, g (eC.symm (Sum.inl w)) • P.nc (eC.symm (Sum.inl w))⟫ = 0 := fun w => by
      simp [nc]
    simp only [h0, sum_const_zero, zero_add, real_inner_smul_right]
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun l : Option Ix => g (eC.symm (Sum.inr l)))
    fun l => ⟪y, P.nc (eC.symm (Sum.inr l))⟫
  have h2 : ∑ l, ⟪y, P.nc (eC.symm (Sum.inr l))⟫ ^ 2 ≤ Mask.G0C P.coords * ‖y‖ ^ 2 := Mask.sum_wC_le P.coords y
  rw [← e, real_inner_self_eq_norm_sq] at h1
  have h0 : 0 ≤ gψ g := sum_nonneg fun l _ => sq_nonneg _
  have h3 : (‖y‖ ^ 2) ^ 2 ≤ (Mask.G0C P.coords * gψ g) * ‖y‖ ^ 2 := by
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left h2 h0
    unfold gψ at this ⊢
    linarith
  rw [← Real.sqrt_mul hG]
  refine Real.le_sqrt_of_sq_le ?_
  rcases (sq_nonneg ‖y‖).lt_or_eq with h | h
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h3) h
  · rw [← h]; positivity

end MProb

/-! ### The moment bound -/

/-- `E (a + bY)^{2q} ≤ 4^q(a^{2q} + b^{2q}E Y^{2q})`, pointwise form. -/
lemma add_pow_le' {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) (q : ℕ) :
    (a + b * y) ^ q ≤ 2 ^ q * (a ^ q + b ^ q * y ^ q) := by
  have hby : 0 ≤ b * y := mul_nonneg hb hy
  rw [← mul_pow]
  have h1 : a + b * y ≤ 2 * max a (b * y) := by linarith [le_max_left a (b * y), le_max_right a (b * y)]
  have h2 : max a (b * y) ^ q ≤ a ^ q + (b * y) ^ q := by
    rcases max_cases a (b * y) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · linarith [pow_nonneg hby q]
    · linarith [pow_nonneg ha q]
  calc (a + b * y) ^ q ≤ (2 * max a (b * y)) ^ q := pow_le_pow_left₀ (by positivity) h1 q
    _ = 2 ^ q * max a (b * y) ^ q := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The exponent in `momC`. -/
def qe (m : ℕ) : ℕ := 24 * (m - 1) + 1

/-- The constant of the moment bound: `A = 2 + c_H + ‖𝒮₀‖`, `G = G₀`, `k` columns, `m` levels. -/
noncomputable def momC (A G c₀ α k : ℝ) (m : ℕ) : ℝ :=
  2 ^ (2 * qe m) * (A ^ (2 * qe m) + (2 * k) ^ (2 * qe m) * (2 * 16 ^ qe m * gm (qe m) * (α ^ qe m + 1))) +
    2 ^ 8 * ((1 + c₀) ^ 8 + Real.sqrt G ^ 8 * ((1 + (1 + α⁻¹) * k) ^ 4 * gm 4))

namespace MProb

variable (P : MProb ι κ K τ)

/-- `A = 2 + c_H + ‖𝒮₀‖`. -/
noncomputable def Ac : ℝ := 2 + P.cH + ‖(clm P.S0m : Sp →L[ℝ] Sp)‖

lemma one_le_Ac : 1 ≤ P.Ac := by
  unfold Ac; have := P.cH_nonneg; have := norm_nonneg (clm P.S0m : Sp →L[ℝ] Sp); linarith

/-- `κ_s ≤ (A + 2k‖X‖)^{m-1}`. -/
lemma κ_le {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (g : Fin (NC ι κ K + 1) → ℝ) :
    P.core.κb (Frozen.Core.thS s g) ≤ (P.Ac + 2 * kR * hX g) ^ (P.S.YL.m - 1) := by
  obtain ⟨h1, h2⟩ := sqrt_s_le hs
  have hh := hX_nonneg g
  show (1 + CData.βb P.data P.cH (Frozen.Core.thS s g)) ^ (P.S.YL.m - 1) ≤ _
  have h0 := CData.one_le_βb (D := P.data) P.cH_nonneg (Frozen.Core.thS s g)
  refine pow_le_pow_left₀ (by linarith) ?_ _
  have hXm := P.norm_X_mat g
  have a1 : |(Frozen.Core.thS s g).1| ≤ 1 := h1
  have a2 : (Frozen.Core.thS s g).2.1 ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
  have q1 : |(Frozen.Core.thS s g).1| * ‖∑ c, g c • P.Mc c‖ ≤ 1 * (2 * kR * hX g) :=
    mul_le_mul a1 hXm (norm_nonneg _) zero_le_one
  have q2 : (Frozen.Core.thS s g).2.1 ^ 2 * ‖(clm P.S0m : Sp →L[ℝ] Sp)‖ ≤ 1 * ‖(clm P.S0m : Sp →L[ℝ] Sp)‖ :=
    mul_le_mul_of_nonneg_right a2 (norm_nonneg _)
  have e : CData.βb P.data P.cH (Frozen.Core.thS s g) = 1 + P.cH +
      |(Frozen.Core.thS s g).1| * ‖∑ c, g c • P.Mc c‖ +
      (Frozen.Core.thS s g).2.1 ^ 2 * ‖(clm P.S0m : Sp →L[ℝ] Sp)‖ := rfl
  rw [e]
  unfold Ac
  linarith

/-- `W_s⁴ ≤ (A + 2k‖X‖)^{2q} + (1 + c₀ + (G₀‖g_ψ‖²/n)^{1/2})⁸`. -/
lemma Wt_le (Q : Consts ι κ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (h0 : ‖P.base.gf 0‖ ≤ c₀ * Real.sqrt nR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (g : Fin (NC ι κ K + 1) → ℝ) :
    Mask.Wt P.core (Frozen.Core.thS s g) ^ 4 ≤ (P.Ac + 2 * kR * hX g) ^ (2 * qe P.S.YL.m) +
      (1 + c₀ + Real.sqrt (Mask.G0C P.coords) * Real.sqrt (gψ g / nR)) ^ 8 := by
  have hn := nR_pos Q
  have hsn : 0 < Real.sqrt nR := Real.sqrt_pos.2 hn
  set θ := Frozen.Core.thS s g with hθ
  set B := P.Ac + 2 * kR * hX g with hB
  set m := P.S.YL.m
  have hh := hX_nonneg g
  have hB1 : 1 ≤ B := by
    have := P.one_le_Ac
    have : 0 ≤ 2 * kR * hX g := by positivity
    linarith
  set Y := 1 + c₀ + Real.sqrt (Mask.G0C P.coords) * Real.sqrt (gψ g / nR) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hκ : P.core.κb θ ≤ B ^ (m - 1) := P.κ_le hs g
  have hκ0 := P.core.κb_nonneg θ
  have hBm : 1 ≤ B ^ (m - 1) := one_le_pow₀ hB1
  obtain ⟨-, h2⟩ := sqrt_s_le hs
  have hX : ‖P.core.X θ‖ / Real.sqrt nR ≤ B ^ (m - 1) * (Y - 1) := by
    have h1 : ‖P.core.X θ‖ ≤ P.core.κb θ * ‖P.data.gradΩ θ 0‖ := P.cdata.norm_X_le P.cH_nonneg P.fderiv_le θ
    have h3 : ‖P.data.gradΩ θ 0‖ ≤ (Y - 1) * Real.sqrt nR := by
      rw [CData.gradΩ_zero]
      have e1 : ‖θ.2.1 • ∑ c, θ.2.2 c • P.data.nv c‖ ≤
          Real.sqrt (Mask.G0C P.coords) * Real.sqrt (gψ g) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hb : |θ.2.1| ≤ 1 := h2
        calc _ ≤ 1 * ‖∑ c, θ.2.2 c • P.data.nv c‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact P.norm_psi g
      have e2 : Real.sqrt (gψ g) = Real.sqrt (gψ g / nR) * Real.sqrt nR := by
        rw [Real.sqrt_div' _ hn.le]; field_simp
      refine (norm_add_le _ _).trans ((add_le_add e1 h0).trans (le_of_eq ?_))
      rw [e2, hY]; ring
    rw [div_le_iff₀ hsn, mul_assoc]
    exact h1.trans (mul_le_mul hκ h3 (norm_nonneg _) (by positivity))
  have hW : Mask.Wt P.core θ ≤ (B ^ (m - 1)) ^ 6 * Y := by
    unfold Mask.Wt
    have hY1 : 0 ≤ Y - 1 := by rw [hY]; have : 0 ≤ Real.sqrt (Mask.G0C P.coords) * Real.sqrt (gψ g / nR) := by positivity
                               linarith
    have e1 : 1 + ‖P.core.X θ‖ / Real.sqrt nR ≤ B ^ (m - 1) * Y := by nlinarith
    calc P.core.κb θ ^ 5 * (1 + ‖P.core.X θ‖ / Real.sqrt nR)
        ≤ (B ^ (m - 1)) ^ 5 * (B ^ (m - 1) * Y) :=
          mul_le_mul (pow_le_pow_left₀ hκ0 hκ 5) e1 (by positivity) (by positivity)
      _ = _ := by ring
  have hW0 : 0 ≤ Mask.Wt P.core θ := by unfold Mask.Wt; positivity
  have h24 : ((B ^ (m - 1)) ^ 6) ^ 4 = B ^ (24 * (m - 1)) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have h48 : (B ^ (24 * (m - 1))) ^ 2 ≤ B ^ (2 * qe m) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hB1 (by unfold qe; omega)
  calc Mask.Wt P.core θ ^ 4 ≤ ((B ^ (m - 1)) ^ 6 * Y) ^ 4 := pow_le_pow_left₀ hW0 hW 4
    _ = B ^ (24 * (m - 1)) * Y ^ 4 := by rw [mul_pow, h24]
    _ ≤ (B ^ (24 * (m - 1))) ^ 2 + (Y ^ 4) ^ 2 := by
        nlinarith [sq_nonneg (B ^ (24 * (m - 1)) - Y ^ 4), sq_nonneg (B ^ (24 * (m - 1))), sq_nonneg (Y ^ 4)]
    _ ≤ _ := by
        have : (Y ^ 4) ^ 2 = Y ^ 8 := by ring
        rw [this]; linarith

lemma hX_moment (Q : Consts ι κ) {q : ℕ} (hq : 0 < q) :
    Integrable (fun g => hX (K := K) g ^ (2 * q)) (gaussPi (NC ι κ K + 1)) ∧
    ∫ g, hX (ι := ι) (κ := κ) (K := K) g ^ (2 * q) ∂(gaussPi (NC ι κ K + 1)) ≤
      2 * 16 ^ q * gm q * (Q.α ^ q + 1) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hc : Continuous fun g : Fin (NC ι κ K + 1) → ℝ => gX (ι := ι) (κ := κ) (K := K) g :=
    continuous_pi fun w => continuous_apply _
  have hoc : Continuous fun g : Fin (NC ι κ K + 1) → ℝ => opF (gX (ι := ι) (κ := κ) (K := K) g) :=
    continuous_opF.comp hc
  have hlin : PolyGrowth fun g : Fin (NC ι κ K + 1) → ℝ => opF (gX (ι := ι) (κ := κ) (K := K) g) := by
    set L := LinearMap.toContinuousLinearMap (opL (ι := ι) (κ := κ))
    refine polyGrowth_of_linear (K := ‖L‖) fun g => ?_
    rw [abs_of_nonneg (opF_nonneg _)]
    have h1 : opF (gX (ι := ι) (κ := κ) (K := K) g) ≤ ‖L‖ * ‖gX (ι := ι) (κ := κ) (K := K) g‖ :=
      L.le_opNorm _
    have h2 : ‖gX (ι := ι) (κ := κ) (K := K) g‖ ≤ ‖g‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => norm_le_pi_norm g _
    nlinarith [norm_nonneg L, mul_le_mul_of_nonneg_left h2 (norm_nonneg L)]
  have e : ∀ g : Fin (NC ι κ K + 1) → ℝ, hX (ι := ι) (κ := κ) (K := K) g ^ (2 * q) =
      (pR ^ q)⁻¹ * opF (gX (ι := ι) (κ := κ) (K := K) g) ^ (2 * q) := fun g => by
    unfold hX
    rw [mul_pow, inv_pow, pow_mul (Real.sqrt pR), Real.sq_sqrt hp.le]
  simp_rw [e]
  refine ⟨((hlin.pow _).integrable (hoc.pow _).aestronglyMeasurable).const_mul _, ?_⟩
  rw [integral_const_mul]
  have hm := opF_moment (ι := ι) (κ := κ) (D := NC ι κ K + 1) (fun w => eC.symm (Sum.inl w))
    (eC.symm.injective.comp Sum.inl_injective) (by exact_mod_cast hn) (by exact_mod_cast hp) hq
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans (le_of_eq ?_)
  rw [Q.hnp, mul_pow]
  field_simp

lemma gψ_moment (Q : Consts ι κ) :
    Integrable (fun g => Real.sqrt (gψ (ι := ι) (κ := κ) (K := K) g / nR) ^ 8) (gaussPi (NC ι κ K + 1)) ∧
    ∫ g, Real.sqrt (gψ (ι := ι) (κ := κ) (K := K) g / nR) ^ 8 ∂(gaussPi (NC ι κ K + 1)) ≤
      (1 + (1 + Q.α⁻¹) * kR) ^ 4 * gm 4 := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  set d := Fintype.card (Option ((ι ⊕ κ) × K))
  set f : Fin d → Fin (NC ι κ K + 1) := fun l => eC.symm (Sum.inr ((Fintype.equivFin _).symm l))
  obtain ⟨h1, h2⟩ := chi_moment f (q := 4) (by norm_num)
  have e : ∀ g : Fin (NC ι κ K + 1) → ℝ, Real.sqrt (gψ (ι := ι) (κ := κ) (K := K) g / nR) ^ 8 =
      (nR ^ 4)⁻¹ * enrm (fun j => g (f j)) ^ (2 * 4) := fun g => by
    have hg : gψ (ι := ι) (κ := κ) (K := K) g = enrm (fun j => g (f j)) ^ 2 := by
      rw [enrm_sq]
      exact (Equiv.sum_comp (Fintype.equivFin (Option ((ι ⊕ κ) × K))).symm
        fun l => g (eC.symm (Sum.inr l)) ^ 2).symm
    have h0 : 0 ≤ gψ (ι := ι) (κ := κ) (K := K) g / nR :=
      div_nonneg (sum_nonneg fun l _ => sq_nonneg _) hn.le
    rw [show (8:ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt h0, hg, div_pow, pow_mul (enrm _)]
    ring
  simp_rw [e]
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hd : (d : ℝ) ≤ nR * (1 + (1 + Q.α⁻¹) * kR) := by
    have e1 : (d : ℝ) = (nR + pR) * kR + 1 := by
      simp [d, Fintype.card_option, Fintype.card_prod, Fintype.card_sum]
    have e2 : pR = Q.α⁻¹ * nR := by rw [Q.hnp]; field_simp
    rw [e1, e2]
    nlinarith [Q.hn]
  calc (nR ^ 4)⁻¹ * _ ≤ (nR ^ 4)⁻¹ * ((d:ℝ) ^ 4 * gm 4) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (nR ^ 4)⁻¹ * ((nR * (1 + (1 + Q.α⁻¹) * kR)) ^ 4 * gm 4) := by
        have := gm_nonneg 4
        gcongr
    _ = _ := by rw [mul_pow]; field_simp

/-- **The moment bound: `E W_s⁴ ≤ M`, with `M` independent of `n`.** -/
theorem moment (Q : Consts ι κ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (h0 : ‖P.base.gf 0‖ ≤ c₀ * Real.sqrt nR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, Mask.Wt P.core (Frozen.Core.thS s g) ^ 4 ∂(gaussPi (NC ι κ K + 1)) ≤
      momC P.Ac (Mask.G0C P.coords) c₀ Q.α kR P.S.YL.m := by
  set q := qe P.S.YL.m with hq
  have hq0 : 0 < q := by rw [hq]; unfold qe; omega
  obtain ⟨i1, m1⟩ := hX_moment (K := K) Q hq0
  obtain ⟨i2, m2⟩ := gψ_moment (K := K) Q
  have hA : 0 ≤ P.Ac := zero_le_one.trans P.one_le_Ac
  have hpt : ∀ g, Mask.Wt P.core (Frozen.Core.thS s g) ^ 4 ≤
      2 ^ (2 * q) * (P.Ac ^ (2 * q) + (2 * kR) ^ (2 * q) * hX g ^ (2 * q)) +
      2 ^ 8 * ((1 + c₀) ^ 8 + Real.sqrt (Mask.G0C P.coords) ^ 8 * Real.sqrt (gψ g / nR) ^ 8) := fun g =>
    (P.Wt_le Q hc₀ h0 hs g).trans (add_le_add
      (add_pow_le' hA (by positivity) (hX_nonneg g) _)
      (add_pow_le' (by positivity) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) 8))
  have j1 := ((integrable_const (P.Ac ^ (2 * q))).add (i1.const_mul ((2 * kR) ^ (2 * q)))).const_mul (2 ^ (2 * q))
  have j2 := ((integrable_const ((1 + c₀) ^ 8)).add
    (i2.const_mul (Real.sqrt (Mask.G0C P.coords) ^ 8))).const_mul (2 ^ 8)
  have hW := (Mask.pg_Wt_s P.core s 4).integrable (Mask.continuous_Wt_s P.core s 4).aestronglyMeasurable
  refine (integral_mono hW (j1.add j2) hpt).trans ?_
  have e1 : ∫ g, (2 ^ (2 * q) * (P.Ac ^ (2 * q) + (2 * kR) ^ (2 * q) * hX g ^ (2 * q)) +
      2 ^ 8 * ((1 + c₀) ^ 8 + Real.sqrt (Mask.G0C P.coords) ^ 8 * Real.sqrt (gψ g / nR) ^ 8))
      ∂(gaussPi (NC ι κ K + 1)) =
      2 ^ (2 * q) * (P.Ac ^ (2 * q) + (2 * kR) ^ (2 * q) * ∫ g, hX g ^ (2 * q) ∂(gaussPi (NC ι κ K + 1))) +
      2 ^ 8 * ((1 + c₀) ^ 8 + Real.sqrt (Mask.G0C P.coords) ^ 8 *
        ∫ g, Real.sqrt (gψ g / nR) ^ 8 ∂(gaussPi (NC ι κ K + 1))) := by
    refine (integral_add j1 j2).trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_const_mul,
      integral_add (integrable_const _) (i1.const_mul _), integral_add (integrable_const _) (i2.const_mul _),
      integral_const_mul, integral_const_mul]
    simp
  refine (le_of_eq e1).trans ?_
  unfold momC
  rw [← hq]
  have k1 := mul_le_mul_of_nonneg_left m1 (show (0:ℝ) ≤ (2 * kR) ^ (2 * q) by positivity)
  have k2 := mul_le_mul_of_nonneg_left m2 (show 0 ≤ Real.sqrt (Mask.G0C P.coords) ^ 8 by positivity)
  gcongr

/-- **The comparison step of `thm:nonconvex` for an MSR action, with fixed row inputs.** No moment hypothesis is
left. -/
theorem comparison {Q : Consts ι κ} (h3 : Fintype.card τ * (P.c₂ * 3) ≤ Q.c₃)
    (h4 : Fintype.card τ * (P.c₃ * 4) ≤ Q.c₄) (hQ : RowData.QOk Q) (hA : P.S.A.Nonempty) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (h0 : ‖P.base.gf 0‖ ≤ c₀ * Real.sqrt nR) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖Mask.βC P.coords s‖ + Q.s⁻¹ ≤ (‖Mask.βC P.coords 0‖ + Q.s⁻¹) *
      Real.exp (Mask.KcC P.coords Q (momC P.Ac (Mask.G0C P.coords) c₀ Q.α kR P.S.YL.m) * s) :=
  Mask.mask_comparison_start (P.bhyps h3 h4 hQ) hA P.g4 fun s hs =>
    P.moment Q hc₀ h0 (Set.Ioo_subset_Icc_self hs)

end MProb

end FrozenCGMT.MSR
