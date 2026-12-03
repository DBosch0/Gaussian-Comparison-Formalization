/-
**`thm:ben-ct`, and the continuous-time part of `thm:reg`.**

* `conj`, `hasDerivAt_conj`, `conj_ge`: `ℓ(u) = u ℓ'(u) − ψ(ℓ'(u))` is the Legendre conjugate of `ψ = ψ*` and `ℓ'` is its
  derivative; `hasGradientAt_Φ`: `gradF` is the gradient of `Φ(w) = Σ_i ℓ((Xw)_i − ξ_i) + Σ_j r(w_j)`.
* `mkQ`: the constants exist for every `K` and all sizes `n = αp`, so no condition on them remains.
* `benFam_exists`, **`ben_ct`** (`r = λw²/2`); `regFam_exists`, **`reg_ct`** (strongly convex `r`).
-/
import FrozenCGMT.BEN.Continuous

open MeasureTheory RealInnerProductSpace Filter Topology Set FrozenCGMT.Bridge FrozenCGMT.BENP InnerProductSpace

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

/-! ### The loss -/

/-- The Legendre conjugate, through the inverse `lp` of `ψ'`. -/
noncomputable def conj (ψ lp : ℝ → ℝ) (u : ℝ) : ℝ := u * lp u - ψ (lp u)

section Loss

variable {ψ lp : ℝ → ℝ} {A κ' B₃ B₄ : ℝ} (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u)
include H hlp

/-- `ℓ' = lp`. -/
theorem hasDerivAt_conj (u : ℝ) : HasDerivAt (conj ψ lp) (lp u) u := by
  have hd : HasDerivAt lp (deriv lp u) u :=
    ((H.lp_contDiff hlp).differentiable (by norm_num) u).hasDerivAt
  have h1 := (hasDerivAt_id u).mul hd
  have h2 := (H.hd0 (lp u)).comp u hd
  refine (h1.sub h2).congr_deriv ?_
  rw [hlp]
  simp

/-- **`ℓ(u) = max_v (uv − ψ(v))`**: the maximum is attained at `lp u`. -/
theorem conj_ge (u v : ℝ) : u * v - ψ v ≤ conj ψ lp u := by
  have h := (H.sc 0).low (lp u) v
  simp only [zero_mul, add_zero, hlp] at h
  have hA : 0 ≤ 1 / A / 2 * (v - lp u) ^ 2 := by have := H.hA; positivity
  unfold conj
  nlinarith

end Loss

/-- **`gradF` is the gradient of `Φ(w) = Σ_i ℓ((Xw)_i − ξ_i) + Σ_j r(w_j)`.** -/
theorem hasGradientAt_Φ {ι κ : Type*} [Fintype ι] [Fintype κ] (X : ι → κ → ℝ) (ξ : ι → ℝ) {l lp r r' : ℝ → ℝ}
    (hl : ∀ u, HasDerivAt l (lp u) u) (hr : ∀ u, HasDerivAt r (r' u) u) (w : EuclideanSpace ℝ κ) :
    HasGradientAt (fun w : EuclideanSpace ℝ κ => ∑ i, l (∑ j, X i j * w j - ξ i) + ∑ j, r (w j))
      (gradF X lp r' ξ w) w := by
  have hp : ∀ j, HasFDerivAt (fun w : EuclideanSpace ℝ κ => w j) (EuclideanSpace.proj (𝕜 := ℝ) j) w := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ κ →L[ℝ] ℝ).hasFDerivAt
  have h1 : ∀ i, HasFDerivAt (fun w : EuclideanSpace ℝ κ => ∑ j, X i j * w j - ξ i)
      (∑ j, X i j • (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ κ →L[ℝ] ℝ)) w := fun i =>
    (HasFDerivAt.fun_sum fun j _ => (hp j).const_mul (X i j)).sub_const _
  have h2 := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hl _).comp_hasFDerivAt w (h1 i)).add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hr _).comp_hasFDerivAt w (hp j))
  refine h2.congr_fderiv ?_
  ext x
  rw [toDual_apply_apply, inner_sum]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    PiLp.proj_apply, smul_eq_mul, gradF, add_mul, Finset.sum_add_distrib]
  congr 1
  have e : ∀ j, (∑ i, X i j * dualV X lp ξ w i) * x j = x j * ∑ i, X i j * dualV X lp ξ w i := fun j => mul_comm _ _
  simp only [e]
  exact BENP.swap (X := X) (fun i => dualV X lp ξ w i) (fun j => x j)

/-! ### The constants -/

/-- **Constants for all sizes `n = αp`.** -/
def mkQ {μ c₃ c₄ α : ℝ} (hμ : 0 < μ) (h3 : 0 ≤ c₃) (h4 : 0 ≤ c₄) (hα : 0 < α) {n p : ℕ} (hn : 1 ≤ n)
    (hnp : (n : ℝ) = α * p) : Est.Consts (Fin n) (Fin p) where
  μ := μ
  c₃ := c₃
  c₄ := c₄
  π₀ := 1 + α
  φ₁ := 2 + 2 * α
  φ₂ := 2 + 2 * α
  α := α
  hμ := hμ
  hc₃ := h3
  hc₄ := h4
  hπ₀ := by positivity
  hφ₁ := by positivity
  hφ₂ := by positivity
  hα := hα
  hnp := by rw [Fintype.card_fin, Fintype.card_fin]; exact hnp
  hn := by rw [Fintype.card_fin]; exact_mod_cast hn

lemma mkQ_ok {μ c₃ c₄ α : ℝ} (hμ : 0 < μ) (h3 : 0 ≤ c₃) (h4 : 0 ≤ c₄) (hα : 0 < α) {n p : ℕ} (hn : 1 ≤ n)
    (hnp : (n : ℝ) = α * p) : RowData.QOk (mkQ hμ h3 h4 hα hn hnp) where
  hφ₁ := ⟨by simp only [mkQ]; linarith, by simp only [mkQ]; linarith⟩
  hφ₂ := ⟨by simp only [mkQ]; linarith, by simp only [mkQ]; linarith⟩
  hπ₀ := ⟨by simp only [mkQ]; linarith, by simp only [mkQ]; linarith⟩

lemma _root_.FrozenCGMT.BENP.ML.weaken {f : ℝ → ℝ} {μ L μ' L' : ℝ} (h : ML f μ L) (hμ : μ' ≤ μ) (hL : L ≤ L') : ML f μ' L' :=
  ⟨fun a b => (mul_le_mul_of_nonneg_right hμ (sq_nonneg _)).trans (h.mono a b),
    fun a b => (h.lip a b).trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))⟩

lemma ml_lin {lam : ℝ} (h : 0 ≤ lam) : ML (fun x => lam * x) lam lam :=
  ⟨fun a b => le_of_eq (by ring), fun a b => le_of_eq (by rw [← mul_sub, abs_mul, abs_of_nonneg h])⟩

/-! ### The two problems -/

section Inst

variable {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') {T : ℝ} (hT : 0 < T)
  {α : ℝ} (hα : 0 < α) {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n) (hNM : ∀ n, (N n : ℝ) = α * M n)
  (PL : Measure ℝ) [IsProbabilityMeasure PL]
  (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL) (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL)

include hα hN hNM h2 hm4

/-- **The Galerkin problems of `thm:ben-K` at all `K`, with their fixed points.** -/
theorem benFam_exists {lam : ℝ} (hlam : 0 < lam) :
    ∃ D : GalFam ψ (fun x => lam * x) T α PL N M, (∀ K, D.FL K = sideL H hT hlam (Kg := K + 1)) ∧
      ∀ K, D.FR K = sideR H hT hlam (Kg := K + 1) := by
  let Q : ℕ → ∀ n, Est.Consts (Fin (N n)) (Fin (M n)) := fun K n =>
    mkQ (lt_min hlam (one_div_pos.2 H.hA)) (H.c3L_nonneg hT.le (Kg := K + 1)) (H.c4L_nonneg hT.le (Kg := K + 1))
      hα (hN n) (hNM n)
  have HP : ∀ K, PopHyp (Q K 0) (sideL H hT hlam (Kg := K + 1)) (sideR H hT hlam (Kg := K + 1)) PL
      (Measure.dirac ()) := fun K => popHyp H hT hlam (Q K 0) rfl le_rfl le_rfl (mkQ_ok _ _ _ _ _ _) PL h2
  have hS := fun K => popSol_exists (HP K)
  let S := fun K => (hS K).some
  exact ⟨{ Q := Q
           same := fun K n => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
           hα := fun K => rfl
           FL := fun K => sideL H hT hlam
           FR := fun K => sideR H hT hlam
           H := HP
           S := S
           hgL := fun K => rfl
           hgR := fun K => rpair_quad lam hT
           h4L := fun K => hg4L H hT hlam PL hm4
           h4R := fun K => hg4R H hT hlam }, fun K => rfl, fun K => rfl⟩

/-- **The Galerkin problems of `thm:reg` at all `K`, with their fixed points.** -/
theorem regFam_exists {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄) :
    ∃ D : GalFam ψ (iteratedDeriv 1 r) T α PL N M, (∀ K, D.FL K = sideL H hT Hr.inv_pos (Kg := K + 1)) ∧
      ∀ K, D.FR K = sideRreg Hr T H.hA hT (Kg := K + 1) := by
  let Q : ℕ → ∀ n, Est.Consts (Fin (N n)) (Fin (M n)) := fun K n =>
    mkQ (c₃ := max (c3L T B₃' (Kg := K + 1)) (c3R (Kg := K + 1) T B₃))
      (c₄ := max (c4L T B₄' (Kg := K + 1)) (c4R (Kg := K + 1) T B₄))
      (lt_min Hr.inv_pos (one_div_pos.2 H.hA))
      (le_max_of_le_left (H.c3L_nonneg hT.le (Kg := K + 1)))
      (le_max_of_le_left (H.c4L_nonneg hT.le (Kg := K + 1))) hα (hN n) (hNM n)
  have HP : ∀ K, PopHyp (Q K 0) (sideL H hT Hr.inv_pos (Kg := K + 1)) (sideRreg Hr T H.hA hT (Kg := K + 1)) PL
      (Measure.dirac ()) := fun K => popHypReg Hr T H hT (Q K 0) rfl (le_max_left _ _) (le_max_left _ _)
        (le_max_right _ _) (le_max_right _ _) (mkQ_ok _ _ _ _ _ _) PL h2
  have hS := fun K => popSol_exists (HP K)
  let S := fun K => (hS K).some
  exact ⟨{ Q := Q
           same := fun K n => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
           hα := fun K => rfl
           FL := fun K => sideL H hT Hr.inv_pos
           FR := fun K => sideRreg Hr T H.hA hT
           H := HP
           S := S
           hgL := fun K => rfl
           hgR := fun K => rpair_reg (Hr.cont 1 (by norm_num)) hT
           h4L := fun K => hg4L H hT Hr.inv_pos PL hm4
           h4R := fun K => hg4Rreg Hr H hT }, fun K => rfl, fun K => rfl⟩

end Inst

section Thm

variable {ψ lp : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u)
  {T : ℝ} (hT : 0 < T) {α : ℝ} {N M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
  {PL : Measure ℝ} [IsProbabilityMeasure PL] (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL)

include hM hm4

/-- **`thm:ben-ct`**: the gradient flow of `Σ_i ℓ((Xw)_i − ξ_i) + λ|w|²/2` from `0`. -/
theorem ben_ct {lam : ℝ} (hlam : 0 < lam) (D : GalFam ψ (fun x => lam * x) T α PL N M)
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) lp (fun x => lam * x) ω.1 (γ n ω)) :
    CtConcl hT D (fun n ω => trW hT (IsGF.cont ω.1 (hγ n ω)))
      (fun n ω => trW hT ((dualV_contDiff (X := Xm ω) ω.1 (H.lp_contDiff hlp)).continuous.comp
        (IsGF.cont ω.1 (hγ n ω)))) (fun n ω j => γ n ω T j) :=
  D.ct hM hT H hlp (μ := min lam (1 / A)) (L := max lam κ') (lt_min hlam (one_div_pos.2 H.hA))
    (lt_max_of_lt_left hlam) (H.ml.weaken (min_le_right _ _) (le_max_right _ _))
    ((ml_lin hlam.le).weaken (min_le_left _ _) (le_max_left _ _)) (contDiff_const.mul contDiff_id) (norm4 hm4) γ hγ

/-- **`thm:reg`, continuous time**: the gradient flow of `Σ_i ℓ((Xw)_i − ξ_i) + Σ_j r(w_j)` from `0`, with
`μ = min(m_r, 1/A)`. -/
theorem reg_ct {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄)
    (D : GalFam ψ (iteratedDeriv 1 r) T α PL N M)
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) lp (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    CtConcl hT D (fun n ω => trW hT (IsGF.cont ω.1 (hγ n ω)))
      (fun n ω => trW hT ((dualV_contDiff (X := Xm ω) ω.1 (H.lp_contDiff hlp)).continuous.comp
        (IsGF.cont ω.1 (hγ n ω)))) (fun n ω j => γ n ω T j) :=
  D.ct hM hT H hlp (μ := min (1 / Ar) (1 / A)) (L := max Mr κ') (lt_min Hr.inv_pos (one_div_pos.2 H.hA))
    (lt_max_of_lt_left Hr.κ_pos) (H.ml.weaken (min_le_right _ _) (le_max_right _ _))
    (Hr.ml.weaken (min_le_left _ _) (le_max_left _ _)) (Hr.cd1.of_le (by norm_num)) (norm4 hm4) γ hγ

end Thm

end FrozenCGMT.BENRow
