/-
**Parametric `L`-rows of the Galerkin BEN action for general losses `ℓ(z; y)`**
(`prop:reg-bd` and fixed-`K` `thm:reg` with general per-row conjugates `ψ(ξ, ·)`).

Generalises `BEN/RowL` from residual losses `ψ*(v) − ξ v` (one fixed `ψ*`, scalar label `ξ ∈ ℝ`) to an
arbitrary topological input space `Ξ` and a parametric family of conjugate losses `ψ : Ξ → ℝ → ℝ`
satisfying `PsiHyp (ψ ξ) A κ B₃ B₄` uniformly in `ξ`, with jointly continuous `ψ`, `ψ'`, `ψ''`.

* `PsiFamHyp`: uniform `PsiHyp` bounds + joint continuity of `ψ, ψ', ψ''`.
* `sideLGen`: the parametric `L`-row side with `f^L(ξ, y) = ∫₀ᵀ [ψ(ξ, V₂) − ψ(ξ, V₁)] dt`.
* `regLGen`: `(A1)`–`(A3)` with the exact same `c3L`, `c4L`, `μ = min(lam, 1/A)` and `J_L`.
* `popHypRegGen`, `regGen_exists`, `regGen_concl`, `regGen_unique`: `prop:reg-bd` and fixed-`K` `thm:reg`
  (existence, uniqueness, and full `PopSol.concl`) for arbitrary parametric conjugate losses `ψ(ξ, ·)`.
-/
import FrozenCGMT.BEN.Full

open MeasureTheory intervalIntegral RealInnerProductSpace Polynomial Matrix FrozenCGMT.Bridge

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

variable {Kg : ℕ}

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

/-! ### Parametric conjugate family -/

/-- A family `ψ : Ξ → ℝ → ℝ` satisfying `PsiHyp (ψ ξ) A κ B₃ B₄` uniformly in `ξ ∈ Ξ`, with
jointly continuous `ψ`, `ψ'`, and `ψ''`. -/
structure PsiFamHyp {Ξ : Type*} [TopologicalSpace Ξ] (ψ : Ξ → ℝ → ℝ) (A κ B₃ B₄ : ℝ) : Prop where
  hA : 0 < A
  hκ : 0 < κ
  pt : ∀ ξ, PsiHyp (ψ ξ) A κ B₃ B₄
  c0 : Continuous fun p : Ξ × ℝ => ψ p.1 p.2
  c1 : Continuous fun p : Ξ × ℝ => iteratedDeriv 1 (ψ p.1) p.2
  c2 : Continuous fun p : Ξ × ℝ => iteratedDeriv 2 (ψ p.1) p.2

section SideGen

variable {Ξ : Type*} [TopologicalSpace Ξ] {ψ : Ξ → ℝ → ℝ} {A κ B₃ B₄ : ℝ}
  (H : PsiFamHyp ψ A κ B₃ B₄) {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)

private lemma continuous_G_param {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {h : Ξ → ℝ → ℝ} (hh : Continuous fun p : Ξ × ℝ => h p.1 p.2)
    {Φ : ℝ → EB} (hΦ : Continuous Φ) {A₀ : ℝ → F} (hA₀ : Continuous A₀) :
    Continuous fun p : Ξ × EB => G (h p.1) Φ A₀ p.2 := by
  have hc : Continuous fun q : (Ξ × EB) × ℝ => h q.1.1 ⟪Φ q.2, q.1.2⟫ • A₀ q.2 := by
    have h1 : Continuous fun q : (Ξ × EB) × ℝ => (q.1.1, ⟪Φ q.2, q.1.2⟫) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((hΦ.comp continuous_snd).inner (continuous_snd.comp continuous_fst))
    exact (hh.comp h1).smul (hA₀.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1

/-- **The parametric `L`-row side** with objective `f^L(ξ, y) = ∫₀ᵀ [ψ(ξ, V₂) − ψ(ξ, V₁)] dt`. -/
noncomputable def sideLGen : RowSide Ξ Ib where
  μ := min lam (1 / A)
  hμ := lt_min hlam (one_div_pos.2 H.hA)
  J := Jd sL
  hJ v := (norm_Jd sL_sq v).le
  hJJ := Jd_Jd sL_sq
  S := 0
  g ξ := gL (ψ ξ) T 0
  hdiff ξ := ((H.pt ξ).contDiff_gL T 0).differentiable (by norm_num)
  hcont := by
    have h1 := continuous_G_param (h := fun ξ => iteratedDeriv 1 (ψ ξ)) H.c1
      (continuous_Phi (Kg := Kg) T Sum.inr) (continuous_Phi (Kg := Kg) T Sum.inr)
    have h2 := continuous_G_param (h := fun ξ => iteratedDeriv 1 (ψ ξ)) H.c1
      (continuous_Phi (Kg := Kg) T Sum.inl) (continuous_Phi (Kg := Kg) T Sum.inl)
    have : (fun p : Ξ × EB => gL (ψ p.1) T 0 p.2) =
        fun p => T • (G (iteratedDeriv 1 (ψ p.1)) (Phi T Sum.inr) (Phi T Sum.inr) p.2 -
          G (iteratedDeriv 1 (ψ p.1)) (Phi T Sum.inl) (Phi T Sum.inl) p.2) := by
      funext p; simp [gL, Dk]
    rw [this]
    exact (h1.sub h2).const_smul T
  hdcont := by
    have h1 := continuous_G_param (h := fun ξ => iteratedDeriv 2 (ψ ξ)) H.c2
      (continuous_Phi (Kg := Kg) T Sum.inr)
      (continuous_up (continuous_Phi (Kg := Kg) T Sum.inr) (continuous_Phi (Kg := Kg) T Sum.inr))
    have h2 := continuous_G_param (h := fun ξ => iteratedDeriv 2 (ψ ξ)) H.c2
      (continuous_Phi (Kg := Kg) T Sum.inl)
      (continuous_up (continuous_Phi (Kg := Kg) T Sum.inl) (continuous_Phi (Kg := Kg) T Sum.inl))
    have : (fun p : Ξ × EB => fderiv ℝ (gL (ψ p.1) T 0) p.2) =
        fun p => T • (G (iteratedDeriv 2 (ψ p.1)) (Phi T Sum.inr)
            (up (Phi T Sum.inr) (Phi T Sum.inr)) p.2 -
          G (iteratedDeriv 2 (ψ p.1)) (Phi T Sum.inl)
            (up (Phi T Sum.inl) (Phi T Sum.inl)) p.2) := by
      funext p; rw [(H.pt p.1).fderiv_gL T 0]; rfl
    rw [this]
    exact (h1.sub h2).const_smul T
  hpos ξ y w := by
    simp only [zero_apply, add_zero]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      ((H.pt ξ).hposL T hT 0 y w)
  f ξ := fL (ψ ξ) T 0
  hfcont := by
    have h1 := continuous_G_param (h := ψ) H.c0 (continuous_Phi (Kg := Kg) T Sum.inr)
      (A₀ := fun _ => (1 : ℝ)) continuous_const
    have h2 := continuous_G_param (h := ψ) H.c0 (continuous_Phi (Kg := Kg) T Sum.inl)
      (A₀ := fun _ => (1 : ℝ)) continuous_const
    have : (fun p : Ξ × EB => fL (ψ p.1) T 0 p.2) =
        fun p => T * (G (ψ p.1) (Phi T Sum.inr) (fun _ => (1 : ℝ)) p.2 -
          G (ψ p.1) (Phi T Sum.inl) (fun _ => (1 : ℝ)) p.2) := by
      funext p; simp [fL]
    rw [this]
    exact continuous_const.mul (h1.sub h2)

/-- **(A1)–(A3) for the parametric `L`-rows**, with the exact same constants `c3L`, `c4L`. -/
theorem regLGen {c₃ c₄ : ℝ} (h3 : c3L T B₃ (Kg := Kg) ≤ c₃) (h4 : c4L T B₄ (Kg := Kg) ≤ c₄) :
    Bridge.RowReg (sideLGen H hT hlam (Kg := Kg)) c₃ c₄ where
  hS := rfl
  hc ξ := (H.pt ξ).contDiff_gL T 0
  hsym ξ y v w := (H.pt ξ).hsym T 0 y v w
  hgrad ξ y := (H.pt ξ).hgrad T 0 y
  hpf ξ := (H.pt ξ).pfL T 0
  h3 ξ y := ((H.pt ξ).h3 T hT.le 0 y).trans h3
  h4 ξ y := ((H.pt ξ).h4 T hT.le 0 y).trans h4

/-- `‖g^L(ξ, 0)‖ ≤ C_K · |ψ'(ξ, 0)|`. -/
lemma norm_gLGen_zero_le (ξ : Ξ) :
    ‖(sideLGen H hT hlam (Kg := Kg)).g ξ 0‖ ≤
      T * (‖∫ s in (0 : ℝ)..1, Phi (Kg := Kg) T Sum.inr s‖ +
        ‖∫ s in (0 : ℝ)..1, Phi (Kg := Kg) T Sum.inl s‖) * |iteratedDeriv 1 (ψ ξ) 0| := by
  have e : (sideLGen H hT hlam (Kg := Kg)).g ξ 0 =
      (T * iteratedDeriv 1 (ψ ξ) 0) •
        ((∫ s in (0 : ℝ)..1, Phi (Kg := Kg) T Sum.inr s) -
          ∫ s in (0 : ℝ)..1, Phi (Kg := Kg) T Sum.inl s) := by
    simp only [sideLGen, gL, Dk, G, inner_zero_right, zero_smul, add_zero,
      intervalIntegral.integral_smul, ← smul_sub, smul_smul]
  rw [e, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hT]
  calc T * |iteratedDeriv 1 (ψ ξ) 0| *
        ‖(∫ s in (0 : ℝ)..1, Phi (Kg := Kg) T Sum.inr s) -
          ∫ s in (0 : ℝ)..1, Phi (Kg := Kg) T Sum.inl s‖
      ≤ T * |iteratedDeriv 1 (ψ ξ) 0| *
        (‖∫ s in (0 : ℝ)..1, Phi (Kg := Kg) T Sum.inr s‖ +
          ‖∫ s in (0 : ℝ)..1, Phi (Kg := Kg) T Sum.inl s‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ = _ := by ring

/-- Moment bound for `‖g^L(ξ, 0)‖^p` from `|ψ'(ξ, 0)|^p`. -/
lemma integrable_gLGen_zero_pow [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    {PL : Measure Ξ} (p : ℕ)
    (hp : Integrable (fun ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ p) PL) :
    Integrable (fun ξ => ‖(sideLGen H hT hlam (Kg := Kg)).g ξ 0‖ ^ p) PL := by
  set C := T * (‖∫ s in (0 : ℝ)..1, Phi (Kg := Kg) T Sum.inr s‖ +
    ‖∫ s in (0 : ℝ)..1, Phi (Kg := Kg) T Sum.inl s‖)
  have hC : 0 ≤ C := by positivity
  have hcont : Continuous fun ξ : Ξ => ‖(sideLGen H hT hlam (Kg := Kg)).g ξ 0‖ ^ p :=
    ((sideLGen H hT hlam (Kg := Kg)).hcont.comp (continuous_id.prodMk continuous_const)).norm.pow p
  refine (hp.const_mul (C ^ p)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) p), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_gLGen_zero_le H hT hlam ξ) p

/-- Quadratic growth `FGrowth` for `sideLGen` under `ψ(·, 0) ∈ L²(PL)` and `|ψ'(·, 0)|⁴ ∈ L¹(PL)`. -/
theorem growthLGen [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
    (PL : Measure Ξ) [IsProbabilityMeasure PL]
    (h0 : MemLp (fun ξ => ψ ξ 0) 2 PL)
    (h1 : Integrable (fun ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ 4) PL) :
    FGrowth (sideLGen H hT hlam (Kg := Kg)) PL := by
  obtain ⟨Mr, hMr0, hMr⟩ := PsiHyp.exists_M (Kg := Kg) T (Sum.inr : Fin Kg → Ib)
  obtain ⟨Ml, hMl0, hMl⟩ := PsiHyp.exists_M (Kg := Kg) T (Sum.inl : Fin Kg → Ib)
  set M := max Mr Ml
  have hM0 : 0 ≤ M := hMr0.trans (le_max_left _ _)
  have hM : ∀ (ι : Fin Kg → Ib), (ι = Sum.inr ∨ ι = Sum.inl) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Phi T ι s‖ ≤ M := fun ι hι s hs => by
    rcases hι with rfl | rfl
    · exact (hMr s hs).trans (le_max_left _ _)
    · exact (hMl s hs).trans (le_max_right _ _)
  have hG : ∀ (ξ : Ξ) (ι : Fin Kg → Ib), (ι = Sum.inr ∨ ι = Sum.inl) → ∀ y : EB,
      |G (ψ ξ) (Phi T ι) (fun _ => (1 : ℝ)) y| ≤
        |ψ ξ 0| + |iteratedDeriv 1 (ψ ξ) 0| ^ 2 / 2 + (M ^ 2 / 2 + κ * M ^ 2) * ‖y‖ ^ 2 := by
    intro ξ ι hι y
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖ψ ξ ⟪Phi T ι s, y⟫ • (1 : ℝ)‖ ≤
          |ψ ξ 0| + |iteratedDeriv 1 (ψ ξ) 0| ^ 2 / 2 + (M ^ 2 / 2 + κ * M ^ 2) * ‖y‖ ^ 2 := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hb : |⟪Phi T ι s, y⟫| ≤ M * ‖y‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM ι hι s (Set.Ioc_subset_Icc_self hs))
          (norm_nonneg y))
      rw [smul_eq_mul, mul_one, Real.norm_eq_abs]
      refine ((H.pt ξ).growth _).trans ?_
      have hsq : ⟪Phi T ι s, y⟫ ^ 2 ≤ M ^ 2 * ‖y‖ ^ 2 := by
        rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have hlin : |iteratedDeriv 1 (ψ ξ) 0| * |⟪Phi T ι s, y⟫| ≤
          |iteratedDeriv 1 (ψ ξ) 0| ^ 2 / 2 + M ^ 2 * ‖y‖ ^ 2 / 2 := by
        have h1' : |iteratedDeriv 1 (ψ ξ) 0| * |⟪Phi T ι s, y⟫| ≤
            |iteratedDeriv 1 (ψ ξ) 0| * (M * ‖y‖) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        nlinarith [sq_nonneg (|iteratedDeriv 1 (ψ ξ) 0| - M * ‖y‖)]
      have hq : κ * ⟪Phi T ι s, y⟫ ^ 2 ≤ κ * M ^ 2 * ‖y‖ ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq H.hκ.le
      linarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    simpa [G] using this
  set c := max (2 * T) (2 * T * (M ^ 2 / 2 + κ * M ^ 2))
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c, hc0, fun ξ => |ψ ξ 0| + |iteratedDeriv 1 (ψ ξ) 0| ^ 2 / 2, ?_, fun ξ y => ?_⟩
  · have hm1 : MemLp (fun ξ => |ψ ξ 0|) 2 PL := by
      simpa only [Real.norm_eq_abs] using h0.norm
    have hm2 : MemLp (fun ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ 2 / 2) 2 PL := by
      have hcont1 : Continuous fun ξ : Ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ 2 / 2 :=
        ((H.c1.comp (continuous_id.prodMk continuous_const)).abs.pow 2).div_const 2
      refine (memLp_two_iff_integrable_sq hcont1.aestronglyMeasurable).2 ?_
      exact (h1.div_const 4).congr (Filter.Eventually.of_forall fun ξ => by ring)
    exact hm1.add hm2
  · have hr := hG ξ Sum.inr (Or.inl rfl) y
    have hl := hG ξ Sum.inl (Or.inr rfl) y
    have hf : |(sideLGen H hT hlam (Kg := Kg)).f ξ y| =
        T * |G (ψ ξ) (Phi T Sum.inr) (fun _ => (1 : ℝ)) y -
          G (ψ ξ) (Phi T Sum.inl) (fun _ => (1 : ℝ)) y| := by
      simp [sideLGen, fL, abs_mul, abs_of_pos hT]
    rw [hf]
    have hab : |G (ψ ξ) (Phi T Sum.inr) (fun _ => (1 : ℝ)) y -
        G (ψ ξ) (Phi T Sum.inl) (fun _ => (1 : ℝ)) y| ≤
        2 * (|ψ ξ 0| + |iteratedDeriv 1 (ψ ξ) 0| ^ 2 / 2) +
          2 * (M ^ 2 / 2 + κ * M ^ 2) * ‖y‖ ^ 2 := by
      have := (abs_sub _ _).trans (add_le_add hr hl); linarith
    have h1' : 2 * T ≤ c := le_max_left _ _
    have h2' : 2 * T * (M ^ 2 / 2 + κ * M ^ 2) ≤ c := le_max_right _ _
    have hp1 : 0 ≤ |ψ ξ 0| + |iteratedDeriv 1 (ψ ξ) 0| ^ 2 / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hab hT.le, mul_le_mul_of_nonneg_right h1' hp1,
      mul_le_mul_of_nonneg_right h2' (sq_nonneg ‖y‖)]

end SideGen

/-! ### `prop:reg-bd` and fixed-`K` `thm:reg` for parametric losses -/

section PopGen

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
  {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄) (T : ℝ)
  {ψ : Ξ → ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiFamHyp ψ A κ' B₃' B₄') (hT : 0 < T)

/-- **`prop:reg-bd` / `PopHyp` for parametric `L`-rows `ψ(ξ, ·)` and strongly convex `r`.** -/
theorem popHypRegGen (Q : Est.Consts ι κ) (hμ : Q.μ = min (1 / Ar) (1 / A))
    (h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄)
    (h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
    (PL : Measure Ξ) [IsProbabilityMeasure PL]
    (h2 : Integrable (fun ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ 2) PL) :
    PopHyp Q (sideLGen H hT Hr.inv_pos (Kg := Kg)) (sideRreg Hr T H.hA hT (Kg := Kg)) PL (Measure.dirac ()) where
  regL := regLGen H hT Hr.inv_pos h3L h4L
  regR := regRreg Hr T H.hA hT h3R h4R
  hμL := hμ.symm
  hμR := hμ.symm
  hJ := Jd_sR
  probL := inferInstance
  probR := inferInstance
  hgL := integrable_gLGen_zero_pow H hT Hr.inv_pos 2 h2
  hgR := integrable_const (‖gReg (Kg := Kg) r T 0‖ ^ 2)
  hQ := hQ

/-- **Existence of the population fixed point** for parametric `L`-rows `ψ(ξ, ·)` and strongly convex `r`. -/
theorem regGen_exists (Q : Est.Consts ι κ) (hμ : Q.μ = min (1 / Ar) (1 / A))
    (h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄)
    (h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
    (PL : Measure Ξ) [IsProbabilityMeasure PL]
    (h2 : Integrable (fun ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ 2) PL) :
    Nonempty (PopSol Q (sideLGen H hT Hr.inv_pos (Kg := Kg))
      (sideRreg Hr T H.hA hT (Kg := Kg)) PL (Measure.dirac ())) :=
  popSol_exists (popHypRegGen Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2)

/-- **All fixed-`K` conclusions (`Concl`: order parameters, row laws, value, `thm:obs`, `cor:obs-smooth`)**
for parametric `L`-rows `ψ(ξ, ·)` and strongly convex `r`. -/
theorem regGen_concl [Nonempty Ib] [Nonempty ι] [Nonempty κ] (Q : Est.Consts ι κ)
    (hμ : Q.μ = min (1 / Ar) (1 / A))
    (h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄)
    (h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
    (PL : Measure Ξ) [IsProbabilityMeasure PL]
    (h0 : MemLp (fun ξ => ψ ξ 0) 2 PL)
    (h2 : Integrable (fun ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ 2) PL)
    (h4 : Integrable (fun ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ 4) PL)
    (S : PopSol Q (sideLGen H hT Hr.inv_pos (Kg := Kg))
      (sideRreg Hr T H.hA hT (Kg := Kg)) PL (Measure.dirac ()))
    (w₀ : (ι → Ξ) × (κ → Unit)) :
    Concl (S.family (popHypRegGen Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2) w₀) PL (Measure.dirac ()) :=
  S.concl (popHypRegGen Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2)
    (integrable_gLGen_zero_pow H hT Hr.inv_pos 4 h4)
    (integrable_const (‖gReg (Kg := Kg) r T 0‖ ^ 4))
    (growthLGen H hT Hr.inv_pos PL h0 h4)
    (growthReg (H.pt (w₀.1 (Classical.arbitrary ι))) hT Hr) w₀

/-- **Uniqueness of the fixed point** (`cor:fp-unique`) for parametric `L`-rows `ψ(ξ, ·)` and strongly convex `r`. -/
theorem regGen_unique [Nonempty Ib] [Nonempty ι] [Nonempty κ] (Q : Est.Consts ι κ)
    (hμ : Q.μ = min (1 / Ar) (1 / A))
    (h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄)
    (h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
    (PL : Measure Ξ) [IsProbabilityMeasure PL]
    (h2 : Integrable (fun ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ 2) PL)
    (h4 : Integrable (fun ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ 4) PL)
    (S S' : PopSol Q (sideLGen H hT Hr.inv_pos (Kg := Kg))
      (sideRreg Hr T H.hA hT (Kg := Kg)) PL (Measure.dirac ())) :
    S.QL = S'.QL ∧ S.QR = S'.QR ∧ S.tL = S'.tL ∧ S.tR = S'.tR :=
  S.unique S' (popHypRegGen Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2)
    (integrable_gLGen_zero_pow H hT Hr.inv_pos 4 h4)
    (integrable_const (‖gReg (Kg := Kg) r T 0‖ ^ 4))

end PopGen

end FrozenCGMT.BENRow
