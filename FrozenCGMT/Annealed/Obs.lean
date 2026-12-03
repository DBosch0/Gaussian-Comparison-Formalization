/-
**`thm:obs` in the paper's form**: with expectations over the row inputs, `X` and `ψ`, and for every `s ∈ [0,1]`,

  `|E ζ(x_s; w) − E ζ(x_0; w)| ≤ C (M₁ + √n M₂)`   (`obs_ann`),

where `M₁⁴ ≥ sup_s E‖∇ζ(x_s)‖⁴`, `M₂² ≥ sup_s E‖∇²ζ(x_s)‖²`, and `ζ = ζ(x; w)` depends on the row inputs.
For fixed `w`, the change is at most `∫₀ˢ |E_g RHS_t| dt` (`ftc_lint`). Tonelli's theorem exchanges `∫dt` and `E_w`. Then
Hölder is used on the product space (`holder_ann`), with the annealed bounds of `Annealed/Dev`.
-/
import FrozenCGMT.Annealed.Dev

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts fro)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Annealed

/-- A continuous function on `[0,s]` with derivative `f'` inside changes by at most `∫|f'|` (possibly `∞`). -/
lemma ftc_lint {f f' : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hc : ContinuousOn f (Set.Icc 0 s))
    (hd : ∀ t ∈ Set.Ioo 0 s, HasDerivAt f (f' t) t) : ‖f s - f 0‖ₑ ≤ ∫⁻ t in Set.Ioo 0 s, ‖f' t‖ₑ := by
  by_cases htop : ∫⁻ t in Set.Ioo 0 s, ‖f' t‖ₑ = ⊤
  · rw [htop]; exact le_top
  have hm : AEStronglyMeasurable f' (volume.restrict (Set.Ioo 0 s)) := by
    refine (measurable_deriv f).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hd t ht).deriv
  have hi : IntegrableOn f' (Set.Ioo 0 s) := ⟨hm, lt_top_iff_ne_top.2 htop⟩
  have hi' : IntervalIntegrable f' volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs).2 hi
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hc hd hi', intervalIntegral.integral_of_le hs,
    integral_Ioc_eq_integral_Ioo]
  exact eNorm_integral_le_lintegral_eNorm _

/-- **Tonelli step**: conditional increments bounded by `∫₀ˢ E b_t dt`, and `E E b_t ≤ C` for every `t`. -/
lemma tonelli_step {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G] (P : Measure Ω) (ν : Measure G)
    [SFinite P] [SFinite ν] {d : Ω → ℝ} {b : ℝ → Ω × G → ℝ≥0∞} (hb : Measurable fun q : ℝ × (Ω × G) => b q.1 q.2)
    {s C : ℝ} (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (hd : ∀ w, ‖d w‖ₑ ≤ ∫⁻ t in Set.Ioo 0 s, ∫⁻ g, b t (w, g) ∂ν)
    (hB : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∫⁻ p, b t p ∂(P.prod ν) ≤ ENNReal.ofReal C) : |∫ w, d w ∂P| ≤ C := by
  have h1 : Measurable fun r : (Ω × ℝ) × G => (r.1.2, (r.1.1, r.2)) := by fun_prop
  have hswap : Measurable fun q : Ω × ℝ => ∫⁻ g, b q.2 (q.1, g) ∂ν := (hb.comp h1).lintegral_prod_right'
  have key : ‖∫ w, d w ∂P‖ₑ ≤ ENNReal.ofReal C := by
    calc ‖∫ w, d w ∂P‖ₑ ≤ ∫⁻ w, ‖d w‖ₑ ∂P := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ w, (∫⁻ t in Set.Ioo 0 s, ∫⁻ g, b t (w, g) ∂ν) ∂P := lintegral_mono hd
      _ = ∫⁻ t in Set.Ioo 0 s, (∫⁻ w, (∫⁻ g, b t (w, g) ∂ν) ∂P) := lintegral_lintegral_swap hswap.aemeasurable
      _ = ∫⁻ t in Set.Ioo 0 s, (∫⁻ p, b t p ∂(P.prod ν)) := by
          refine lintegral_congr fun t => ?_
          have hmt : Measurable fun p : Ω × G => b t p := hb.comp measurable_prodMk_left
          exact (lintegral_prod _ hmt.aemeasurable).symm
      _ ≤ ∫⁻ _ in Set.Ioo 0 s, ENNReal.ofReal C :=
          setLIntegral_mono measurable_const fun t ht => hB t ⟨ht.1, ht.2.trans_le hs1⟩
      _ = ENNReal.ofReal C * ENNReal.ofReal s := by rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
      _ ≤ ENNReal.ofReal C := by
          refine mul_le_of_le_one_right' ?_
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs1
  rw [Real.eNorm_eq_ofReal_abs] at key
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 key

section Holder

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Cauchy–Schwarz. -/
lemma cs_int {f g : Ω → ℝ} (mf : AEStronglyMeasurable f μ) (mg : AEStronglyMeasurable g μ)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) (hf : Integrable (fun x => f x ^ 2) μ)
    (hg : Integrable (fun x => g x ^ 2) μ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfA : ∫ x, f x ^ 2 ∂μ ≤ A ^ 2) (hgB : ∫ x, g x ^ 2 ∂μ ≤ B ^ 2) :
    Integrable (fun x => f x * g x) μ ∧ ∫ x, f x * g x ∂μ ≤ A * B := by
  have Lf : MemLp f 2 μ := (memLp_two_iff_integrable_sq mf).2 hf
  have Lg : MemLp g 2 μ := (memLp_two_iff_integrable_sq mg).2 hg
  refine ⟨Lf.integrable_mul Lg, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall f0) (Filter.Eventually.of_forall g0) (by simpa using Lf) (by simpa using Lg)
  simp only [Real.rpow_two] at h
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  refine h.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) hA)
  · exact (Real.sqrt_le_sqrt hfA).trans_eq (Real.sqrt_sq hA)
  · exact (Real.sqrt_le_sqrt hgB).trans_eq (Real.sqrt_sq hB)

/-- **Hölder for the six terms of `prop:O1`** (`abs_rhs_loc`). -/
theorem holder_ann [IsProbabilityMeasure μ] {gg hh Z a b : Ω → ℝ} (mg : AEStronglyMeasurable gg μ)
    (mh : AEStronglyMeasurable hh μ) (mZ : AEStronglyMeasurable Z μ) (ma : AEStronglyMeasurable a μ)
    (mb : AEStronglyMeasurable b μ) (g0 : ∀ x, 0 ≤ gg x) (h0 : ∀ x, 0 ≤ hh x) (Z0 : ∀ x, 0 ≤ Z x)
    (a0 : ∀ x, 0 ≤ a x) (b0 : ∀ x, 0 ≤ b x) {M₁ M₂ M D c₁ c₂ r : ℝ} (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (k1 : 0 ≤ c₁) (k2 : 0 ≤ c₂) (hr : 1 ≤ r)
    (ig : Integrable (fun x => gg x ^ 4) μ) (eg : ∫ x, gg x ^ 4 ∂μ ≤ M₁ ^ 4)
    (ih : Integrable (fun x => hh x ^ 2) μ) (eh : ∫ x, hh x ^ 2 ∂μ ≤ M₂ ^ 2)
    (iZ : Integrable (fun x => Z x ^ 4) μ) (eZ : ∫ x, Z x ^ 4 ∂μ ≤ M ^ 4)
    (ia : Integrable (fun x => a x ^ 2) μ) (ea : ∫ x, a x ^ 2 ∂μ ≤ (D * r⁻¹) ^ 2)
    (ib : Integrable (fun x => b x ^ 2) μ) (eb : ∫ x, b x ^ 2 ∂μ ≤ (D * r⁻¹) ^ 2) :
    Integrable (fun x => c₁ * ((gg x + hh x) * Z x ^ 2) + c₂ * (r * (gg x * Z x * a x) +
        r ^ 2 * (hh x * b x) + r * (gg x * b x))) μ ∧
      ∫ x, (c₁ * ((gg x + hh x) * Z x ^ 2) + c₂ * (r * (gg x * Z x * a x) + r ^ 2 * (hh x * b x) +
        r * (gg x * b x))) ∂μ ≤ (c₁ * M ^ 2 + c₂ * (M * D + D + D)) * (M₁ + r * M₂) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hDs : 0 ≤ D * r⁻¹ := by positivity
  have p4 : ∀ t : ℝ, (t ^ 2) ^ 2 = t ^ 4 := fun t => by ring
  have ig4 : Integrable (fun x => (gg x ^ 2) ^ 2) μ := by simpa only [p4] using ig
  have iZ4 : Integrable (fun x => (Z x ^ 2) ^ 2) μ := by simpa only [p4] using iZ
  have eg4 : ∫ x, (gg x ^ 2) ^ 2 ∂μ ≤ (M₁ ^ 2) ^ 2 := by simpa only [p4] using eg
  have eZ4 : ∫ x, (Z x ^ 2) ^ 2 ∂μ ≤ (M ^ 2) ^ 2 := by simpa only [p4] using eZ
  obtain ⟨ig2, eg2⟩ := cs_int (mg.pow 2) (aestronglyMeasurable_const (b := (1:ℝ))) (fun _ => sq_nonneg _)
    (fun _ => zero_le_one) ig4 (by simp) (sq_nonneg M₁) zero_le_one eg4 (by simp)
  simp only [mul_one] at ig2 eg2
  obtain ⟨igZ, egZ⟩ := cs_int (mg.pow 2) (mZ.pow 2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) ig4 iZ4
    (sq_nonneg M₁) (sq_nonneg M) eg4 eZ4
  have igZ' : Integrable (fun x => (gg x * Z x) ^ 2) μ := by
    simpa only [mul_pow, Pi.pow_apply] using igZ
  have egZ' : ∫ x, (gg x * Z x) ^ 2 ∂μ ≤ (M₁ * M) ^ 2 := by
    simpa only [mul_pow, Pi.pow_apply] using egZ
  obtain ⟨n1, i1⟩ := cs_int mg (mZ.pow 2) g0 (fun _ => sq_nonneg _) ig2 iZ4 hM1 (sq_nonneg M) eg2 eZ4
  obtain ⟨n2, i2⟩ := cs_int mh (mZ.pow 2) h0 (fun _ => sq_nonneg _) ih iZ4 hM2 (sq_nonneg M) eh eZ4
  obtain ⟨n3, i3⟩ := cs_int (mg.mul mZ) ma (fun x => mul_nonneg (g0 x) (Z0 x)) a0 igZ' ia
    (mul_nonneg hM1 hM) hDs egZ' ea
  obtain ⟨n4, i4⟩ := cs_int mh mb h0 b0 ih ib hM2 hDs eh eb
  obtain ⟨n5, i5⟩ := cs_int mg mb g0 b0 ig2 ib hM1 hDs eg2 eb
  simp only [Pi.mul_apply, Pi.pow_apply] at n1 n2 n3 i1 i2 i3
  have e0 : ∀ x, c₁ * ((gg x + hh x) * Z x ^ 2) = c₁ * (gg x * Z x ^ 2 + hh x * Z x ^ 2) := fun x => by ring
  simp only [e0]
  have hA : Integrable (fun x => c₁ * (gg x * Z x ^ 2 + hh x * Z x ^ 2)) μ := (n1.add n2).const_mul _
  have hB1 : Integrable (fun x => r * (gg x * Z x * a x)) μ := n3.const_mul _
  have hB2 : Integrable (fun x => r ^ 2 * (hh x * b x)) μ := n4.const_mul _
  have hB3 : Integrable (fun x => r * (gg x * b x)) μ := n5.const_mul _
  have hB12 : Integrable (fun x => r * (gg x * Z x * a x) + r ^ 2 * (hh x * b x)) μ := hB1.add hB2
  have hBB : Integrable (fun x => c₂ * (r * (gg x * Z x * a x) + r ^ 2 * (hh x * b x) + r * (gg x * b x))) μ :=
    (hB12.add hB3).const_mul _
  refine ⟨hA.add hBB, ?_⟩
  rw [integral_add hA hBB, integral_const_mul, integral_const_mul, integral_add n1 n2, integral_add hB12 hB3,
    integral_add hB1 hB2, integral_const_mul, integral_const_mul, integral_const_mul]
  calc _ ≤ c₁ * (M₁ * M ^ 2 + M₂ * M ^ 2) + c₂ * (r * (M₁ * M * (D * r⁻¹)) + r ^ 2 * (M₂ * (D * r⁻¹)) +
        r * (M₁ * (D * r⁻¹))) := by gcongr
    _ = c₁ * M ^ 2 * (M₁ + M₂) + c₂ * (M₁ * (M * D + D) + r * M₂ * D) := by field_simp; ring
    _ ≤ _ := by
        have q1 : M₂ ≤ r * M₂ := le_mul_of_one_le_left hM2 hr
        have q2 : 0 ≤ c₁ * M ^ 2 := by positivity
        have q3 : 0 ≤ c₂ * (M * D) := by positivity
        have q4 : 0 ≤ c₂ * D := by positivity
        have q5 : 0 ≤ r * M₂ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left q1 q2, mul_nonneg q3 q5, mul_nonneg q4 q5, mul_nonneg q4 hM1]

end Holder

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "W" => (ι → ΞL) × (κ → ΞR)
local notation "θs" => Frozen.Core.thS

/-- The observable `ζ(x; w)` is jointly measurable, with its first two derivatives in `x`. -/
structure MeasObs (o : W → Frozen.Obs Sp) : Prop where
  mΦ : Measurable fun p : W × Sp => (o p.1).Φ p.2
  mg : Measurable fun p : W × Sp => ‖(o p.1).gΦ p.2‖
  mH : Measurable fun p : W × Sp => ‖fderiv ℝ (o p.1).gΦ p.2‖

omit [MeasurableSpace ΞL] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR] in
lemma cont_thJ : Continuous fun q : ℝ × (Fin (N + 1) → ℝ) => (θs q.1 q.2 : Frozen.Par N) := by
  unfold Frozen.Core.thS Frozen.Core.th; fun_prop

/-- Joint continuity of `x_t` in `(t, w, g)`. -/
lemma cont_XJ (F : IIDFam Q FL FR Λ N) :
    Continuous fun q : ℝ × (W × (Fin (N + 1) → ℝ)) => (F.m q.2.1).X (θs q.1 q.2.2) := by
  have h1 : Continuous fun q : ℝ × (W × (Fin (N + 1) → ℝ)) => (θs q.1 q.2.2 : Frozen.Par N) :=
    cont_thJ.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have h2 : Continuous fun q : ℝ × (W × (Fin (N + 1) → ℝ)) => (q.2.1, (θs q.1 q.2.2 : Frozen.Par N)) :=
    (continuous_fst.comp continuous_snd).prodMk h1
  exact F.continuous_X.comp h2

lemma cont_GJ (F : IIDFam Q FL FR Λ N) :
    Continuous fun q : ℝ × (W × (Fin (N + 1) → ℝ)) =>
      Gm (ι := ι) (κ := κ) (K := K) (F.m q.2.1) (θs q.1 q.2.2) := by
  have h1 : Continuous fun q : ℝ × (W × (Fin (N + 1) → ℝ)) => (θs q.1 q.2.2 : Frozen.Par N) :=
    cont_thJ.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have h2 : Continuous fun q : ℝ × (W × (Fin (N + 1) → ℝ)) => (q.2.1, (θs q.1 q.2.2 : Frozen.Par N)) :=
    (continuous_fst.comp continuous_snd).prodMk h1
  have h3 := continuous_mat.comp (F.continuous_HiX.comp h2)
  exact h3

/-- The pointwise bound of `abs_rhs_loc`, as a function of `(t, (w, g))`. -/
noncomputable def bnd (F : IIDFam Q FL FR Λ N) (o : W → Frozen.Obs Sp) (t : ℝ)
    (p : W × (Fin (N + 1) → ℝ)) : ℝ :=
  let x := (F.m p.1).X (θs t p.2)
  let G := Gm (ι := ι) (κ := κ) (K := K) (F.m p.1) (θs t p.2)
  cO1 Q K * ((‖(o p.1).gΦ x‖ + ‖fderiv ℝ (o p.1).gΦ x‖) * (1 + ‖x‖ / Q.s) ^ 2) +
    cO2 Q K * (Q.s * (‖(o p.1).gΦ x‖ * (1 + ‖x‖ / Q.s) * eχ F.C₀ G) +
      Q.s ^ 2 * (‖fderiv ℝ (o p.1).gΦ x‖ * eΔ F.C₀ (ofLp x)) +
      Q.s * (‖(o p.1).gΦ x‖ * eΔ F.C₀ (ofLp x)))

lemma abs_RHS_le (F : IIDFam Q FL FR Λ N) (o : W → Frozen.Obs Sp) (t : ℝ) (p : W × (Fin (N + 1) → ℝ)) :
    |(F.m p.1).RHS (o p.1) (θs t p.2)| ≤ bnd F o t p := by
  have h := abs_rhs_loc (F.H p.1) (o p.1) (θs t p.2)
  rw [eχ_eq, eΔ_eq] at h
  exact h

section Meas

variable {o : (ι → ΞL) × (κ → ΞR) → Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))} (ho : MeasObs o)
  (F : IIDFam Q FL FR Λ N)
include ho

lemma meas_wx : Measurable fun q : ℝ × (W × (Fin (N + 1) → ℝ)) => (q.2.1, (F.m q.2.1).X (θs q.1 q.2.2)) :=
  (measurable_fst.comp measurable_snd).prodMk (cont_XJ F).measurable

lemma meas_gg : Measurable fun q : ℝ × (W × (Fin (N + 1) → ℝ)) =>
    ‖(o q.2.1).gΦ ((F.m q.2.1).X (θs q.1 q.2.2))‖ := by
  have h := ho.mg.comp (meas_wx ho F); exact h

lemma meas_hh : Measurable fun q : ℝ × (W × (Fin (N + 1) → ℝ)) =>
    ‖fderiv ℝ (o q.2.1).gΦ ((F.m q.2.1).X (θs q.1 q.2.2))‖ := by
  have h := ho.mH.comp (meas_wx ho F); exact h

lemma meas_ΦJ : Measurable fun q : ℝ × (W × (Fin (N + 1) → ℝ)) =>
    (o q.2.1).Φ ((F.m q.2.1).X (θs q.1 q.2.2)) := by
  have h := ho.mΦ.comp (meas_wx ho F); exact h

lemma meas_bnd : Measurable fun q : ℝ × (W × (Fin (N + 1) → ℝ)) => bnd F o q.1 q.2 := by
  have g1 := meas_gg ho F
  have h1 := meas_hh ho F
  have x1 : Measurable fun q : ℝ × (W × (Fin (N + 1) → ℝ)) => 1 + ‖(F.m q.2.1).X (θs q.1 q.2.2)‖ / Q.s :=
    ((cont_XJ F).norm.div_const _).measurable.const_add _
  have a1 : Measurable fun q : ℝ × (W × (Fin (N + 1) → ℝ)) =>
      eχ F.C₀ (Gm (ι := ι) (κ := κ) (K := K) (F.m q.2.1) (θs q.1 q.2.2)) :=
    ((continuous_eχ F.C₀).comp (cont_GJ F)).measurable
  have b1 : Measurable fun q : ℝ × (W × (Fin (N + 1) → ℝ)) =>
      eΔ F.C₀ (ofLp ((F.m q.2.1).X (θs q.1 q.2.2))) :=
    ((continuous_eΔ F.C₀).comp ((PiLp.continuous_ofLp 2 _).comp (cont_XJ F))).measurable
  unfold bnd
  exact (((g1.add h1).mul (x1.pow_const 2)).const_mul _).add
    ((((((g1.mul x1).mul a1).const_mul _).add ((h1.mul b1).const_mul _)).add ((g1.mul b1).const_mul _)).const_mul _)

end Meas

lemma eχ_nonneg' (F : IIDFam Q FL FR Λ N) (G : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ) : 0 ≤ eχ F.C₀ G :=
  add_nonneg (Est.fro_nonneg _) (mul_nonneg (by positivity) (Est.fro_nonneg _))

lemma eΔ_nonneg' (F : IIDFam Q FL FR Λ N) (x : (ι ⊕ κ) × K → ℝ) : 0 ≤ eΔ F.C₀ x :=
  add_nonneg (Est.fro_nonneg _) (mul_nonneg (by positivity) (Est.fro_nonneg _))

variable (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

/-- The constant of `obs_ann`. It depends only on the scalars of `Q`, the order parameters and the row laws. -/
noncomputable def cObsA (F : IIDFam Q FL FR Λ N) : ℝ :=
  cObs F.C₀ Q K (Real.sqrt (Real.sqrt (MZ PL PR F 2))) (Real.sqrt (CD PL PR F))

/-- **`thm:obs`**, in the paper's form: the expectations are over the row inputs, `X` and `ψ`, and `s ∈ [0,1]` is
arbitrary. The hypotheses `i4`, `i2`, `iΦ` say that the moments exist (polynomial growth in the paper). -/
theorem obs_ann [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {o : W → Frozen.Obs Sp} (ho : MeasObs o) {M₁ M₂ : ℝ} (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (iΦ : ∀ s ∈ Set.Icc (0:ℝ) 1, Integrable (fun p : W × (Fin (N + 1) → ℝ) =>
      (o p.1).Φ ((F.m p.1).X (θs s p.2))) (PA ι κ PL PR N))
    (i4 : ∀ s ∈ Set.Ioo (0:ℝ) 1, Integrable (fun p : W × (Fin (N + 1) → ℝ) =>
      ‖(o p.1).gΦ ((F.m p.1).X (θs s p.2))‖ ^ 4) (PA ι κ PL PR N))
    (h4 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ p, ‖(o p.1).gΦ ((F.m p.1).X (θs s p.2))‖ ^ 4 ∂(PA ι κ PL PR N) ≤ M₁ ^ 4)
    (i2 : ∀ s ∈ Set.Ioo (0:ℝ) 1, Integrable (fun p : W × (Fin (N + 1) → ℝ) =>
      ‖fderiv ℝ (o p.1).gΦ ((F.m p.1).X (θs s p.2))‖ ^ 2) (PA ι κ PL PR N))
    (h2 : ∀ s ∈ Set.Ioo (0:ℝ) 1,
      ∫ p, ‖fderiv ℝ (o p.1).gΦ ((F.m p.1).X (θs s p.2))‖ ^ 2 ∂(PA ι κ PL PR N) ≤ M₂ ^ 2)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |∫ p, (o p.1).Φ ((F.m p.1).X (θs s p.2)) ∂(PA ι κ PL PR N) -
        ∫ p, (o p.1).Φ ((F.m p.1).X (θs 0 p.2)) ∂(PA ι κ PL PR N)| ≤
      cObsA PL PR F * (M₁ + Q.s * M₂) := by
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have hsq : ∀ (Y : ℝ), 0 ≤ Y → (Real.sqrt Y * Q.s⁻¹) ^ 2 = Y / nR := fun Y hY => by
    rw [mul_pow, Real.sq_sqrt hY, sq_s_inv]; rfl
  have e2L : Integrable (fun ξ => g0sq FL ξ ^ 2) PL := by
    refine hg4L.congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [g0sq]; ring
  have e2R : Integrable (fun ς => g0sq FR ς ^ 2) PR := by
    refine hg4R.congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [g0sq]; ring
  have hZ := fun t (ht : t ∈ Set.Icc (0:ℝ) 1) => Zk_ann PL PR F 2 e2L e2R ht
  have hMZ : 0 ≤ MZ PL PR F 2 := (integral_nonneg fun p => by positivity).trans (hZ 0 ⟨le_rfl, zero_le_one⟩).2
  have hCD : 0 ≤ CD PL PR F := by
    have h := (integral_nonneg fun p => sq_nonneg _).trans (eχ_ann PL PR F fp hg4L hg4R ⟨le_rfl, zero_le_one⟩).2
    rw [le_div_iff₀ hn, zero_mul] at h; exact h
  set M := Real.sqrt (Real.sqrt (MZ PL PR F 2)) with hMd
  have hM4 : M ^ 4 = MZ PL PR F 2 := by
    rw [show M ^ 4 = (M ^ 2) ^ 2 by ring, hMd, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hMZ]
  set Ct := cObsA PL PR F * (M₁ + Q.s * M₂) with hCt
  -- the bound at each time
  have hb : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∫⁻ p, ENNReal.ofReal (bnd F o t p) ∂(PA ι κ PL PR N) ≤ ENNReal.ofReal Ct := by
    intro t ht
    have ht' := Set.Ioo_subset_Icc_self ht
    have sec : Measurable fun p : W × (Fin (N + 1) → ℝ) => (t, p) := measurable_prodMk_left
    obtain ⟨iχ, eχ'⟩ := eχ_ann PL PR F fp hg4L hg4R ht'
    obtain ⟨iΔ, eΔ'⟩ := eΔ_ann PL PR F fp hg4L hg4R ht'
    rw [← hsq _ hCD] at eχ' eΔ'
    obtain ⟨iz, ez⟩ := hZ t ht'
    obtain ⟨hI, hE⟩ := holder_ann (μ := PA ι κ PL PR N)
      (gg := fun p => ‖(o p.1).gΦ ((F.m p.1).X (θs t p.2))‖)
      (hh := fun p => ‖fderiv ℝ (o p.1).gΦ ((F.m p.1).X (θs t p.2))‖)
      (Z := fun p => 1 + ‖(F.m p.1).X (θs t p.2)‖ / Q.s)
      (a := fun p => eχ F.C₀ (Gm (F.m p.1) (θs t p.2)))
      (b := fun p => eΔ F.C₀ (ofLp ((F.m p.1).X (θs t p.2))))
      ((meas_gg ho F).comp sec).aestronglyMeasurable ((meas_hh ho F).comp sec).aestronglyMeasurable
      (continuous_const.add ((cont_XS F t).norm.div_const _)).aestronglyMeasurable
      ((continuous_eχ F.C₀).comp (cont_GS F t)).aestronglyMeasurable
      ((continuous_eΔ F.C₀).comp ((PiLp.continuous_ofLp 2 _).comp (cont_XS F t))).aestronglyMeasurable
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (fun _ => add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hs0.le))
      (fun _ => eχ_nonneg' F _) (fun _ => eΔ_nonneg' F _) hM1 hM2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (cO1_nonneg (K := K) Q) (cO2_nonneg (K := K) Q) Q.s_one (i4 t ht) (h4 t ht) (i2 t ht) (h2 t ht)
      iz (ez.trans_eq hM4.symm) iχ eχ' iΔ eΔ'
    have h0 : ∀ p, 0 ≤ bnd F o t p := fun p => (abs_nonneg _).trans (abs_RHS_le F o t p)
    rw [← ofReal_integral_eq_lintegral_ofReal (f := bnd F o t) hI (Filter.Eventually.of_forall h0)]
    exact ENNReal.ofReal_le_ofReal hE
  have hCt0 : 0 ≤ Ct := by
    have : 0 ≤ cObsA PL PR F := by
      unfold cObsA cObs
      have := cO1_nonneg (K := K) Q; have := cO2_nonneg (K := K) Q
      positivity
    positivity
  -- conditionally on `w`
  set f : W → ℝ → ℝ := fun w t => ∫ g, (o w).Φ ((F.m w).X (θs t g)) ∂(gaussPi (N + 1)) with hf
  have hw : ∀ w, ‖f w s - f w 0‖ₑ ≤
      ∫⁻ t in Set.Ioo 0 s, ∫⁻ g, ENNReal.ofReal (bnd F o t (w, g)) ∂(gaussPi (N + 1)) := fun w => by
    have hc : ContinuousOn (f w) (Set.Icc 0 s) :=
      (contOn_Φ (F.m w) (o w)).mono (Set.Icc_subset_Icc_right hs.2)
    refine (ftc_lint hs.1 hc fun t ht => (F.m w).prop_O1 (o w) ht.1 (ht.2.trans_le hs.2)).trans
      (lintegral_mono fun t => ?_)
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun g => ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_RHS_le F o t (w, g))
  have hI : ∀ t ∈ Set.Icc (0:ℝ) 1, Integrable (fun w => f w t) (PW ι κ PL PR) ∧
      ∫ p, (o p.1).Φ ((F.m p.1).X (θs t p.2)) ∂(PA ι κ PL PR N) = ∫ w, f w t ∂(PW ι κ PL PR) := fun t ht =>
    ⟨(iΦ t ht).integral_prod_left, integral_prod _ (iΦ t ht)⟩
  obtain ⟨j1, k1⟩ := hI s hs
  obtain ⟨j0, k0⟩ := hI 0 ⟨le_rfl, zero_le_one⟩
  rw [k1, k0, ← integral_sub j1 j0]
  have hmb : Measurable fun q : ℝ × (W × (Fin (N + 1) → ℝ)) => ENNReal.ofReal (bnd F o q.1 q.2) :=
    (meas_bnd ho F).ennreal_ofReal
  exact tonelli_step (PW ι κ PL PR) (gaussPi (N + 1)) (d := fun w => f w s - f w 0)
    (b := fun t p => ENNReal.ofReal (bnd F o t p)) hmb hs.2 hCt0 hw hb

end FrozenCGMT.Annealed
