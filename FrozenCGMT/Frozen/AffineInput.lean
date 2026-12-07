/-
**Row problems with affine dependence on an extra row input** (sources and shifts).

For a `RowSide Ξ K` with objective `f(ξ; y)`, a continuous map `π : Ξ' → Ξ` and continuous `a, b : Ξ' → ℝ^k`,
`F.affine π a b` is the row side with input `ς ∈ Ξ'` and objective `f(π ς; y − a ς) + ⟪b ς, y⟫`. Linear sources
(`b`) and shifts of the row variable by the row input (`a`, e.g. a nonzero initial condition or a teacher shift) are of
this form. The Hessian is that of `F` at a shifted point, so
* `RowReg.affine`: (A1) holds with the same `c₃, c₄`, and `μ`, `J`, `S` are unchanged (so (A2), (A3) hold);
* `PopHyp.affine`: the population hypotheses hold for the new sides, given second moments of `‖g(π ς, −a ς)‖` and
  `‖b ς‖`; all the general theorems (`popSol_exists`, `PopSol.first`, `PopSol.joint_order`, …) then apply.
-/
import FrozenCGMT.Frozen.Construct

open Matrix Finset RealInnerProductSpace MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Bridge

variable {K : Type*} [Fintype K] [DecidableEq K]

local notation "EK" => EuclideanSpace ℝ K

namespace RowSide

variable {Ξ Ξ' : Type*} [TopologicalSpace Ξ] [TopologicalSpace Ξ']

/-- The row side with input `ς`, objective `f(π ς; y − a ς) + ⟪b ς, y⟫` and gradient `g(π ς, y − a ς) + b ς`. -/
noncomputable def affine (F : RowSide Ξ K) (π : Ξ' → Ξ) (a b : Ξ' → EK) (hπ : Continuous π) (ha : Continuous a)
    (hb : Continuous b) : RowSide Ξ' K where
  μ := F.μ
  hμ := F.hμ
  J := F.J
  hJ := F.hJ
  hJJ := F.hJJ
  S := F.S
  g p y := F.g (π p) (y - a p) + b p
  hdiff p := ((F.hdiff (π p)).comp (differentiable_id.sub_const (a p))).add_const (b p)
  hcont := (F.hcont.comp ((hπ.comp continuous_fst).prodMk (continuous_snd.sub (ha.comp continuous_fst)))).add
    (hb.comp continuous_fst)
  hdcont := by
    have e : (fun p : Ξ' × EK => fderiv ℝ (fun y => F.g (π p.1) (y - a p.1) + b p.1) p.2) =
        fun p => fderiv ℝ (F.g (π p.1)) (p.2 - a p.1) := funext fun p => by
      rw [fderiv_add_const, fderiv_comp_sub (f := F.g (π p.1))]
    rw [e]
    exact F.hdcont.comp ((hπ.comp continuous_fst).prodMk (continuous_snd.sub (ha.comp continuous_fst)))
  hpos p y w := by
    rw [fderiv_add_const, fderiv_comp_sub (f := F.g (π p))]
    exact F.hpos (π p) (y - a p) w
  f p y := F.f (π p) (y - a p) + ⟪b p, y⟫
  hfcont := (F.hfcont.comp ((hπ.comp continuous_fst).prodMk (continuous_snd.sub (ha.comp continuous_fst)))).add
    ((hb.comp continuous_fst).inner continuous_snd)

variable (F : RowSide Ξ K) {π : Ξ' → Ξ} {a b : Ξ' → EuclideanSpace ℝ K} {hπ : Continuous π} {ha : Continuous a}
  {hb : Continuous b}

lemma affine_g (p : Ξ') (y : EK) : (F.affine π a b hπ ha hb).g p y = F.g (π p) (y - a p) + b p := rfl
lemma affine_f (p : Ξ') (y : EK) : (F.affine π a b hπ ha hb).f p y = F.f (π p) (y - a p) + ⟪b p, y⟫ := rfl
lemma affine_μ : (F.affine π a b hπ ha hb).μ = F.μ := rfl
lemma affine_J : (F.affine π a b hπ ha hb).J = F.J := rfl
lemma affine_S : (F.affine π a b hπ ha hb).S = F.S := rfl

lemma affine_fderiv (p : Ξ') : fderiv ℝ ((F.affine π a b hπ ha hb).g p) = fun y => fderiv ℝ (F.g (π p)) (y - a p) :=
  funext fun y => by
    show fderiv ℝ (fun y => F.g (π p) (y - a p) + b p) y = _
    rw [fderiv_add_const, fderiv_comp_sub (f := F.g (π p))]

lemma affine_fderiv2 (p : Ξ') : fderiv ℝ (fderiv ℝ ((F.affine π a b hπ ha hb).g p)) =
    fun y => fderiv ℝ (fderiv ℝ (F.g (π p))) (y - a p) := by
  rw [F.affine_fderiv]; funext y
  exact fderiv_comp_sub (𝕜 := ℝ) (f := fderiv ℝ (F.g (π p))) (a p)

lemma affine_fderiv3 (p : Ξ') : fderiv ℝ (fderiv ℝ (fderiv ℝ ((F.affine π a b hπ ha hb).g p))) =
    fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ (F.g (π p)))) (y - a p) := by
  rw [F.affine_fderiv2]; funext y
  exact fderiv_comp_sub (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ (F.g (π p)))) (a p)

end RowSide

lemma polyGrowth_shift_add {f : EK → ℝ} (hf : FrozenCGMT.Gauss.PolyGrowth f) (c b : EK) :
    FrozenCGMT.Gauss.PolyGrowth (fun y => f (y - c) + ⟪b, y⟫) := by
  obtain ⟨C, m, h⟩ := hf
  refine ⟨|C| * (1 + ‖c‖) ^ m + ‖b‖, m + 1, fun y => ?_⟩
  have hy := norm_nonneg y
  have hc := norm_nonneg c
  have h1 : 1 ≤ 1 + ‖y‖ := by linarith
  have e1 : |f (y - c)| ≤ |C| * ((1 + ‖c‖) * (1 + ‖y‖)) ^ m := by
    refine (h _).trans ?_
    have : 1 + ‖y - c‖ ≤ (1 + ‖c‖) * (1 + ‖y‖) := by
      have := norm_sub_le y c; nlinarith
    calc C * (1 + ‖y - c‖) ^ m ≤ |C| * (1 + ‖y - c‖) ^ m :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) this m) (abs_nonneg C)
  have e2 : |⟪b, y⟫| ≤ ‖b‖ * (1 + ‖y‖) ^ (m + 1) := by
    refine (abs_real_inner_le_norm b y).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg b))
    calc ‖y‖ ≤ 1 + ‖y‖ := by linarith
      _ = (1 + ‖y‖) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ h1 (by omega)
  have e3 : |C| * ((1 + ‖c‖) * (1 + ‖y‖)) ^ m ≤ |C| * (1 + ‖c‖) ^ m * (1 + ‖y‖) ^ (m + 1) := by
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (by positivity)
  calc |f (y - c) + ⟪b, y⟫| ≤ |f (y - c)| + |⟪b, y⟫| := abs_add_le _ _
    _ ≤ _ := by nlinarith

variable {Ξ Ξ' : Type*} [TopologicalSpace Ξ] [TopologicalSpace Ξ']

/-- **(A1) is preserved** by affine row inputs, with the same `c₃, c₄`. -/
theorem RowReg.affine {F : RowSide Ξ K} {c₃ c₄ : ℝ} (hF : RowReg F c₃ c₄) (π : Ξ' → Ξ) (a b : Ξ' → EK)
    (hπ : Continuous π) (ha : Continuous a) (hb : Continuous b) :
    RowReg (F.affine π a b hπ ha hb) c₃ c₄ where
  hS := hF.hS
  hc p := ((hF.hc (π p)).comp (contDiff_id.sub contDiff_const)).add contDiff_const
  hsym p y v w := by rw [F.affine_fderiv]; exact hF.hsym (π p) (y - a p) v w
  hgrad p y := by
    have h1 : HasFDerivAt (fun y => F.f (π p) (y - a p)) (innerSL ℝ (F.g (π p) (y - a p))) y :=
      (hasFDerivAt_comp_sub (f := F.f (π p)) (a p)).2 (hF.hgrad (π p) (y - a p))
    have h2 : HasFDerivAt (fun y : EK => ⟪b p, y⟫) (innerSL ℝ (b p)) y := (innerSL ℝ (b p)).hasFDerivAt
    refine (h1.add h2).congr_fderiv ?_
    ext v
    show _ = ⟪F.g (π p) (y - a p) + b p, v⟫
    simp [inner_add_left]
  hpf p := polyGrowth_shift_add (hF.hpf (π p)) (a p) (b p)
  h3 p y := by rw [F.affine_fderiv2]; exact hF.h3 (π p) (y - a p)
  h4 p y := by rw [F.affine_fderiv3]; exact hF.h4 (π p) (y - a p)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {ΞL ΞR ΞL' ΞR' : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [TopologicalSpace ΞL'] [TopologicalSpace ΞR']
  [MeasurableSpace ΞL'] [MeasurableSpace ΞR'] [OpensMeasurableSpace ΞL'] [OpensMeasurableSpace ΞR']
  [SecondCountableTopology ΞL'] [SecondCountableTopology ΞR']

lemma integrable_norm_add_sq {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {P : Measure Ω} {u v : Ω → EK}
    (hu : Continuous u) (hv : Continuous v) [OpensMeasurableSpace Ω]
    (iu : Integrable (fun x => ‖u x‖ ^ 2) P) (iv : Integrable (fun x => ‖v x‖ ^ 2) P) :
    Integrable (fun x => ‖u x + v x‖ ^ 2) P := by
  refine Integrable.mono' ((iu.const_mul 2).add (iv.const_mul 2)) ((hu.add hv).norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_pow, norm_norm]
  have h := norm_add_le (u x) (v x)
  have h0 := norm_nonneg (u x + v x)
  show _ ≤ 2 * ‖u x‖ ^ 2 + 2 * ‖v x‖ ^ 2
  nlinarith [sq_nonneg (‖u x‖ - ‖v x‖), norm_nonneg (u x), norm_nonneg (v x)]

/-- **The population hypotheses are preserved** by affine row inputs on both sides: given (A1) for `FL`, `FR`,
the common `μ`, `J_R = −J_L`, probability laws of the new inputs, and second moments of `‖g(π ς, −a ς)‖` and `‖b ς‖`. -/
theorem PopHyp.affine {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    (rL : RowReg FL Q.c₃ Q.c₄) (rR : RowReg FR Q.c₃ Q.c₄) (hμL : FL.μ = Q.μ) (hμR : FR.μ = Q.μ)
    (hJ : FR.J = -FL.J) (hQ : RowData.QOk Q)
    (πL : ΞL' → ΞL) (aL bL : ΞL' → EK) (hπL : Continuous πL) (haL : Continuous aL) (hbL : Continuous bL)
    (πR : ΞR' → ΞR) (aR bR : ΞR' → EK) (hπR : Continuous πR) (haR : Continuous aR) (hbR : Continuous bR)
    (PL : Measure ΞL') (PR : Measure ΞR') [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (iL : Integrable (fun ξ => ‖FL.g (πL ξ) (-aL ξ)‖ ^ 2) PL) (iR : Integrable (fun ς => ‖FR.g (πR ς) (-aR ς)‖ ^ 2) PR)
    (jL : Integrable (fun ξ => ‖bL ξ‖ ^ 2) PL) (jR : Integrable (fun ς => ‖bR ς‖ ^ 2) PR) :
    PopHyp Q (FL.affine πL aL bL hπL haL hbL) (FR.affine πR aR bR hπR haR hbR) PL PR where
  regL := rL.affine πL aL bL hπL haL hbL
  regR := rR.affine πR aR bR hπR haR hbR
  hμL := hμL
  hμR := hμR
  hJ := hJ
  probL := inferInstance
  probR := inferInstance
  hgL := by
    simp only [RowSide.affine_g, zero_sub]
    exact integrable_norm_add_sq (FL.hcont.comp (hπL.prodMk haL.neg)) hbL iL jL
  hgR := by
    simp only [RowSide.affine_g, zero_sub]
    exact integrable_norm_add_sq (FR.hcont.comp (hπR.prodMk haR.neg)) hbR iR jR
  hQ := hQ

/-- The `g`-moment of a row side with an additive source in the second component of the input. -/
lemma RowSide.integrable_src {Ξ₀ : Type*} [TopologicalSpace Ξ₀] [MeasurableSpace Ξ₀] [OpensMeasurableSpace Ξ₀]
    [SecondCountableTopology Ξ₀] (F : RowSide Ξ₀ K) (P : Measure (Ξ₀ × EK))
    (i0 : Integrable (fun x : Ξ₀ × EK => ‖F.g x.1 0‖ ^ 2) P) (hb : Integrable (fun x : Ξ₀ × EK => ‖x.2‖ ^ 2) P) :
    Integrable (fun x : Ξ₀ × EK => ‖F.g x.1 (0 - 0) + x.2‖ ^ 2) P := by
  simp only [sub_zero]
  exact integrable_norm_add_sq (u := fun x : Ξ₀ × EK => F.g x.1 0) (v := fun x : Ξ₀ × EK => x.2)
    (F.hcont.comp (continuous_fst.prodMk continuous_const)) continuous_snd i0 hb

/-- The `g`-moment of a row side, read through `Prod.fst`. -/
lemma RowSide.integrable_fst {Ξ₀ Ξ₁ : Type*} [TopologicalSpace Ξ₀] [MeasurableSpace Ξ₀] [OpensMeasurableSpace Ξ₀]
    [TopologicalSpace Ξ₁] [MeasurableSpace Ξ₁]
    (F : RowSide Ξ₀ K) (P : Measure (Ξ₀ × Ξ₁)) (h : Integrable (fun ξ => ‖F.g ξ 0‖ ^ 2) (P.map Prod.fst)) :
    Integrable (fun x : Ξ₀ × Ξ₁ => ‖F.g x.1 0‖ ^ 2) P := by
  have hc : Continuous fun ξ : Ξ₀ => ‖F.g ξ 0‖ ^ 2 :=
    ((F.hcont.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
  rw [integrable_map_measure hc.aestronglyMeasurable measurable_fst.aemeasurable] at h
  exact h

lemma RowSide.continuous_gz {Ξ₀ : Type*} [TopologicalSpace Ξ₀] (F : RowSide Ξ₀ K) :
    Continuous fun ς => F.g ς 0 :=
  F.hcont.comp (continuous_id.prodMk continuous_const)

end FrozenCGMT.Bridge
