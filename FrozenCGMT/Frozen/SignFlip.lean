/-
**Row problems with a binary sign flip `y ↦ ±y`** (margin losses `ℓ(z; y) = φ(y z)` with `y ∈ {±1}`).

For a `RowSide Ξ K` at a fixed input `ξ₀ : Ξ`, `F.signFlip ξ₀ : RowSide Bool K` has objective
`f(b; y) = F.f ξ₀ (sgn b • y)` and gradient `g(b; y) = sgn b • F.g ξ₀ (sgn b • y)`, where `sgn b ∈ {1, −1}`.
Since `sgn b ^ 2 = 1`:
* the Hessian `∇²_y f(b; y)` equals `∇²F(ξ₀; sgn b • y)` (same block-definiteness `μ`, `J`, `S` and symmetry);
* the third and fourth derivative norms are unchanged (`RowReg.signFlip`);
* `‖g(b; 0)‖ = ‖F.g ξ₀ 0‖` is constant in `b`, so all moments are finite for any probability law on `Bool`.
-/
import FrozenCGMT.W2.PopConcl

open Matrix Finset RealInnerProductSpace MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

/-- Sign `±1` associated with a binary label `b : Bool`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]
@[simp] lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]
@[simp] lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]
@[simp] lemma norm_sgn (b : Bool) : ‖sgn b‖ = 1 := by cases b <;> norm_num [sgn]
lemma sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by cases b <;> norm_num [sgn]
lemma continuous_sgn : Continuous sgn := continuous_of_discreteTopology

lemma sgn_smul_sgn {E : Type*} [AddCommGroup E] [Module ℝ E] (b : Bool) (y : E) :
    sgn b • (sgn b • y) = y := by
  rw [smul_smul, sgn_mul_self, one_smul]

lemma norm_sgn_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (b : Bool) (y : E) :
    ‖sgn b • y‖ = ‖y‖ := by
  rw [norm_smul, norm_sgn, one_mul]

variable {K : Type*} [Fintype K] [DecidableEq K]

local notation "EK" => EuclideanSpace ℝ K

private lemma hasFDerivAt_comp_sgn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (b : Bool) {φ : E → F} {f' : E →L[ℝ] F} {y : E}
    (h : HasFDerivAt φ f' (sgn b • y)) :
    HasFDerivAt (fun z => φ (sgn b • z)) (sgn b • f') y := by
  have h1 : HasFDerivAt (fun z : E => sgn b • z) (sgn b • ContinuousLinearMap.id ℝ E) y :=
    (sgn b • ContinuousLinearMap.id ℝ E).hasFDerivAt
  refine (h.comp y h1).congr_fderiv ?_
  ext v
  simp

private lemma fderiv_comp_sgn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (b : Bool) {φ : E → F} (hφ : Differentiable ℝ φ) (y : E) :
    fderiv ℝ (fun z => φ (sgn b • z)) y = sgn b • fderiv ℝ φ (sgn b • y) :=
  (hasFDerivAt_comp_sgn b (hφ (sgn b • y)).hasFDerivAt).fderiv

private lemma fderiv_sgn_smul_comp_sgn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (b : Bool) {φ : E → F} (hφ : Differentiable ℝ φ) (y : E) :
    fderiv ℝ (fun z => sgn b • φ (sgn b • z)) y = fderiv ℝ φ (sgn b • y) := by
  have h1 : HasFDerivAt (fun z => φ (sgn b • z)) (sgn b • fderiv ℝ φ (sgn b • y)) y :=
    hasFDerivAt_comp_sgn b (hφ (sgn b • y)).hasFDerivAt
  refine (h1.const_smul (sgn b)).fderiv.trans ?_
  rw [smul_smul, sgn_mul_self, one_smul]

namespace RowSide

variable {Ξ : Type*} [TopologicalSpace Ξ]

/-- The binary sign-flip row side `f(b; y) = F.f ξ₀ (sgn b • y)`, `g(b; y) = sgn b • F.g ξ₀ (sgn b • y)`. -/
noncomputable def signFlip (F : RowSide Ξ K) (ξ₀ : Ξ) : RowSide Bool K where
  μ := F.μ
  hμ := F.hμ
  J := F.J
  hJ := F.hJ
  hJJ := F.hJJ
  S := F.S
  g b y := sgn b • F.g ξ₀ (sgn b • y)
  hdiff b := ((F.hdiff ξ₀).comp (differentiable_id.const_smul (sgn b))).const_smul (sgn b)
  hcont := (continuous_sgn.comp continuous_fst).smul
    (F.hcont.comp (continuous_const.prodMk ((continuous_sgn.comp continuous_fst).smul continuous_snd)))
  hdcont := by
    have e : (fun p : Bool × EK => fderiv ℝ (fun y => sgn p.1 • F.g ξ₀ (sgn p.1 • y)) p.2) =
        fun p => fderiv ℝ (F.g ξ₀) (sgn p.1 • p.2) :=
      funext fun p => fderiv_sgn_smul_comp_sgn p.1 (F.hdiff ξ₀) p.2
    rw [e]
    exact F.hdcont.comp (continuous_const.prodMk ((continuous_sgn.comp continuous_fst).smul continuous_snd))
  hpos b y w := by
    rw [fderiv_sgn_smul_comp_sgn b (F.hdiff ξ₀) y]
    exact F.hpos ξ₀ (sgn b • y) w
  f b y := F.f ξ₀ (sgn b • y)
  hfcont := F.hfcont.comp (continuous_const.prodMk ((continuous_sgn.comp continuous_fst).smul continuous_snd))

variable (F : RowSide Ξ K) (ξ₀ : Ξ)

lemma signFlip_g (b : Bool) (y : EK) : (F.signFlip ξ₀).g b y = sgn b • F.g ξ₀ (sgn b • y) := rfl
lemma signFlip_f (b : Bool) (y : EK) : (F.signFlip ξ₀).f b y = F.f ξ₀ (sgn b • y) := rfl
lemma signFlip_μ : (F.signFlip ξ₀).μ = F.μ := rfl
lemma signFlip_J : (F.signFlip ξ₀).J = F.J := rfl
lemma signFlip_S : (F.signFlip ξ₀).S = F.S := rfl

lemma signFlip_fderiv (b : Bool) :
    fderiv ℝ ((F.signFlip ξ₀).g b) = fun y => fderiv ℝ (F.g ξ₀) (sgn b • y) :=
  funext fun y => fderiv_sgn_smul_comp_sgn b (F.hdiff ξ₀) y

end RowSide

/-- **(A1) is preserved** by binary sign flips, with the same `c₃, c₄`. -/
theorem RowReg.signFlip {Ξ : Type*} [TopologicalSpace Ξ] {F : RowSide Ξ K} {c₃ c₄ : ℝ}
    (hF : RowReg F c₃ c₄) (ξ₀ : Ξ) : RowReg (F.signFlip ξ₀) c₃ c₄ where
  hS := hF.hS
  hc b := ((hF.hc ξ₀).comp (contDiff_id.const_smul (sgn b))).const_smul (sgn b)
  hsym b y v w := by
    rw [F.signFlip_fderiv]
    exact hF.hsym ξ₀ (sgn b • y) v w
  hgrad b y := by
    have h1 : HasFDerivAt (fun z => F.f ξ₀ (sgn b • z)) (sgn b • innerSL ℝ (F.g ξ₀ (sgn b • y))) y :=
      hasFDerivAt_comp_sgn b (hF.hgrad ξ₀ (sgn b • y))
    refine h1.congr_fderiv ?_
    ext v
    show sgn b * ⟪F.g ξ₀ (sgn b • y), v⟫ = ⟪sgn b • F.g ξ₀ (sgn b • y), v⟫
    rw [real_inner_smul_left]
  hpf b := by
    obtain ⟨C, m, h⟩ := hF.hpf ξ₀
    exact ⟨C, m, fun y => by simpa [RowSide.signFlip_f, norm_sgn_smul] using h (sgn b • y)⟩
  h3 b y := by
    have hd1 : Differentiable ℝ (fderiv ℝ (F.g ξ₀)) :=
      ((hF.hc ξ₀).fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
    rw [F.signFlip_fderiv, fderiv_comp_sgn b hd1 y]
    refine (norm_smul_le _ _).trans ?_
    rw [norm_sgn, one_mul]
    exact hF.h3 ξ₀ (sgn b • y)
  h4 b y := by
    have hd1 : Differentiable ℝ (fderiv ℝ (F.g ξ₀)) :=
      ((hF.hc ξ₀).fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
    have hd2 : Differentiable ℝ (fderiv ℝ (fderiv ℝ (F.g ξ₀))) :=
      (((hF.hc ξ₀).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num)
    have e2 : fderiv ℝ (fderiv ℝ ((F.signFlip ξ₀).g b)) =
        fun z => sgn b • fderiv ℝ (fderiv ℝ (F.g ξ₀)) (sgn b • z) := by
      rw [F.signFlip_fderiv]
      exact funext fun z => fderiv_comp_sgn b hd1 z
    rw [e2, fderiv_sgn_smul_comp_sgn b (φ := fderiv ℝ (fderiv ℝ (F.g ξ₀))) hd2 y]
    exact hF.h4 ξ₀ (sgn b • y)

/-- Moments of `‖(F.signFlip ξ₀).g b 0‖ ^ k` are finite for any probability law on `Bool`. -/
lemma signFlip_g_integrable {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (ξ₀ : Ξ)
    (P : Measure Bool) [IsProbabilityMeasure P] (k : ℕ) :
    Integrable (fun b : Bool => ‖(F.signFlip ξ₀).g b 0‖ ^ k) P := by
  have heq : (fun b : Bool => ‖(F.signFlip ξ₀).g b 0‖ ^ k) = fun _ => ‖F.g ξ₀ 0‖ ^ k := by
    funext b
    simp [RowSide.signFlip_g, norm_sgn_smul]
  rw [heq]
  exact integrable_const _

/-- Quadratic growth of `F.signFlip ξ₀` from that of `F` at `ξ₀`. -/
theorem FGrowth.signFlip {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] {F : RowSide Ξ K} {ξ₀ : Ξ}
    {c : ℝ} (hc : 0 ≤ c) {h0 : ℝ} (hf : ∀ y, |F.f ξ₀ y| ≤ c * (‖y‖ ^ 2 + h0))
    (P : Measure Bool) [IsProbabilityMeasure P] : FGrowth (F.signFlip ξ₀) P :=
  ⟨⟨c, hc, fun _ => h0, memLp_const h0, fun b y => by
    simpa [RowSide.signFlip_f, norm_sgn_smul] using hf (sgn b • y)⟩⟩

end FrozenCGMT.Bridge
