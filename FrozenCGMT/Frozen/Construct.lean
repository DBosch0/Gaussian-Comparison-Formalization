/-
**The frozen model built from row problems and a fixed point.** Given row problems `F_L`, `F_R` (`RowSide`, with
`S = 0`), row inputs `(ξ, ς)` and Onsager/covariance matrices `(Q_L, Q_R, χ⁰_L, χ⁰_R)` with the sign and symmetry
properties of `def:fp`, this file constructs the frozen-path model of Paper I (`Frozen.Model`), its coordinates
(`Coords`: the couplings `M_c = p^{-1/2}E_ij`, the source vectors `n_c` with `Σ n_c n_cᵀ = 𝒢(Q)`, the Onsager term
`𝒮₀ = -(I ⊗ χ⁰_R ⊕ I ⊗ (n/p)χ⁰_L)`, and the derivative tensors of `∇f`), the row-separable structure (`RowSep`), and
checks the hypotheses `MHyps` and `RowInputs`. With the fixed point of `Frozen/FPExist`, the population fixed point
`PopFP` holds, so the random-row theorems of `Frozen/RowIID` and `Frozen/RowJoint` hold without assuming a fixed point.
-/
import FrozenCGMT.Frozen.FPExist
import FrozenCGMT.Frozen.RowJoint

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (bd vn OpLe Consts TriB QuadB T3 F4)

/-! ### Entries of derivatives -/

section Entry

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma fderiv_clm_comp' (L : F →L[ℝ] G) {A : E → F} {z : E} (hA : DifferentiableAt ℝ A z) (u : E) :
    fderiv ℝ (fun z => L (A z)) z u = L (fderiv ℝ A z u) := by
  have h := (L.hasFDerivAt.comp z hA.hasFDerivAt).fderiv
  exact congrArg (fun T : E →L[ℝ] G => T u) h

lemma fderiv_comp_clm' (L : E →L[ℝ] F) {h : F → G} {z : E} (hh : DifferentiableAt ℝ h (L z)) (u : E) :
    fderiv ℝ (fun z => h (L z)) z u = fderiv ℝ h (L z) (L u) := by
  have h' := (hh.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  exact congrArg (fun T : E →L[ℝ] G => T u) h'

variable {F' H : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma fderiv_app1 {A : E → F →L[ℝ] G} {z : E} (hA : DifferentiableAt ℝ A z) (w : F) (L : G →L[ℝ] H)
    (u : E) : fderiv ℝ (fun z => L (A z w)) z u = L (fderiv ℝ A z u w) := by
  have h := fderiv_clm_comp' (L.comp (ContinuousLinearMap.apply ℝ G w)) hA u
  simpa using h

lemma fderiv_app2 {A : E → F →L[ℝ] F' →L[ℝ] G} {z : E} (hA : DifferentiableAt ℝ A z) (b : F) (v : F')
    (L : G →L[ℝ] H) (u : E) : fderiv ℝ (fun z => L (A z b v)) z u = L (fderiv ℝ A z u b v) := by
  have h := fderiv_clm_comp'
    (L.comp ((ContinuousLinearMap.apply ℝ G v).comp (ContinuousLinearMap.apply ℝ (F' →L[ℝ] G) b))) hA u
  simpa using h

lemma differentiableAt_app1 {A : E → F →L[ℝ] G} {z : E} (hA : DifferentiableAt ℝ A z) (w : F) :
    DifferentiableAt ℝ (fun z => A z w) z :=
  (ContinuousLinearMap.apply ℝ G w).differentiableAt.comp z hA

lemma differentiableAt_app2 {A : E → F →L[ℝ] F' →L[ℝ] G} {z : E} (hA : DifferentiableAt ℝ A z) (b : F)
    (v : F') : DifferentiableAt ℝ (fun z => A z b v) z :=
  ((ContinuousLinearMap.apply ℝ G v).comp (ContinuousLinearMap.apply ℝ (F' →L[ℝ] G) b)).differentiableAt.comp
    z hA

end Entry

variable {K : Type*} [Fintype K] [DecidableEq K]

local notation "EK" => EuclideanSpace ℝ K
local notation "e1" => fun (a : K) => EuclideanSpace.single a (1 : ℝ)

/-! ### Row tensors -/

section RowTensor

/-- `t3 g y a' a b = ∂_{a'} ∂_b g_a(y)`. -/
noncomputable def t3 (g : EK → EK) (y : EK) (a' a b : K) : ℝ :=
  fderiv ℝ (fderiv ℝ g) y (e1 a') (e1 b) a

/-- `t4 g y a' b' c d = ∂_{a'} ∂_{b'} ∂_d g_c(y)`. -/
noncomputable def t4 (g : EK → EK) (y : EK) (a' b' c d : K) : ℝ :=
  fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y (e1 a') (e1 b') (e1 d) c

lemma d2_entry (g : EK → EK) (y u v : EK) (a : K) :
    fderiv ℝ (fderiv ℝ g) y u v a = ∑ a', ∑ b, t3 g y a' a b * u a' * v b := by
  conv_lhs => rw [basis_expand u, basis_expand v]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, t3, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => by ring

lemma d3_entry (g : EK → EK) (y u v w : EK) (c : K) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y u v w c = ∑ a', ∑ b', ∑ d, t4 g y a' b' c d * u a' * v b' * w d := by
  conv_lhs => rw [basis_expand u, basis_expand v, basis_expand w]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, t4, Finset.mul_sum]
  conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring

lemma entry_eq_inner (v : EK) (a : K) : v a = ⟪v, e1 a⟫ := by
  simp [EuclideanSpace.inner_single_right]

/-- Differentiating a symmetric Jacobian: `⟨∇²g[u] v, w⟩ = ⟨v, ∇²g[u] w⟩`. -/
lemma d2_symm {g : EK → EK} (hg : ContDiff ℝ 2 g)
    (hs : ∀ y v w, ⟪fderiv ℝ g y v, w⟫ = ⟪v, fderiv ℝ g y w⟫) (y u v w : EK) :
    ⟪fderiv ℝ (fderiv ℝ g) y u v, w⟫ = ⟪v, fderiv ℝ (fderiv ℝ g) y u w⟫ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) y :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) y
  set L1 : (EK →L[ℝ] EK) →L[ℝ] ℝ := (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ EK v)
  set L2 : (EK →L[ℝ] EK) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ EK w)
  have e : (fun y => L1 (fderiv ℝ g y)) = fun y => L2 (fderiv ℝ g y) := by
    funext y'
    simp only [L1, L2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply]
    rw [real_inner_comm, hs]
  have h := congrArg (fun φ => fderiv ℝ φ y u) e
  beta_reduce at h
  rw [fderiv_clm_comp' L1 hd, fderiv_clm_comp' L2 hd] at h
  simp only [L1, L2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply] at h
  rw [real_inner_comm, h]

lemma t3_sym23 {g : EK → EK} (hg : ContDiff ℝ 2 g)
    (hs : ∀ y v w, ⟪fderiv ℝ g y v, w⟫ = ⟪v, fderiv ℝ g y w⟫) (y : EK) (a' a b : K) :
    t3 g y a' a b = t3 g y a' b a := by
  simp only [t3]
  rw [entry_eq_inner, d2_symm hg hs, real_inner_comm, ← entry_eq_inner]

lemma t3_schwarz {g : EK → EK} (hg : ContDiff ℝ 2 g) (y : EK) (a' a b : K) :
    t3 g y a' a b = t3 g y b a a' := by
  have h : IsSymmSndFDerivAt ℝ g y := (hg.contDiffAt).isSymmSndFDerivAt (by simp)
  simp only [t3]; rw [h]

/-- The row tensor is symmetric in all three slots. -/
lemma t3_sym12 {g : EK → EK} (hg : ContDiff ℝ 2 g)
    (hs : ∀ y v w, ⟪fderiv ℝ g y v, w⟫ = ⟪v, fderiv ℝ g y w⟫) (y : EK) (a b c : K) :
    t3 g y a b c = t3 g y b a c := by
  rw [t3_sym23 hg hs, t3_schwarz hg, t3_sym23 hg hs]

lemma vn_eq_normK (x : K → ℝ) : vn x = ‖(WithLp.toLp 2 x : EK)‖ := by
  rw [Est.vn_eq_sqrt, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

lemma T3_t3 (g : EK → EK) (y : EK) (x u z : K → ℝ) :
    T3 (t3 g y) x u z = ⟪fderiv ℝ (fderiv ℝ g) y (toLp 2 x) (toLp 2 z), (toLp 2 u : EK)⟫ := by
  simp only [T3, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, d2_entry, PiLp.toLp_apply,
    Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring

lemma triB_t3_at {g : EK → EK} {c₃ : ℝ} {y : EK} (hb : ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ c₃) :
    TriB (t3 g y) c₃ := by
  intro x u z
  rw [T3_t3, vn_eq_normK, vn_eq_normK, vn_eq_normK]
  have hc : 0 ≤ c₃ := (norm_nonneg _).trans hb
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 := (fderiv ℝ (fderiv ℝ g) y).le_opNorm₂ (toLp 2 x) (toLp 2 z)
  have h2 : ‖fderiv ℝ (fderiv ℝ g) y‖ * ‖(toLp 2 x : EK)‖ * ‖(toLp 2 z : EK)‖ ≤
      c₃ * ‖(toLp 2 x : EK)‖ * ‖(toLp 2 z : EK)‖ := by gcongr
  calc _ ≤ c₃ * ‖(toLp 2 x : EK)‖ * ‖(toLp 2 z : EK)‖ * ‖(toLp 2 u : EK)‖ :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
    _ = _ := by ring

lemma triB_t3 {g : EK → EK} {c₃ : ℝ} (hb : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ c₃) (y : EK) :
    TriB (t3 g y) c₃ := triB_t3_at (hb y)

lemma F4_t4 (g : EK → EK) (y : EK) (x u z w : K → ℝ) :
    F4 (t4 g y) x u z w =
      ⟪fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y (toLp 2 x) (toLp 2 u) (toLp 2 w), (toLp 2 z : EK)⟫ := by
  simp only [F4, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, d3_entry, PiLp.toLp_apply,
    Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => by ring

lemma quadB_t4_at {g : EK → EK} {c₄ : ℝ} {y : EK} (hb : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y‖ ≤ c₄) :
    QuadB (t4 g y) c₄ := by
  intro x u z w
  rw [F4_t4, vn_eq_normK, vn_eq_normK, vn_eq_normK, vn_eq_normK]
  refine (abs_real_inner_le_norm _ _).trans ?_
  set D := fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y
  have h1 : ‖D (toLp 2 x) (toLp 2 u) (toLp 2 w)‖ ≤ ‖D (toLp 2 x) (toLp 2 u)‖ * ‖(toLp 2 w : EK)‖ :=
    (D (toLp 2 x) (toLp 2 u)).le_opNorm _
  have h2 : ‖D (toLp 2 x) (toLp 2 u)‖ ≤ ‖D‖ * ‖(toLp 2 x : EK)‖ * ‖(toLp 2 u : EK)‖ := D.le_opNorm₂ _ _
  have h3 : ‖D‖ * ‖(toLp 2 x : EK)‖ * ‖(toLp 2 u : EK)‖ ≤ c₄ * ‖(toLp 2 x : EK)‖ * ‖(toLp 2 u : EK)‖ := by
    gcongr
  have h4 := mul_le_mul_of_nonneg_right (h2.trans h3) (norm_nonneg (toLp 2 w : EK))
  calc _ ≤ c₄ * ‖(toLp 2 x : EK)‖ * ‖(toLp 2 u : EK)‖ * ‖(toLp 2 w : EK)‖ * ‖(toLp 2 z : EK)‖ :=
        mul_le_mul_of_nonneg_right (h1.trans h4) (norm_nonneg _)
    _ = _ := by ring

lemma quadB_t4 {g : EK → EK} {c₄ : ℝ} (hb : ∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y‖ ≤ c₄) (y : EK) :
    QuadB (t4 g y) c₄ := quadB_t4_at (hb y)

end RowTensor

/-! ### Row data and the global `∇f`, `J` -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

/-- Row gradients `g_r ∈ C³` with symmetric Jacobian, with no definiteness and no bounds. -/
structure RowBase (ι κ K : Type*) [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ]
    [DecidableEq K] where
  gr : ι ⊕ κ → EuclideanSpace ℝ K → EuclideanSpace ℝ K
  hc : ∀ r, ContDiff ℝ 3 (gr r)
  hsym : ∀ r y v w, ⟪fderiv ℝ (gr r) y v, w⟫ = ⟪v, fderiv ℝ (gr r) y w⟫

namespace RowBase

variable (D : RowBase ι κ K)

/-- `∇f(z) = Σ_r embL_r g_r(z_r)`. -/
noncomputable def gf (z : Sp) : Sp := ∑ r, embL r (D.gr r (rowL r z))

lemma rowL_gf (r : ι ⊕ κ) (z : Sp) : rowL r (D.gf z) = D.gr r (rowL r z) := rowL_sum_embL _ r

lemma contDiff_gf : ContDiff ℝ 3 D.gf :=
  ContDiff.sum fun r _ => (embL r).contDiff.comp ((D.hc r).comp (rowL r).contDiff)

lemma diff1 : Differentiable ℝ D.gf := D.contDiff_gf.differentiable (by norm_num)
lemma diff2 : Differentiable ℝ (fderiv ℝ D.gf) :=
  (D.contDiff_gf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
lemma diff3 : Differentiable ℝ (fderiv ℝ (fderiv ℝ D.gf)) :=
  ((D.contDiff_gf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num)

lemma rdiff1 (r : ι ⊕ κ) : Differentiable ℝ (D.gr r) := (D.hc r).differentiable (by norm_num)
lemma rdiff2 (r : ι ⊕ κ) : Differentiable ℝ (fderiv ℝ (D.gr r)) :=
  ((D.hc r).fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
lemma rdiff3 (r : ι ⊕ κ) : Differentiable ℝ (fderiv ℝ (fderiv ℝ (D.gr r))) :=
  (((D.hc r).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num)

lemma rowL_D1 (r : ι ⊕ κ) (z v : Sp) :
    rowL r (fderiv ℝ D.gf z v) = fderiv ℝ (D.gr r) (rowL r z) (rowL r v) := by
  rw [← fderiv_clm_comp' (rowL r) (D.diff1 z) v]
  simp only [D.rowL_gf]
  exact fderiv_comp_clm' (rowL r) (D.rdiff1 r _) v

lemma rowL_D2 (r : ι ⊕ κ) (z u v : Sp) :
    rowL r (fderiv ℝ (fderiv ℝ D.gf) z u v) =
      fderiv ℝ (fderiv ℝ (D.gr r)) (rowL r z) (rowL r u) (rowL r v) := by
  have h1 := fderiv_app1 (D.diff2 z) v (rowL r) u
  have eq1 : (fun z => rowL r (fderiv ℝ D.gf z v)) =
      fun z => fderiv ℝ (D.gr r) (rowL r z) (rowL r v) := by
    funext x; exact D.rowL_D1 r x v
  have h4 := congrArg (fun φ => fderiv ℝ φ z u) eq1
  beta_reduce at h4
  have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ K => fderiv ℝ (D.gr r) y (rowL r v)) (rowL r z) :=
    differentiableAt_app1 (D.rdiff2 r (rowL r z)) (rowL r v)
  have h2 := fderiv_comp_clm' (h := fun y : EuclideanSpace ℝ K => fderiv ℝ (D.gr r) y (rowL r v))
    (rowL r) hd u
  beta_reduce at h2
  have h3 := fderiv_app1 (D.rdiff2 r (rowL r z)) (rowL r v) (ContinuousLinearMap.id ℝ _) (rowL r u)
  simp only [ContinuousLinearMap.id_apply] at h3
  exact h1.symm.trans (h4.trans (h2.trans h3))

lemma rowL_D3 (r : ι ⊕ κ) (z a b v : Sp) :
    rowL r (fderiv ℝ (fderiv ℝ (fderiv ℝ D.gf)) z a b v) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (D.gr r))) (rowL r z) (rowL r a) (rowL r b) (rowL r v) := by
  have h1 := fderiv_app2 (D.diff3 z) b v (rowL r) a
  have eq1 : (fun z => rowL r (fderiv ℝ (fderiv ℝ D.gf) z b v)) =
      fun z => fderiv ℝ (fderiv ℝ (D.gr r)) (rowL r z) (rowL r b) (rowL r v) := by
    funext x; exact D.rowL_D2 r x b v
  have h4 := congrArg (fun φ => fderiv ℝ φ z a) eq1
  beta_reduce at h4
  have hd : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ K => fderiv ℝ (fderiv ℝ (D.gr r)) y (rowL r b) (rowL r v)) (rowL r z) :=
    differentiableAt_app2 (D.rdiff3 r (rowL r z)) (rowL r b) (rowL r v)
  have h2 := fderiv_comp_clm'
    (h := fun y : EuclideanSpace ℝ K => fderiv ℝ (fderiv ℝ (D.gr r)) y (rowL r b) (rowL r v)) (rowL r) hd a
  beta_reduce at h2
  have h3 := fderiv_app2 (D.rdiff3 r (rowL r z)) (rowL r b) (rowL r v) (ContinuousLinearMap.id ℝ _) (rowL r a)
  simp only [ContinuousLinearMap.id_apply] at h3
  exact h1.symm.trans (h4.trans (h2.trans h3))

lemma gf_symm (z v w : Sp) : ⟪fderiv ℝ D.gf z v, w⟫ = ⟪v, fderiv ℝ D.gf z w⟫ := by
  rw [inner_rows, inner_rows]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [D.rowL_D1, D.rowL_D1, D.hsym]

lemma rowL_single (r r' : ι ⊕ κ) (b : K) :
    rowL r (EuclideanSpace.single ((r', b) : Ix) (1 : ℝ)) =
      if r' = r then EuclideanSpace.single b 1 else 0 := by
  rw [single_eq_embL]
  split_ifs with h
  · subst h; exact rowL_embL_self _ _
  · exact rowL_embL_ne (Ne.symm h) _

lemma mat_apply' (A : Sp →L[ℝ] Sp) (p q : Ix) : mat A p q = A (EuclideanSpace.single q 1) p := by
  rw [mat_entry, EuclideanSpace.inner_single_left]; simp

/-- The third-derivative tensor of row `r`. -/
noncomputable def Tz (z : Sp) (r : ι ⊕ κ) : K → K → K → ℝ := t3 (D.gr r) (rowL r z)
/-- The fourth-derivative tensor of row `r`. -/
noncomputable def Fz (z : Sp) (r : ι ⊕ κ) : K → K → K → K → ℝ := t4 (D.gr r) (rowL r z)

lemma hD3 (z u : Sp) : mat (fderiv ℝ (fderiv ℝ D.gf) z u) = Est.D3 (D.Tz z) (ofLp u) := by
  ext ⟨r, a⟩ ⟨r', b⟩
  rw [mat_apply', ← rowL_apply, D.rowL_D2, rowL_single]
  simp only [Est.D3]
  split_ifs with h h' h'
  · subst h
    rw [d2_entry]
    simp [Pi.single_apply, Tz, rowL_apply]
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · simp

lemma hD4 (z a b : Sp) :
    mat (fderiv ℝ (fderiv ℝ (fderiv ℝ D.gf)) z a b) = Est.D4m (D.Fz z) (ofLp a) (ofLp b) := by
  ext ⟨r, c⟩ ⟨r', d⟩
  rw [mat_apply', ← rowL_apply, D.rowL_D3, rowL_single]
  simp only [Est.D4m]
  split_ifs with h h' h'
  · subst h
    rw [d3_entry]
    simp [Pi.single_apply, Fz, rowL_apply]
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · simp

lemma hT (z : Sp) : Est.Sym3 (D.Tz z) := by
  have hc : ∀ r, ContDiff ℝ 2 (D.gr r) := fun r => (D.hc r).of_le (by norm_num)
  exact ⟨fun r a b c => t3_sym12 (hc r) (D.hsym r) _ a b c, fun r a b c => t3_sym23 (hc r) (D.hsym r) _ a b c⟩

end RowBase

/-- Row data of a row-separable problem: row gradients `g_r`, row objectives `f_r` and row pairings `J_r`, with
(A1)–(A3) row-wise and bounded third and fourth derivatives of `f_r`. -/
structure RowData (ι κ K : Type*) [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ]
    [DecidableEq K] extends RowBase ι κ K where
  μ : ℝ
  hμ : 0 < μ
  c₃ : ℝ
  c₄ : ℝ
  fr : ι ⊕ κ → EuclideanSpace ℝ K → ℝ
  Jr : ι ⊕ κ → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K
  hpos : ∀ r y w, μ * ‖w‖ ^ 2 ≤ ⟪Jr r (fderiv ℝ (gr r) y w), w⟫
  hJn : ∀ r v, ‖Jr r v‖ ≤ ‖v‖
  hJJ : ∀ r v, Jr r (Jr r v) = v
  hJLR : ∀ i j, Jr (Sum.inr j) = -Jr (Sum.inl i)
  h3 : ∀ r y, ‖fderiv ℝ (fderiv ℝ (gr r)) y‖ ≤ c₃
  h4 : ∀ r y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (gr r))) y‖ ≤ c₄
  hfr : ∀ r y, HasFDerivAt (fr r) (innerSL ℝ (gr r y)) y
  pfr : ∀ r, PolyGrowth (fr r)

namespace RowData

variable (D : RowData ι κ K)

/-- `J = ⊕_r J_r`. -/
noncomputable def Jg : Sp →L[ℝ] Sp := ∑ r, (embL r).comp ((D.Jr r).comp (rowL r))

lemma rowL_Jg (r : ι ⊕ κ) (z : Sp) : rowL r (D.Jg z) = D.Jr r (rowL r z) := by
  have : D.Jg z = ∑ r', embL r' (D.Jr r' (rowL r' z)) := by
    simp [Jg, ContinuousLinearMap.sum_apply]
  rw [this]; exact rowL_sum_embL _ r

end RowData

/-! ### Block operators in rows -/

open FrozenCGMT.Est (Emat)

lemma rowL_clm_bd (A B : Matrix K K ℝ) (r : ι ⊕ κ) (z : Sp) :
    rowL r (clm (bd A B) z) = mclm (Sum.elim (fun _ => A) (fun _ => B) r) (rowL r z) := by
  have h := ofLp_apply (clm (bd (ι := ι) (κ := κ) A B)) z
  rw [mat_clm] at h
  ext a
  have ha := congrFun h (r, a)
  rw [rowL_apply, mclm_apply]
  refine ha.trans ?_
  rcases r with i | j
  · simp [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, bd, ite_mul,
      Finset.sum_ite_eq, rowL_apply]
  · simp [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, bd, ite_mul,
      Finset.sum_ite_eq, rowL_apply]

lemma rowL_clm_E (i : ι) (j : κ) (w : Sp) (r : ι ⊕ κ) :
    rowL r (clm (Emat (K := K) i j) w) =
      if r = Sum.inl i then rowL (Sum.inr j) w else if r = Sum.inr j then rowL (Sum.inl i) w else 0 := by
  have h := ofLp_apply (clm (Emat (K := K) i j)) w
  rw [mat_clm] at h
  ext a
  have ha := congrFun h (r, a)
  rw [rowL_apply]
  refine ha.trans ?_
  rcases r with i' | j'
  · by_cases hi : i' = i
    · subst hi
      simp [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, Emat, rowL_apply, ite_and,
        Finset.sum_ite_eq, Finset.sum_ite_eq']
    · simp [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, Emat, rowL_apply, hi]
  · by_cases hj : j' = j
    · subst hj
      simp [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, Emat, rowL_apply, ite_and,
        Finset.sum_ite_eq, Finset.sum_ite_eq']
    · simp [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, Emat, rowL_apply, hj]

lemma bd_transpose (A B : Matrix K K ℝ) : (bd (ι := ι) (κ := κ) A B)ᵀ = bd Aᵀ Bᵀ := by
  ext ⟨r, a⟩ ⟨r', b⟩
  rcases r with i | j <;> rcases r' with i' | j' <;> simp [bd, transpose_apply, eq_comm]

lemma bd_posSemidef {A B : Matrix K K ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (bd (ι := ι) (κ := κ) A B).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · have hAt : Aᵀ = A := (by simpa [conjTranspose_eq_transpose_of_trivial] using hA.1 : A.IsSymm)
    have hBt : Bᵀ = B := (by simpa [conjTranspose_eq_transpose_of_trivial] using hB.1 : B.IsSymm)
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, bd_transpose, hAt, hBt]
  · rw [posSemidef_iff_dotProduct_mulVec] at hA hB
    have e : star x ⬝ᵥ bd (ι := ι) (κ := κ) A B *ᵥ x =
        ∑ i, (fun a => x (Sum.inl i, a)) ⬝ᵥ A *ᵥ (fun a => x (Sum.inl i, a)) +
        ∑ j, (fun a => x (Sum.inr j, a)) ⬝ᵥ B *ᵥ (fun a => x (Sum.inr j, a)) := by
      simp only [star_trivial, dotProduct, mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type, bd,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero,
        zero_add]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_ <;> congr 1 <;>
        rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)] <;> simp
    rw [e]
    refine add_nonneg (Finset.sum_nonneg fun i _ => ?_) (Finset.sum_nonneg fun j _ => ?_)
    · simpa using hA.2 (fun a => x (Sum.inl i, a))
    · simpa using hB.2 (fun a => x (Sum.inr j, a))

/-- Columns of `𝒢^{1/2}`: `Σ_p w_p w_pᵀ = 𝒢` for `𝒢 ⪰ 0`. -/
lemma exists_cols {G : Matrix Ix Ix ℝ} (hG : G.PosSemidef) :
    ∃ w : Ix → Ix → ℝ, ∑ p, vecMulVec (w p) (w p) = G := by
  open scoped MatrixOrder in
  set M := CFC.sqrt G
  have h0 : 0 ≤ G := Matrix.nonneg_iff_posSemidef.2 hG
  have hMM : M * M = G := CFC.sqrt_mul_sqrt_self G h0
  have hMt : Mᵀ = M := by
    have : M.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg G)
    have := this.1
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this
  refine ⟨fun p q => M q p, ?_⟩
  ext a b
  rw [Matrix.sum_apply, ← hMM, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [vecMulVec_apply, show M k b = M b k by simpa using congrFun (congrFun hMt b) k]

namespace RowData

variable (D : RowData ι κ K)

lemma inner_Jg (x w : Sp) : ⟪D.Jg x, w⟫ = ∑ r, ⟪D.Jr r (rowL r x), rowL r w⟫ := by
  rw [inner_rows]; simp_rw [D.rowL_Jg]

lemma Jg_norm (z : Sp) : ‖D.Jg z‖ ≤ ‖z‖ := by
  have h : ‖D.Jg z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← sum_norm_rowL_sq (D.Jg z), ← sum_norm_rowL_sq z]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [D.rowL_Jg]
    exact pow_le_pow_left₀ (norm_nonneg _) (D.hJn r _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

lemma Jg_invol (z : Sp) : D.Jg (D.Jg z) = z :=
  eq_of_rows fun r => by rw [D.rowL_Jg, D.rowL_Jg, D.hJJ]

lemma Jg_embL (r : ι ⊕ κ) (v : EK) : D.Jg (embL r v) = embL r (D.Jr r v) := by
  refine eq_of_rows fun r' => ?_
  rw [D.rowL_Jg]
  by_cases h : r' = r
  · subst h; rw [rowL_embL_self, rowL_embL_self]
  · rw [rowL_embL_ne h, rowL_embL_ne h, map_zero]

lemma Jg_E (i : ι) (j : κ) (w : Sp) : ⟪D.Jg (clm (Emat (K := K) i j) w), w⟫ = 0 := by
  rw [D.inner_Jg, Fintype.sum_eq_add (Sum.inl i) (Sum.inr j) Sum.inl_ne_inr]
  · rw [rowL_clm_E, rowL_clm_E, if_pos rfl, if_neg Sum.inr_ne_inl, if_pos rfl, D.hJLR i j,
      ContinuousLinearMap.neg_apply, inner_neg_left,
      J_symm (D.hJn _) (D.hJJ _) (rowL (Sum.inl i) w), real_inner_comm (rowL (Sum.inl i) w)]
    ring
  · rintro r ⟨h1, h2⟩
    rw [rowL_clm_E, if_neg h1, if_neg h2, map_zero, inner_zero_left]

lemma rowL_clm_neg_bd (A B : Matrix K K ℝ) (r : ι ⊕ κ) (z : Sp) :
    rowL r (clm (-bd A B) z) = mclm (-Sum.elim (fun _ => A) (fun _ => B) r) (rowL r z) := by
  have h1 : clm (-bd (ι := ι) (κ := κ) A B) = -clm (bd A B) := map_neg _ _
  have h2 : mclm (-Sum.elim (fun _ : ι => A) (fun _ : κ => B) r) =
      -mclm (Sum.elim (fun _ : ι => A) (fun _ : κ => B) r) := map_neg _ _
  rw [h1, h2, ContinuousLinearMap.neg_apply, map_neg, rowL_clm_bd, ContinuousLinearMap.neg_apply]

lemma Jg_D (z w : Sp) : D.μ * ‖w‖ ^ 2 ≤ ⟪D.Jg (fderiv ℝ D.gf z w), w⟫ := by
  rw [D.inner_Jg, ← sum_norm_rowL_sq w, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [D.rowL_D1]; exact D.hpos r _ _

lemma D3_bound (z : Sp) : ‖fderiv ℝ (fderiv ℝ D.gf) z‖ ≤ max D.c₃ 0 := by
  set C := max D.c₃ 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ContinuousLinearMap.opNorm_le_bound₂ _ hC fun u v => ?_
  have h : ‖fderiv ℝ (fderiv ℝ D.gf) z u v‖ ^ 2 ≤ (C * ‖u‖ * ‖v‖) ^ 2 := by
    rw [← sum_norm_rowL_sq (fderiv ℝ (fderiv ℝ D.gf) z u v)]
    have hr : ∀ r, ‖rowL r (fderiv ℝ (fderiv ℝ D.gf) z u v)‖ ^ 2 ≤
        C ^ 2 * (‖rowL r u‖ ^ 2 * ‖v‖ ^ 2) := fun r => by
      rw [D.rowL_D2]
      have h1 := (fderiv ℝ (fderiv ℝ (D.gr r)) (rowL r z)).le_opNorm₂ (rowL r u) (rowL r v)
      have h2 : ‖fderiv ℝ (fderiv ℝ (D.gr r)) (rowL r z)‖ ≤ C := (D.h3 r _).trans (le_max_left _ _)
      have h3 : ‖rowL r v‖ ≤ ‖v‖ := norm_rowL_le r v
      have h4 : ‖fderiv ℝ (fderiv ℝ (D.gr r)) (rowL r z) (rowL r u) (rowL r v)‖ ≤ C * ‖rowL r u‖ * ‖v‖ :=
        h1.trans (by gcongr)
      have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      nlinarith [h5]
    calc ∑ r, ‖rowL r (fderiv ℝ (fderiv ℝ D.gf) z u v)‖ ^ 2 ≤ ∑ r, C ^ 2 * (‖rowL r u‖ ^ 2 * ‖v‖ ^ 2) :=
          Finset.sum_le_sum fun r _ => hr r
      _ = (C * ‖u‖ * ‖v‖) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, sum_norm_rowL_sq]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

lemma g3_poly : PolyGrowth (fun z : Sp => ‖fderiv ℝ (fderiv ℝ D.gf) z‖) :=
  ⟨max D.c₃ 0, 0, fun z => by
    rw [abs_of_nonneg (norm_nonneg _), pow_zero, mul_one]; exact D.D3_bound z⟩

end RowData

/-! ### The frozen model and its coordinates -/

/-- Covariance and Onsager matrices with the properties of `def:fp` (`Q ⪰ 0`, `χ⁰` symmetric, `𝒮₀ ∈ 𝒫`). -/
structure OnsData (D : RowData ι κ K) where
  QL : Matrix K K ℝ
  QR : Matrix K K ℝ
  χL : Matrix K K ℝ
  χR : Matrix K K ℝ
  hQL : QL.PosSemidef
  hQR : QR.PosSemidef
  hχL : χLᵀ = χL
  hχR : χRᵀ = χR
  hcL : ∀ i w, 0 ≤ ⟪D.Jr (Sum.inl i) (mclm (-χR) w), w⟫
  hcR : ∀ j w, 0 ≤ ⟪D.Jr (Sum.inr j) (mclm (-((nR / pR) • χL)) w), w⟫

/-- The number of Gaussian coordinates (minus one): the `X_ij` and the coordinates of `ψ`. -/
def NC (ι κ K : Type*) [Fintype ι] [Fintype κ] [Fintype K] : ℕ :=
  Fintype.card ((ι × κ) ⊕ Option ((ι ⊕ κ) × K)) - 1

lemma card_NC : Fintype.card ((ι × κ) ⊕ Option Ix) = NC ι κ K + 1 :=
  (Nat.sub_add_cancel Fintype.card_pos).symm

/-- The labelling of the Gaussian coordinates. -/
noncomputable def eC : Fin (NC ι κ K + 1) ≃ (ι × κ) ⊕ Option Ix :=
  (Fintype.equivFinOfCardEq (card_NC (ι := ι) (κ := κ) (K := K))).symm

namespace OnsData

variable {D : RowData ι κ K} (O : OnsData D)

lemma npos : 0 ≤ nR / pR := by positivity

/-- `𝒢(Q) = I ⊗ Q_R ⊕ I ⊗ (n/p)Q_L`. -/
noncomputable def Gq : Matrix Ix Ix ℝ := bd O.QR ((nR / pR) • O.QL)

lemma Gq_psd : O.Gq.PosSemidef := bd_posSemidef O.hQR (O.hQL.smul npos)

/-- The source vectors: the columns of `𝒢^{1/2}`. -/
noncomputable def wS (l : Option Ix) : Ix → ℝ :=
  Option.elim l 0 (Classical.choose (exists_cols O.Gq_psd))

lemma hw : ∑ l, vecMulVec (O.wS l) (O.wS l) = bd O.QR ((nR / pR) • O.QL) := by
  rw [Fintype.sum_option]
  simp only [wS, Option.elim_none, Option.elim_some, vecMulVec_zero, zero_add]
  exact Classical.choose_spec (exists_cols O.Gq_psd)

/-- `𝒮₀ = -(I ⊗ χ⁰_R ⊕ I ⊗ (n/p)χ⁰_L)`. -/
noncomputable def S0m : Matrix Ix Ix ℝ := -bd O.χR ((nR / pR) • O.χL)

lemma S0m_symm : O.S0mᵀ = O.S0m := by
  rw [S0m, transpose_neg, bd_transpose, transpose_smul, O.hχL, O.hχR]

lemma JS0 (w : Sp) : 0 ≤ ⟪D.Jg (clm O.S0m w), w⟫ := by
  rw [D.inner_Jg]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [S0m, RowData.rowL_clm_neg_bd]
  rcases r with i | j
  · exact O.hcL i _
  · exact O.hcR j _

end OnsData

namespace RowData

variable (D : RowData ι κ K)

/-- The couplings: `M_c = p^{-1/2} E_ij` on `X`-coordinates, `0` on `ψ`-coordinates. -/
noncomputable def Mc (c : Fin (NC ι κ K + 1)) : Sp →L[ℝ] Sp :=
  Sum.elim (fun ij : ι × κ => clm ((Real.sqrt pR)⁻¹ • Emat ij.1 ij.2)) (fun _ => 0) (eC c)

/-- The sources: `n_c = 0` on `X`-coordinates, `w_l` on `ψ`-coordinates. -/
noncomputable def nc (O : OnsData D) (c : Fin (NC ι κ K + 1)) : Sp :=
  Sum.elim (fun _ => 0) (fun l => toLp 2 (O.wS l)) (eC c)

lemma clm_smul' (s : ℝ) (A : Matrix Ix Ix ℝ) : clm (s • A) = s • clm A :=
  map_smul (Matrix.toEuclideanCLM (n := Ix) (𝕜 := ℝ)) s A

lemma JM (c : Fin (NC ι κ K + 1)) (w : Sp) : ⟪D.Jg (Mc c w), w⟫ = 0 := by
  unfold Mc
  rcases eC c with ⟨i, j⟩ | l
  · simp only [Sum.elim_inl]
    rw [clm_smul', ContinuousLinearMap.smul_apply, map_smul, real_inner_smul_left, D.Jg_E, mul_zero]
  · simp

lemma Mc_symm (c : Fin (NC ι κ K + 1)) (v w : Sp) : ⟪Mc c v, w⟫ = ⟪v, Mc c w⟫ := by
  unfold Mc
  rcases eC c with ⟨i, j⟩ | l
  · simp only [Sum.elim_inl]
    exact clm_symm (by rw [transpose_smul, Est.Emat_transpose]) v w
  · simp

/-- **The frozen-path model** of the row problem `D` with Onsager data `O`. -/
noncomputable def model (O : OnsData D) : Frozen.Model Sp (NC ι κ K) := Frozen.BD.toModel {
  μ := D.μ
  hμ := D.hμ
  J := D.Jg
  M := Mc
  nv := D.nc O
  S0 := clm O.S0m
  gf := D.gf
  hgf := D.contDiff_gf.of_le (by norm_num)
  hJ := D.Jg_norm
  hJJ := D.Jg_invol
  hJM := D.JM
  hJS := O.JS0
  hJf := D.Jg_D
  symM := Mc_symm
  symS := clm_symm O.S0m_symm
  symf := D.gf_symm
  split c := by
    unfold Mc nc
    rcases eC c with ij | l
    · exact Or.inr rfl
    · exact Or.inl rfl
  g3 := D.g3_poly }

end RowData

namespace RowData

variable (D : RowData ι κ K)

/-- **The frozen model in coordinates.** -/
noncomputable def coords (O : OnsData D) : Coords (D.model O) (Option Ix) where
  e := eC
  w := O.wS
  QL := O.QL
  QR := O.QR
  χ0L := O.χL
  χ0R := O.χR
  T := D.Tz
  F := D.Fz
  hMX i j := by simp [model, Frozen.BD.toModel, Mc]
  hnX i j := by simp [model, Frozen.BD.toModel, nc]
  hMψ l := by simp [model, Frozen.BD.toModel, Mc]
  hnψ l := by simp [model, Frozen.BD.toModel, nc]
  hw := O.hw
  hS0 := rfl
  hD3 z u := D.hD3 z u
  hD4 z a b := D.hD4 z a b
  hT := D.hT

/-- **(A1) for the constructed model.** -/
noncomputable def rowSep (O : OnsData D) : RowSep (D.coords O) where
  fr := D.fr
  gr := D.gr
  hfr := D.hfr
  hgr r := (D.hc r).of_le (by norm_num)
  pfr := D.pfr
  hg3r r := ⟨max D.c₃ 0, 0, fun y => by
    rw [abs_of_nonneg (norm_nonneg _), pow_zero, mul_one]; exact (D.h3 r y).trans (le_max_left _ _)⟩
  hgf z := rfl
  Jr := D.Jr
  hJ := D.Jg_embL

/-- The conditions of `MHyps` on the constants alone. -/
structure QOk (Q : Consts ι κ) : Prop where
  hφ₁ : 2 ≤ Q.φ₁ ∧ 2 * Q.α ≤ Q.φ₁
  hφ₂ : 2 ≤ Q.φ₂ ∧ 2 * Q.α ≤ Q.φ₂
  hπ₀ : 1 ≤ Q.π₀ ∧ Q.α ≤ Q.π₀

/-- **The hypotheses of the main theorems hold for the constructed model.** -/
theorem mhyps (O : OnsData D) {Q : Consts ι κ} (hμ : D.μ = Q.μ) (h3 : D.c₃ = Q.c₃) (h4 : D.c₄ = Q.c₄)
    (hQ : QOk Q) : MHyps (D.coords O) Q where
  hμ := hμ.symm
  hT z r := h3 ▸ triB_t3 (D.h3 r) (rowL r z)
  hF z r := h4 ▸ quadB_t4 (D.h4 r) (rowL r z)
  hφ₁ := hQ.hφ₁
  hφ₂ := hQ.hφ₂
  hπ₀ := hQ.hπ₀

end RowData

/-! ### Row problems with random inputs and the population fixed point -/

/-- Regularity of a row problem: `S = 0`, `g(ξ,·) ∈ C³` with symmetric Jacobian (the gradient of `f(ξ,·)`), and
bounded third and fourth derivatives of `f`. -/
structure RowReg {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (c₃ c₄ : ℝ) : Prop where
  hS : F.S = 0
  hc : ∀ ξ, ContDiff ℝ 3 (F.g ξ)
  hsym : ∀ ξ y v w, ⟪fderiv ℝ (F.g ξ) y v, w⟫ = ⟪v, fderiv ℝ (F.g ξ) y w⟫
  hgrad : ∀ ξ y, HasFDerivAt (F.f ξ) (innerSL ℝ (F.g ξ y)) y
  hpf : ∀ ξ, PolyGrowth (F.f ξ)
  h3 : ∀ ξ y, ‖fderiv ℝ (fderiv ℝ (F.g ξ)) y‖ ≤ c₃
  h4 : ∀ ξ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (F.g ξ))) y‖ ≤ c₄

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL]
  [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

/-- The hypotheses of the population problem: (A1)–(A3) row-wise (`RowReg`), a common `μ`, `J_R = -J_L`,
probability laws for the row inputs, `E|∇f(0;ξ)|² < ∞`, and the conditions on the constants. -/
structure PopHyp (Q : Consts ι κ) (FL : RowSide ΞL K) (FR : RowSide ΞR K) (PL : Measure ΞL)
    (PR : Measure ΞR) : Prop where
  regL : RowReg FL Q.c₃ Q.c₄
  regR : RowReg FR Q.c₃ Q.c₄
  hμL : FL.μ = Q.μ
  hμR : FR.μ = Q.μ
  hJ : FR.J = -FL.J
  probL : IsProbabilityMeasure PL
  probR : IsProbabilityMeasure PR
  hgL : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 2) PL
  hgR : Integrable (fun ς => ‖FR.g ς 0‖ ^ 2) PR
  hQ : RowData.QOk Q

/-- A solution of the population fixed-point equations (`def:fp`) with symmetric Onsager matrices. -/
structure PopSol (Q : Consts ι κ) (FL : RowSide ΞL K) (FR : RowSide ΞR K) (PL : Measure ΞL)
    (PR : Measure ΞR) where
  QL : Matrix K K ℝ
  QR : Matrix K K ℝ
  tL : Cone FL.J
  tR : Cone FR.J
  hQL : QL.PosSemidef
  hQR : QR.PosSemidef
  htL : (tL : Matrix K K ℝ)ᵀ = tL
  htR : (tR : Matrix K K ℝ)ᵀ = tR
  eQL : ∀ a b, ∫ ξ, YQ (FL.withT tL) QR a b ξ ∂PL = QL a b
  eQR : ∀ a b, ∫ ς, YQ (FR.withT tR) (Q.α • QL) a b ς ∂PR = QR a b
  etL : ∀ a b, -∫ ς, Yχ (FR.withT tR) (Q.α • QL) a b ς ∂PR = (tL : Matrix K K ℝ) a b
  etR : ∀ a b, -(Q.α * ∫ ξ, Yχ (FL.withT tL) QR a b ξ ∂PL) = (tR : Matrix K K ℝ) a b
  bound : QL.trace + Q.α⁻¹ * QR.trace ≤
    (Q.μ ^ 2)⁻¹ * ((∫ ξ, ‖FL.g ξ 0‖ ^ 2 ∂PL) + Q.α⁻¹ * ∫ ς, ‖FR.g ς 0‖ ^ 2 ∂PR)

/-- **`prop:fp-exist`, population form**: under `PopHyp`, the population fixed point exists. -/
theorem popSol_exists {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K} {PL : Measure ΞL}
    {PR : Measure ΞR} (H : PopHyp Q FL FR PL PR) : Nonempty (PopSol Q FL FR PL PR) := by
  let D : FPData ΞL ΞR K := ⟨FL, FR, PL, PR, Q.α⟩
  have HH : FPHyp D := ⟨H.probL, H.probR, Q.hα, H.hJ, H.hμR.trans H.hμL.symm, H.hgL, H.hgR⟩
  have HS : FPSym D :=
    ⟨⟨H.regL.hsym, fun v w => by simp [D, H.regL.hS]⟩, ⟨H.regR.hsym, fun v w => by simp [D, H.regR.hS]⟩⟩
  obtain ⟨x, hxS, hx, hfp, hb⟩ := FPData.fp_exist_sym HH HS
  set v : D.Dset := ⟨x, hx⟩
  have h0 : D.QLo v = gm 0 x := by rw [← hfp]; simp [FPData.Φ, v]
  have h1 : D.QRo v = gm 1 x := by rw [← hfp]; simp [FPData.Φ, v]
  have h2 : -D.χRo v = gm 2 x := by rw [← hfp]; simp [FPData.Φ, v]
  have h3 : -(D.α • D.χLo v) = gm 3 x := by rw [← hfp]; simp [FPData.Φ, v]
  refine ⟨PopSol.mk (gm 0 x) (gm 1 x) (D.tL v) (D.tR v) hx.1 hx.2.1 hxS.2.1 hxS.2.2
    (fun a b => ?_) (fun a b => ?_) (fun a b => ?_) (fun a b => ?_) ?_⟩
  · simp_rw [YQ_withT]; exact congrFun (congrFun h0 a) b
  · simp_rw [YQ_withT]; exact congrFun (congrFun h1 a) b
  · simp_rw [Yχ_withT]; exact congrFun (congrFun h2 a) b
  · simp_rw [Yχ_withT]; exact congrFun (congrFun h3 a) b
  · have := hb
    simp only [FPData.Bc, D] at this
    rwa [H.hμL] at this

namespace PopHyp

variable {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR}
  (H : PopHyp Q FL FR PL PR)

/-- The row data of the inputs `(ξ, ς)`: `g_i = g^L(ξ_i, ·)`, `g_j = g^R(ς_j, ·)`. -/
noncomputable def rowData (ξ : ι → ΞL) (ς : κ → ΞR) : RowData ι κ K where
  μ := Q.μ
  hμ := Q.hμ
  c₃ := Q.c₃
  c₄ := Q.c₄
  gr := Sum.elim (fun i => FL.g (ξ i)) (fun j => FR.g (ς j))
  fr := Sum.elim (fun i => FL.f (ξ i)) (fun j => FR.f (ς j))
  Jr := Sum.elim (fun _ => FL.J) (fun _ => FR.J)
  hc r := by rcases r with i | j; exacts [H.regL.hc _, H.regR.hc _]
  hsym r := by rcases r with i | j; exacts [H.regL.hsym _, H.regR.hsym _]
  hpos r y w := by
    rcases r with i | j
    · have h := FL.hpos (ξ i) y w
      simpa [H.regL.hS, H.hμL] using h
    · have h := FR.hpos (ς j) y w
      simpa [H.regR.hS, H.hμR] using h
  hJn r := by rcases r with i | j; exacts [FL.hJ, FR.hJ]
  hJJ r := by rcases r with i | j; exacts [FL.hJJ, FR.hJJ]
  hJLR i j := H.hJ
  h3 r := by rcases r with i | j; exacts [H.regL.h3 _, H.regR.h3 _]
  h4 r := by rcases r with i | j; exacts [H.regL.h4 _, H.regR.h4 _]
  hfr r := by rcases r with i | j; exacts [H.regL.hgrad _, H.regR.hgrad _]
  pfr r := by rcases r with i | j; exacts [H.regL.hpf _, H.regR.hpf _]

end PopHyp

namespace PopSol

variable {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR}
  (S : PopSol Q FL FR PL PR)

/-- `χ⁰_L = E Y^χ_L`. -/
noncomputable def χL : Matrix K K ℝ := Matrix.of fun a b => ∫ ξ, Yχ (FL.withT S.tL) S.QR a b ξ ∂PL
/-- `χ⁰_R = E Y^χ_R`. -/
noncomputable def χR : Matrix K K ℝ := Matrix.of fun a b => ∫ ς, Yχ (FR.withT S.tR) (Q.α • S.QL) a b ς ∂PR

lemma χR_eq : S.χR = -(S.tL : Matrix K K ℝ) := by
  ext a b; rw [Matrix.neg_apply, ← S.etL a b, neg_neg]; rfl

lemma αχL_eq : Q.α • S.χL = -(S.tR : Matrix K K ℝ) := by
  ext a b; rw [Matrix.neg_apply, ← S.etR a b, neg_neg]; rfl

/-- The Onsager data of the population fixed point. -/
noncomputable def onsData (H : PopHyp Q FL FR PL PR) (ξ : ι → ΞL) (ς : κ → ΞR) :
    OnsData (H.rowData ξ ς) where
  QL := S.QL
  QR := S.QR
  χL := S.χL
  χR := S.χR
  hQL := S.hQL
  hQR := S.hQR
  hχL := by
    have h : S.χL = -(Q.α⁻¹ • (S.tR : Matrix K K ℝ)) := by
      rw [← smul_neg, ← S.αχL_eq, smul_smul, inv_mul_cancel₀ Q.hα.ne', one_smul]
    rw [h, transpose_neg, transpose_smul, S.htR]
  hχR := by rw [S.χR_eq, transpose_neg, S.htL]
  hcL i w := by
    show 0 ≤ ⟪FL.J (mclm (-S.χR) w), w⟫
    rw [S.χR_eq, neg_neg]; exact S.tL.2 w
  hcR j w := by
    show 0 ≤ ⟪FR.J (mclm (-((nR / pR) • S.χL)) w), w⟫
    rw [np_ratio Q, S.αχL_eq, neg_neg]; exact S.tR.2 w

variable (H : PopHyp Q FL FR PL PR) (ξ : ι → ΞL) (ς : κ → ΞR)

/-- The frozen model of the inputs `(ξ, ς)` at the population fixed point. -/
noncomputable abbrev mdl : Frozen.Model Sp (NC ι κ K) := (H.rowData ξ ς).model (S.onsData H ξ ς)
/-- Its coordinates. -/
noncomputable abbrev crd : Coords (S.mdl H ξ ς) (Option Ix) := (H.rowData ξ ς).coords (S.onsData H ξ ς)
/-- Its row-separable structure. -/
noncomputable abbrev rsp : RowSep (S.crd H ξ ς) := (H.rowData ξ ς).rowSep (S.onsData H ξ ς)

theorem mhyps : MHyps (S.crd H ξ ς) Q := (H.rowData ξ ς).mhyps _ rfl rfl rfl H.hQ

/-- **The population fixed point holds for the constructed model.** -/
theorem popFP : PopFP (S.crd H ξ ς) Q (FL.withT S.tL) (FR.withT S.tR) PL PR where
  hQL := S.eQL
  hQR := S.eQR
  hχL a b := rfl
  hχR a b := rfl

/-- **The constructed model has the row inputs `(ξ, ς)`.** -/
theorem rowInputs : RowInputs (S.rsp H ξ ς) (FL.withT S.tL) (FR.withT S.tR) ξ ς where
  hgL i := rfl
  hgR j := rfl
  hfL i := rfl
  hfR j := rfl
  hSL i := by
    ext v a
    simp only [S0r, Ablk, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, Sum.elim_inl]
    show -∑ b, S.χR a b * v b = (FL.S + mclm (S.tL : Matrix K K ℝ)) v a
    rw [H.regL.hS, zero_add, mclm_apply, S.χR_eq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [Matrix.neg_apply]; ring
  hSR j := by
    ext v a
    simp only [S0r, Ablk, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, Sum.elim_inr]
    show -∑ b, ((nR / pR) • S.χL) a b * v b = (FR.S + mclm (S.tR : Matrix K K ℝ)) v a
    rw [H.regR.hS, zero_add, mclm_apply, np_ratio Q, S.αχL_eq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [Matrix.neg_apply]; ring

end PopSol

/-! ### `thm:main` and `cor:rowlaw` at the population fixed point -/

namespace PopSol

variable {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR}
  (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)

/-- **`thm:main`, first display, at the population fixed point, random row inputs (quenched).** For row inputs
`(ξ, ς)` in the good events, the frozen path of the constructed model satisfies
`‖β(s)‖ ≤ n^{-1/2}((1+d)e^K − 1)` for all `s ∈ [0,1]`. No fixed point is assumed: one exists by
`popSol_exists`. -/
theorem first [Nonempty K] {ξ : ι → ΞL} {ς : κ → ΞR} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hg0 : ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 + ∑ j, ‖FR.g (ς j) 0‖ ^ 2 ≤ c₀ ^ 2 * nR) {d : ℝ} (hd : 0 ≤ d)
    (hL : GoodL (S.crd H ξ ς) Q (FL.withT S.tL) PL d ξ) (hR : GoodR (S.crd H ξ ς) Q (FR.withT S.tR) PR d ς) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv (S.crd H ξ ς) s‖ ≤
      Q.s⁻¹ * ((1 + d) * Real.exp (Kbc (S.crd H ξ ς) Q K c₀) - 1) :=
  iid_first (S.mhyps H ξ ς) (S.rowInputs H ξ ς) (S.popFP H ξ ς) hc₀ hg0 hd hL hR

/-- The family of constructed models over the row inputs (all sharing the linear data and the fixed point). -/
noncomputable def family (w₀ : (ι → ΞL) × (κ → ΞR)) :
    IIDFam Q (FL.withT S.tL) (FR.withT S.tR) (Option Ix) (NC ι κ K) where
  m w := S.mdl H w.1 w.2
  C w := S.crd H w.1 w.2
  R w := S.rsp H w.1 w.2
  RI w := S.rowInputs H w.1 w.2
  H w := S.mhyps H w.1 w.2
  m₀ := S.mdl H w₀.1 w₀.2
  C₀ := S.crd H w₀.1 w₀.2
  lin := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  hQL _ := rfl
  hQR _ := rfl
  hχL _ := rfl
  hχR _ := rfl

/-- **`thm:main`, order parameters, joint law of row inputs and Gaussians, at the population fixed point.**
Under `PopHyp` and `E‖∇f(0;ξ)‖⁴ < ∞`, the probability under `(P_L^{⊗n} ⊗ P_R^{⊗p}) ⊗ γ` that an order parameter
deviates from its target by more than `((1+d)e^K − 1 + t)/√n` is at most the row-input bound plus `V/t²`. -/
theorem joint_order [Nonempty K] [Nonempty ι] [Nonempty κ] (w₀ : (ι → ΞL) × (κ → ΞR))
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {d cL cR : ℝ} (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR) (i : Fin 4 × K × K) {t : ℝ} (ht : 0 < t) :
    haveI := H.probL; haveI := H.probR
    (((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod (gaussPi (NC ι κ K + 1)))
      {p | ((1 + d) * Real.exp (Kbc (S.family H w₀).C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))) - 1 + t) /
          Q.s ≤ |ent ((S.family H w₀).m p.1) i (Frozen.Core.thS 1 p.2) - tgt (S.family H w₀).C₀ i|} ≤
      ((ENNReal.ofReal (∑ a, ∑ b, (variance (YQ (FL.withT S.tL) S.QR a b) PL +
          variance (Yχ (FL.withT S.tL) S.QR a b) PL) / d ^ 2) +
          ENNReal.ofReal ((∫ x, ‖FL.g x 0‖ ^ 2 ∂PL) / cL ^ 2)) +
      (ENNReal.ofReal (∑ a, ∑ b, Q.α * (variance (YQ (FR.withT S.tR) (Q.α • S.QL) a b) PR +
          variance (Yχ (FR.withT S.tR) (Q.α • S.QL) a b) PR) / d ^ 2) +
        ENNReal.ofReal ((∫ x, ‖FR.g x 0‖ ^ 2 ∂PR) / cR ^ 2))) +
      ENNReal.ofReal (Vc (S.family H w₀).C₀ Q (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)) / t ^ 2) := by
  haveI := H.probL; haveI := H.probR
  exact FrozenCGMT.Bridge.joint_order (S.family H w₀) PL PR (S.popFP H w₀.1 w₀.2) hg4L hg4R hd hcL hcR i ht

end PopSol
