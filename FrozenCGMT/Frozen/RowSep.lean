/-
**Row separability and the decoupling at `s = 0`.**

`RowSep C` records (A1) for the frozen model in coordinates: `f(z) = Σ_r f_r(z_r)` with row gradients `g_r = ∇f_r`,
and `J` acts row by row. The Onsager term is row-block-diagonal by `Coords.hS0`. Each row `r` then carries its own
`k`-dimensional frozen model `rowModel R r` (no `X`-coupling, noise `rowL_r(n_c)`, Onsager block `−χ⁰_R` or
`−(n/p)χ⁰_L`, gradient `g_r`). When `a = 0` (in particular at `s = 0`):
* `x_θ = Σ_r embL_r(x_θ^{(r)})` (`X_rows`), by uniqueness of the saddle point;
* `H_θ⁻¹ embL_r = embL_r (H_θ^{(r)})⁻¹` (`HiX_rows`): the response is row-block-diagonal;
* `Ω_θ(x_θ) = Σ_r Ω^{(r)}_θ(x^{(r)}_θ)` (`Ω_rows`).
-/
import FrozenCGMT.Frozen.RowObs

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (bd vn OpLe Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

/-! ### Row algebra -/

lemma rowL_embL_self (r : ι ⊕ κ) (y : EK) : rowL (ι := ι) (κ := κ) r (embL r y) = y := by
  ext a; simp [rowL_apply, embL_apply]

lemma rowL_embL_ne {r r' : ι ⊕ κ} (h : r' ≠ r) (y : EK) :
    rowL (ι := ι) (κ := κ) r' (embL r y) = 0 := by
  ext a; simp [rowL_apply, embL_apply, h]

lemma rowL_sum_embL (y : ι ⊕ κ → EK) (r : ι ⊕ κ) :
    rowL (ι := ι) (κ := κ) r (∑ r', embL r' (y r')) = y r := by
  rw [map_sum, Finset.sum_eq_single r (fun r' _ h => rowL_embL_ne (Ne.symm h) _) (by simp),
    rowL_embL_self]

lemma sum_embL_rowL (z : Sp) : ∑ r, embL r (rowL r z) = z := by
  ext ⟨r, a⟩
  simp [embL_apply, rowL_apply, -Fintype.sum_sum_type, Finset.sum_ite_eq']

lemma eq_of_rows {z w : Sp} (h : ∀ r, rowL r z = rowL r w) : z = w := by
  rw [← sum_embL_rowL z, ← sum_embL_rowL w]; simp_rw [h]

lemma inner_rows (u v : Sp) : ⟪u, v⟫ = ∑ r, ⟪rowL r u, rowL r v⟫ := by
  simp only [PiLp.inner_apply, rowL_apply, Fintype.sum_prod_type]

lemma inner_embL_embL (r : ι ⊕ κ) (y w : EK) :
    ⟪embL (ι := ι) (κ := κ) r y, embL r w⟫ = ⟪y, w⟫ := by
  rw [inner_embL, rowL_embL_self]

lemma single_eq_embL (r : ι ⊕ κ) (a : K) :
    EuclideanSpace.single ((r, a) : Ix) (1 : ℝ) = embL r (EuclideanSpace.single a 1) := by
  ext ⟨r', b⟩
  by_cases h : r' = r
  · subst h; by_cases hb : b = a <;> simp [embL_apply, Pi.single_apply, hb]
  · simp [embL_apply, Pi.single_apply, h]

/-! ### Row separability -/

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

/-- The Onsager block of row `r`: `χ⁰_R` on `L`-rows, `(n/p)χ⁰_L` on `R`-rows. -/
noncomputable def Ablk {m : Frozen.Model Sp N} (C : Coords m Λ) : ι ⊕ κ → Matrix K K ℝ :=
  Sum.elim (fun _ => C.χ0R) (fun _ => (nR / pR) • C.χ0L)

/-- `𝒮₀` on row `r`: `v ↦ −A_r v`. -/
noncomputable def S0r {m : Frozen.Model Sp N} (C : Coords m Λ) (r : ι ⊕ κ) : EK →L[ℝ] EK :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => toLp 2 (fun a => -∑ b, Ablk C r a b * v b)
      map_add' := fun v w => by ext a; simp [mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c v => by
        ext a; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }

lemma rowL_S0 {m : Frozen.Model Sp N} (C : Coords m Λ) (r : ι ⊕ κ) (z : Sp) :
    rowL r (m.S0 z) = S0r C r (rowL r z) := by
  have hm : mat m.S0 = -bd C.χ0R ((nR / pR) • C.χ0L) := by rw [C.hS0, mat_clm]
  have h := ofLp_apply m.S0 z
  rw [hm] at h
  ext a
  have ha := congrFun h (r, a)
  simp only [rowL_apply, S0r, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply]
  refine ha.trans ?_
  rcases r with i | j
  · simp [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, bd, Ablk, ite_mul,
      Finset.sum_ite_eq, -neg_mul, Matrix.neg_apply, Finset.sum_neg_distrib]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]; simp
  · simp [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, bd, Ablk, ite_mul,
      Finset.sum_ite_eq, -neg_mul, Matrix.neg_apply, Finset.sum_neg_distrib]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]; simp

lemma S0_embL {m : Frozen.Model Sp N} (C : Coords m Λ) (r : ι ⊕ κ) (v : EK) :
    m.S0 (embL r v) = embL r (S0r C r v) := by
  refine eq_of_rows fun r' => ?_
  rw [rowL_S0 C]
  by_cases h : r' = r
  · subst h; rw [rowL_embL_self, rowL_embL_self]
  · rw [rowL_embL_ne h, rowL_embL_ne h, map_zero]

/-- **(A1) for the frozen model**: row-separable `f` and row-wise `J`. -/
structure RowSep {m : Frozen.Model Sp N} (C : Coords m Λ) where
  fr : ι ⊕ κ → EK → ℝ
  gr : ι ⊕ κ → EK → EK
  hfr : ∀ r y, HasFDerivAt (fr r) (innerSL ℝ (gr r y)) y
  hgr : ∀ r, ContDiff ℝ 3 (gr r)
  pfr : ∀ r, PolyGrowth (fr r)
  hg3r : ∀ r, PolyGrowth (fun y => ‖fderiv ℝ (fderiv ℝ (gr r)) y‖)
  hgf : ∀ z, m.gf z = ∑ r : ι ⊕ κ, embL r (gr r (rowL r z))
  Jr : ι ⊕ κ → EK →L[ℝ] EK
  hJ : ∀ r v, m.J (embL r v) = embL r (Jr r v)

namespace RowSep

lemma rowL_gf {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (r : ι ⊕ κ) (z : Sp) : rowL r (m.gf z) = R.gr r (rowL r z) := by
  rw [R.hgf z]; exact rowL_sum_embL _ r

lemma hasFDerivAt_gf {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (z : Sp) :
    HasFDerivAt m.gf (∑ r : ι ⊕ κ, embL r ∘L (fderiv ℝ (R.gr r) (rowL r z) ∘L rowL r)) z := by
  have h := HasFDerivAt.fun_sum (u := (univ : Finset (ι ⊕ κ))) fun r _ =>
    (embL r).hasFDerivAt.comp z ((((R.hgr r).differentiable (by norm_num)) _).hasFDerivAt.comp z
      (rowL r).hasFDerivAt)
  have e : m.gf = fun z => ∑ r : ι ⊕ κ, embL r (R.gr r (rowL r z)) := funext R.hgf
  rw [e]; exact h

lemma fderiv_gf_embL {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (z : Sp) (r : ι ⊕ κ) (w : EK) :
    fderiv ℝ m.gf z (embL r w) = embL r (fderiv ℝ (R.gr r) (rowL r z) w) := by
  rw [(R.hasFDerivAt_gf z).fderiv]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_eq_single r (fun r' _ h => by rw [rowL_embL_ne h, map_zero, map_zero]) (by simp),
    rowL_embL_self]

/-- The row model of row `r`. -/
noncomputable def rowModel {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (r : ι ⊕ κ) : Frozen.Model EK N := Frozen.BD.toModel {
  μ := m.μ
  hμ := m.hμ
  J := R.Jr r
  M := fun _ => 0
  nv := fun c => rowL r (m.nv c)
  S0 := S0r C r
  gf := R.gr r
  hgf := R.hgr r
  hJ := fun v => by
    have h : ‖m.J (embL r v)‖ ≤ ‖embL r v‖ := m.hJ _
    rwa [R.hJ, norm_embL, norm_embL] at h
  hJJ := fun v => by
    have h := m.hJJ (embL r v)
    rw [R.hJ, R.hJ] at h
    have := congrArg (rowL (ι := ι) (κ := κ) r) h
    rwa [rowL_embL_self, rowL_embL_self] at this
  hJM := fun c w => by simp
  hJS := fun v => by
    have h := m.hJS (embL r v)
    rwa [S0_embL C, R.hJ, inner_embL_embL] at h
  hJf := fun y w => by
    have h := m.hJf (embL r y) (embL r w)
    rwa [R.fderiv_gf_embL, rowL_embL_self, R.hJ, inner_embL_embL, norm_embL] at h
  symM := fun c v w => by simp
  symS := fun v w => by
    have h := m.symS (embL r v) (embL r w)
    rwa [S0_embL C, S0_embL C, inner_embL_embL, inner_embL_embL] at h
  symf := fun y v w => by
    have h := m.symf (embL r y) (embL r v) (embL r w)
    rwa [R.fderiv_gf_embL, R.fderiv_gf_embL, rowL_embL_self, inner_embL_embL, inner_embL_embL] at h
  split := fun c => Or.inl rfl
  g3 := R.hg3r r }

end RowSep

/-! ### Decoupling when `a = 0` -/

lemma rowL_gradΩ {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (r : ι ⊕ κ)
    (θ : Frozen.Par N) (hθ : θ.1 = 0) (x : Sp) :
    rowL r (m.gradΩ θ x) = (R.rowModel r).gradΩ θ (rowL r x) := by
  simp only [Frozen.Data.gradΩ, RowSep.rowModel, Frozen.BD.toModel, hθ, zero_mul, zero_smul, Finset.sum_const_zero, zero_add,
    map_add, map_sum, map_smul, R.rowL_gf, rowL_S0 C, ContinuousLinearMap.zero_apply, smul_zero]

/-- **The saddle point decouples**: for `a = 0`, `x_θ = Σ_r embL_r(x^{(r)}_θ)`. -/
theorem X_rows {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C)
    (θ : Frozen.Par N) (hθ : θ.1 = 0) : m.X θ = ∑ r, embL r ((R.rowModel r).X θ) := by
  set y : Sp := ∑ r, embL r ((R.rowModel r).X θ)
  have hy : m.gradΩ θ y = 0 := eq_of_rows fun r => by
    rw [rowL_gradΩ R r θ hθ, rowL_sum_embL, ((R.rowModel r).X_spec θ).1, map_zero]
  have hF := strongMono_slice (m.contDiff_Gmap.differentiable (by norm_num)) m.Gmap_pos θ
  refine strongMono_zero_unique m.hμ hF (m.Gmap_X θ) ?_
  change m.J (m.gradΩ θ y) = 0
  rw [hy, map_zero]

lemma rowL_X {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C)
    (θ : Frozen.Par N) (hθ : θ.1 = 0) (r : ι ⊕ κ) : rowL r (m.X θ) = (R.rowModel r).X θ := by
  rw [X_rows R θ hθ, rowL_sum_embL]

lemma Hop_embL {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C)
    (θ : Frozen.Par N) (hθ : θ.1 = 0) (x : Sp) (r : ι ⊕ κ) (v : EK) :
    m.Hop θ x (embL r v) = embL r ((R.rowModel r).Hop θ (rowL r x) v) := by
  rw [Frozen.Data.Hop_apply, Frozen.Data.Hop_apply]
  simp only [RowSep.rowModel, Frozen.BD.toModel, hθ, zero_mul, zero_smul, Finset.sum_const_zero, zero_add,
    ContinuousLinearMap.zero_apply, R.fderiv_gf_embL, S0_embL C, map_add, map_smul]

/-- **The response decouples**: for `a = 0`, `H_θ⁻¹ embL_r = embL_r (H^{(r)}_θ)⁻¹`. -/
theorem HiX_embL {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C)
    (θ : Frozen.Par N) (hθ : θ.1 = 0) (r : ι ⊕ κ) (v : EK) :
    m.HiX θ (embL r v) = embL r ((R.rowModel r).HiX θ v) := by
  rw [Frozen.Core.HiX_eq, Frozen.Core.HiX_eq]
  refine m.Hinv_eq_of θ (m.X θ) ?_
  rw [Hop_embL R θ hθ, rowL_X R θ hθ, Frozen.Model.Hop_Hinv]

/-- Diagonal row blocks of `H_θ⁻¹` are the row responses. -/
lemma Gm_rows {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C)
    (θ : Frozen.Par N) (hθ : θ.1 = 0) (r : ι ⊕ κ) (a b : K) :
    Gm (ι := ι) (κ := κ) (K := K) m θ (r, a) (r, b) =
      (R.rowModel r).HiX θ (EuclideanSpace.single b 1) a := by
  rw [Gm, mat_entry, single_eq_embL, single_eq_embL, HiX_embL R θ hθ, inner_embL_embL,
    EuclideanSpace.inner_single_left]
  simp

/-- The row-separable `f`: `f(z) = Σ_r f_r(z_r)`. -/
noncomputable def fsum {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (z : Sp) : ℝ :=
  ∑ r, R.fr r (rowL r z)

lemma hasFDerivAt_fsum {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (z : Sp) :
    HasFDerivAt (fsum R) (innerSL ℝ (m.gf z)) z := by
  have h := HasFDerivAt.fun_sum (u := (univ : Finset (ι ⊕ κ))) fun r _ =>
    (R.hfr r (rowL r z)).comp z (rowL r).hasFDerivAt
  refine HasFDerivAt.congr_fderiv (f := fsum R) h ?_
  ext w
  rw [ContinuousLinearMap.sum_apply]
  simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply]
  rw [inner_rows]
  simp_rw [R.rowL_gf]

lemma pg_fsum {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) : PolyGrowth (fsum R) :=
  PolyGrowth.sum univ fun r => (R.pfr r).comp (K := 1) fun z => by
    have := norm_rowL_le r z; linarith

/-- **The value decouples**: for `a = 0`, `Ω_θ(x) = Σ_r Ω^{(r)}_θ(x_r)`. -/
theorem Ω_rows {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C)
    (θ : Frozen.Par N) (hθ : θ.1 = 0) (x : Sp) :
    m.Ω (fsum R) θ x = ∑ r, (R.rowModel r).Ω (R.fr r) θ (rowL r x) := by
  have h1 : ∀ c, ⟪m.nv c, x⟫ = ∑ r, ⟪rowL r (m.nv c), rowL r x⟫ := fun c => inner_rows _ _
  have h2 : ⟪m.S0 x, x⟫ = ∑ r, ⟪S0r C r (rowL r x), rowL r x⟫ := by
    rw [inner_rows]; simp_rw [rowL_S0 C]
  simp only [Frozen.Core.Ω, RowSep.rowModel, Frozen.BD.toModel, hθ, zero_mul, Finset.sum_const_zero, zero_add, h1, h2, fsum]
  simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

end FrozenCGMT.Bridge
