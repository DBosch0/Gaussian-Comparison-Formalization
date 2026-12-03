/-
**Assembly of `thm:main`** (Paper I, `sec:proof-main`), first display: the Gram and response deviations of
the means are `O(n^{-1/2})` uniformly in `s ∈ [0,1]`.

* `Hyps`: the bounds of `eq:rowbounds`, `eq:detbounds`, `eq:Phiass` for the model in coordinates and one
  observable pair `(Π, Φ)`.
* `rec`: one realisation of the frozen path at `θ`, as the record `Est.Frozen` of the estimates, with
  `D_χ`, `D_Δ` the response and Gram deviations of `eq:decomp`.
* `RHS_rec`, `RHS2_rec`: the integrands of `prop:O1`, `prop:O2` are `rhs1`, `rhs2` of that record.
* `bound_O1`, `bound_O2`: `|d/ds E Φ(x_s)|`, `|d/ds E tr(ΠH_s⁻¹)|` are at most
  `A M₃/√n + (E Z⁴)^{1/2}(B 𝓔_χ + C 𝓔_Δ)` (`lem:crossing` + `lem:firstorder`).
-/
import FrozenCGMT.Frozen.Bridge
import FrozenCGMT.Gronwall

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Emat bd Smat Wmat Somat Rmat χL χR ΓL ΓR D4m Sym3 wv vn OpLe TriB QuadB fro Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "𝔾[" m' "]" => Gm (ι := ι) (κ := κ) (K := K) m'

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

/-- The hypotheses of `lem:crossing` / `lem:firstorder` for the model and one observable pair. -/
structure Hyps {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (P : Sp →L[ℝ] Sp)
    (o : Frozen.Obs Sp) : Prop where
  hμ : Q.μ = m.μ
  hT : ∀ z r, TriB (C.T z r) Q.c₃
  hF : ∀ z r, QuadB (C.F z r) Q.c₄
  hPs : ∀ u w, ⟪P u, w⟫ = ⟪u, P w⟫
  hP : OpLe (mat P) (Q.π₀ / nR)
  hg : ∀ z, vn (ofLp (o.gΦ z)) ≤ Q.φ₁ * (Real.sqrt nR + vn (ofLp z)) / nR
  hM : ∀ z, Est.MBound Q (mat (fderiv ℝ o.gΦ z)) (ofLp z)


/-- Response deviations `δχ_R = χ_R(H⁻¹) - χ⁰_R`, `δχ_L`. -/
noncomputable def dχR {m : Frozen.Model Sp N} (C : Coords m Λ) (G : Matrix Ix Ix ℝ) : Matrix K K ℝ := χR G - C.χ0R
noncomputable def dχL {m : Frozen.Model Sp N} (C : Coords m Λ) (G : Matrix Ix Ix ℝ) : Matrix K K ℝ := χL G - C.χ0L
/-- Gram deviations `Δ_R = Γ_R - Q_R`, `Δ_L`. -/
noncomputable def dΓR {m : Frozen.Model Sp N} (C : Coords m Λ) (x : Ix → ℝ) : Matrix K K ℝ := ΓR x - C.QR
noncomputable def dΓL {m : Frozen.Model Sp N} (C : Coords m Λ) (x : Ix → ℝ) : Matrix K K ℝ := ΓL x - C.QL

/-- `‖δχ‖`, the bound on `‖D_χ‖` used by `lem:firstorder`. -/
noncomputable def eχ {m : Frozen.Model Sp N} (C : Coords m Λ) (G : Matrix Ix Ix ℝ) : ℝ :=
  fro (dχR C G) + nR / pR * fro (dχL C G)
/-- `‖Δ‖`, the bound on `‖D_Δ‖`. -/
noncomputable def eΔ {m : Frozen.Model Sp N} (C : Coords m Λ) (x : Ix → ℝ) : ℝ :=
  fro (dΓR C x) + nR / pR * fro (dΓL C x)

/-- One realisation of the frozen path at `θ`, as a record of the estimates. -/
noncomputable def rec {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) (θ : Frozen.Par N) : Est.Frozen Q K where
  x := ofLp (m.X θ)
  G := 𝔾[m] θ
  P := mat P
  M := mat (fderiv ℝ o.gΦ (m.X θ))
  g := ofLp (o.gΦ (m.X θ))
  T := C.T (m.X θ)
  F := C.F (m.X θ)
  Dχ := bd (dχR C (𝔾[m] θ)) ((nR / pR) • dχL C (𝔾[m] θ))
  DΔ := bd (dΓR C (ofLp (m.X θ))) ((nR / pR) • dΓL C (ofLp (m.X θ)))
  δχ := eχ C (𝔾[m] θ)
  δΔ := eΔ C (ofLp (m.X θ))
  hG := by rw [H.hμ]; exact opLe_mat (m.norm_HiX_le θ)
  hGs := G_symm m θ
  hP := H.hP
  hPs := mat_symm H.hPs
  hg := H.hg _
  hM := H.hM _
  hT := H.hT _
  hF := H.hF _
  hδχ := add_nonneg (Est.fro_nonneg _) (mul_nonneg (by positivity) (Est.fro_nonneg _))
  hδΔ := add_nonneg (Est.fro_nonneg _) (mul_nonneg (by positivity) (Est.fro_nonneg _))
  hDχ := Est.opLe_bd_smul _ _
  hDΔ := Est.opLe_bd_smul _ _
  xc := ofLp (m.X θ)
  Gc := 𝔾[m] θ
  Nc := mat (m.Nop P θ)
  hxc := le_rfl
  hGc := by rw [H.hμ]; exact opLe_mat (m.norm_HiX_le θ)
  hNc := by
    rw [mat_Nop]
    exact (Est.N_props Q.hμ (by rw [H.hμ]; exact opLe_mat (m.norm_HiX_le θ)) (G_symm m θ) H.hP
      (mat_symm H.hPs) (div_nonneg Q.hπ₀ (Nat.cast_nonneg _))).1

lemma rec_dS {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) (θ : Frozen.Par N) :
    (rec H θ).dS = Smat (𝔾[m] θ) + S0m C := by
  have hn : nR ≠ 0 := (lt_of_lt_of_le one_pos Q.hn).ne'
  rw [S0m, Est.decomp_S hn]; rfl

lemma rec_dΞ {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) (θ : Frozen.Par N) :
    (rec H θ).dΞ = 𝔾[m] θ * Wmat (ofLp (m.X θ)) * 𝔾[m] θ -
      𝔾[m] θ * (∑ l, vecMulVec (C.w l) (C.w l)) * 𝔾[m] θ := by
  have hn : nR ≠ 0 := (lt_of_lt_of_le one_pos Q.hn).ne'
  have h := Est.decomp_W hn (ofLp (m.X θ)) C.QL C.QR
  rw [← C.hw] at h
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, h]
  simp only [Est.Frozen.dΞ, Est.Frozen.AΔ, Est.Frozen.AR, Matrix.mul_add, Matrix.add_mul]
  rfl

lemma rec_N {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) (θ : Frozen.Par N) : (rec H θ).N = mat (m.Nop P θ) :=
  (mat_Nop P θ).symm

lemma rec_v {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) (θ : Frozen.Par N) : (rec H θ).v = ofLp (m.vv P θ) := by
  rw [ofLp_vv C, Est.Frozen.v, rec_N]; rfl

lemma rec_u {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) (θ : Frozen.Par N) : (rec H θ).u = ofLp (m.U o θ) := by
  rw [ofLp_U]; rfl

/-- **The integrand of `prop:O1` is `rhs1`.** -/
theorem RHS_rec {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) (θ : Frozen.Par N) : m.RHS o θ = (rec H θ).rhs1 := by
  rw [RHS_eq C o θ, Est.Frozen.rhs1, rec_dΞ, rec_dS, rec_u]; rfl

/-- **The integrand of `prop:O2` is `rhs2`.** -/
theorem RHS2_rec [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) {s : ℝ} (h0 : 0 < s) (h1 : s < 1)
    (g : Fin (N + 1) → ℝ) :
    m.RHS2 P s (Frozen.Core.thS s g) = (rec H (Frozen.Core.thS s g)).rhs2 := by
  rw [RHS2_eq C H.hPs h0 h1 g, Est.Frozen.rhs2, rec_dΞ, rec_dS, rec_v, rec_N]
  have hp : (Fintype.card κ : ℝ) = Fintype.card κ := rfl
  rfl

/-! ### Integrability -/

lemma vn_ofLp (z : Sp) : vn (ofLp z) = ‖z‖ := by rw [vn_eq_norm, toLp_ofLp]

lemma fro_le_of_abs {A : Matrix K K ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ a b, |A a b| ≤ B) :
    fro A ≤ Fintype.card K * B := by
  unfold fro Est.froSq
  have : ∑ a, ∑ b, A a b ^ 2 ≤ ((Fintype.card K : ℝ) * B) ^ 2 := by
    calc ∑ a, ∑ b, A a b ^ 2 ≤ ∑ a : K, ∑ b : K, B ^ 2 :=
          sum_le_sum fun a _ => sum_le_sum fun b _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h a b) 2
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring
  calc Real.sqrt _ ≤ Real.sqrt (((Fintype.card K : ℝ) * B) ^ 2) := Real.sqrt_le_sqrt this
    _ = _ := Real.sqrt_sq (by positivity)

lemma abs_avg_le {α : Type*} [Fintype α] (f : α → ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ j, |f j| ≤ B) :
    |(Fintype.card α : ℝ)⁻¹ * ∑ j, f j| ≤ B := by
  rcases eq_or_ne (Fintype.card α : ℝ) 0 with h0 | h0
  · simp [h0, hB]
  · rw [abs_mul, abs_inv, Nat.abs_cast]
    calc (Fintype.card α : ℝ)⁻¹ * |∑ j, f j| ≤ (Fintype.card α : ℝ)⁻¹ * ∑ j : α, B :=
          mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h j))
            (by positivity)
      _ = B := by simp [Finset.sum_const, Finset.card_univ]; field_simp

lemma abs_ΓR_le (x : Ix → ℝ) (a b : K) : |ΓR x a b| ≤ vn x ^ 2 :=
  abs_avg_le _ (sq_nonneg _) fun j => by
    rw [abs_mul, sq]
    exact mul_le_mul (Est.abs_apply_le_vn _ _) (Est.abs_apply_le_vn _ _) (abs_nonneg _) (vn_nonneg _)
  where vn_nonneg := Est.vn_nonneg

lemma abs_ΓL_le (x : Ix → ℝ) (a b : K) : |ΓL x a b| ≤ vn x ^ 2 :=
  abs_avg_le _ (sq_nonneg _) fun j => by
    rw [abs_mul, sq]
    exact mul_le_mul (Est.abs_apply_le_vn _ _) (Est.abs_apply_le_vn _ _) (abs_nonneg _) (Est.vn_nonneg _)

lemma abs_entry_le {G : Matrix Ix Ix ℝ} {c : ℝ} (hG : OpLe G c) (y y' : Ix) : |G y y'| ≤ c := by
  have := hG.bilin (Pi.single y 1) (Pi.single y' 1)
  simpa [Est.vn_single, dotProduct, mulVec, Pi.single_apply] using this

lemma abs_χR_le {G : Matrix Ix Ix ℝ} {c : ℝ} (hc : 0 ≤ c) (hG : OpLe G c) (a b : K) :
    |χR G a b| ≤ c := abs_avg_le _ hc fun j => abs_entry_le hG _ _

lemma abs_χL_le {G : Matrix Ix Ix ℝ} {c : ℝ} (hc : 0 ≤ c) (hG : OpLe G c) (a b : K) :
    |χL G a b| ≤ c := abs_avg_le _ hc fun j => abs_entry_le hG _ _

/-- `Σ_ab |A_ab|`. -/
noncomputable def l1 (A : Matrix K K ℝ) : ℝ := ∑ a, ∑ b, |A a b|

lemma abs_le_l1 (A : Matrix K K ℝ) (a b : K) : |A a b| ≤ l1 A := by
  unfold l1
  refine le_trans ?_ (single_le_sum (f := fun a => ∑ b, |A a b|) (fun a _ => sum_nonneg fun b _ =>
    abs_nonneg _) (mem_univ a))
  exact single_le_sum (f := fun b => |A a b|) (fun b _ => abs_nonneg _) (mem_univ b)

lemma l1_nonneg (A : Matrix K K ℝ) : 0 ≤ l1 A := sum_nonneg fun a _ => sum_nonneg fun b _ => abs_nonneg _

lemma fro_sub_le {A B : Matrix K K ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a b, |A a b| ≤ c) :
    fro (A - B) ≤ Fintype.card K * (c + l1 B) :=
  fro_le_of_abs (add_nonneg hc (l1_nonneg B)) fun a b => by
    rw [Matrix.sub_apply]; exact (abs_sub _ _).trans (add_le_add (h a b) (abs_le_l1 B a b))

/-- `‖Δ‖ ≤ k(1 + n/p)(‖x‖² + ‖Q‖₁)`. -/
lemma eΔ_le {m : Frozen.Model Sp N} (C : Coords m Λ) (x : Ix → ℝ) :
    eΔ C x ≤ Fintype.card K * (vn x ^ 2 + l1 C.QR) + nR / pR * (Fintype.card K * (vn x ^ 2 + l1 C.QL)) :=
  add_le_add (fro_sub_le (sq_nonneg _) (abs_ΓR_le x))
    (mul_le_mul_of_nonneg_left (fro_sub_le (sq_nonneg _) (abs_ΓL_le x)) (by positivity))

lemma eχ_le {m : Frozen.Model Sp N} (C : Coords m Λ) {G : Matrix Ix Ix ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hG : OpLe G c) :
    eχ C G ≤ Fintype.card K * (c + l1 C.χ0R) + nR / pR * (Fintype.card K * (c + l1 C.χ0L)) :=
  add_le_add (fro_sub_le hc (abs_χR_le hc hG))
    (mul_le_mul_of_nonneg_left (fro_sub_le hc (abs_χL_le hc hG)) (by positivity))

lemma continuous_mat : Continuous (mat (ι := ι) (κ := κ) (K := K)) :=
  LinearMap.continuous_of_finiteDimensional
    ((Matrix.toEuclideanCLM (n := Ix) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap)

lemma continuous_fro : Continuous (fro (K := K)) := by
  unfold fro Est.froSq; fun_prop

lemma continuous_eΔ {m : Frozen.Model Sp N} (C : Coords m Λ) : Continuous (eΔ C) := by
  have h1 : Continuous fun x : Ix → ℝ => dΓR C x := by
    unfold dΓR; refine Continuous.sub ?_ continuous_const
    refine continuous_pi fun a => continuous_pi fun b => ?_
    show Continuous fun x : Ix → ℝ => pR⁻¹ * ∑ j, x (Sum.inr j, a) * x (Sum.inr j, b)
    fun_prop
  have h2 : Continuous fun x : Ix → ℝ => dΓL C x := by
    unfold dΓL; refine Continuous.sub ?_ continuous_const
    refine continuous_pi fun a => continuous_pi fun b => ?_
    show Continuous fun x : Ix → ℝ => nR⁻¹ * ∑ i, x (Sum.inl i, a) * x (Sum.inl i, b)
    fun_prop
  unfold eΔ
  exact (continuous_fro.comp h1).add (continuous_const.mul (continuous_fro.comp h2))

lemma continuous_eχ {m : Frozen.Model Sp N} (C : Coords m Λ) : Continuous (eχ C) := by
  have h1 : Continuous fun G : Matrix Ix Ix ℝ => dχR C G := by
    unfold dχR; refine Continuous.sub ?_ continuous_const
    refine continuous_pi fun a => continuous_pi fun b => ?_
    show Continuous fun G : Matrix Ix Ix ℝ => pR⁻¹ * ∑ j, G (Sum.inr j, a) (Sum.inr j, b)
    fun_prop
  have h2 : Continuous fun G : Matrix Ix Ix ℝ => dχL C G := by
    unfold dχL; refine Continuous.sub ?_ continuous_const
    refine continuous_pi fun a => continuous_pi fun b => ?_
    show Continuous fun G : Matrix Ix Ix ℝ => nR⁻¹ * ∑ i, G (Sum.inl i, a) (Sum.inl i, b)
    fun_prop
  unfold eχ
  exact (continuous_fro.comp h1).add (continuous_const.mul (continuous_fro.comp h2))

lemma memLp_of_pg {D : ℕ} {F : (Fin D → ℝ) → ℝ} (hc : Continuous F) (hF : PolyGrowth F) :
    MemLp F 2 (gaussPi D) := by
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  refine PolyGrowth.integrable ?_ (by fun_prop)
  simpa [Real.norm_eq_abs, sq_abs] using hF.pow 2

/-! ### Derivative bounds -/

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

lemma rec_Z {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) (θ : Frozen.Par N) : (rec H θ).Z = 1 + ‖m.X θ‖ / Q.s := by
  simp only [Est.Frozen.Z, rec, vn_ofLp]

lemma continuous_X_s {m : Frozen.Model Sp N} (s : ℝ) : Continuous fun g => m.X (θs s g) :=
  m.contDiff_X.continuous.comp (Frozen.Core.continuous_th _ _)

lemma pg_Z {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) (s : ℝ) (k : ℕ) :
    PolyGrowth (fun g => (rec H (θs s g)).Z ^ k) := by
  simp only [rec_Z]
  have : PolyGrowth (fun z : Sp => (1 + ‖z‖ / Q.s) ^ k) := by
    have h := ((polyGrowth_const (E := Sp) 1).add (polyGrowth_norm.const_mul Q.s⁻¹)).pow k
    simpa [div_eq_inv_mul] using h
  exact m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) this

lemma continuous_Z {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) (s : ℝ) (k : ℕ) :
    Continuous (fun g => (rec H (θs s g)).Z ^ k) := by
  simp only [rec_Z]
  have := continuous_X_s (m := m) s
  fun_prop

lemma pg_δΔ {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) (s : ℝ) : PolyGrowth (fun g => (rec H (θs s g)).δΔ) := by
  have : PolyGrowth (fun z : Sp => eΔ C (ofLp z)) := by
    refine PolyGrowth.of_le (h := fun z : Sp => Fintype.card K * (‖z‖ ^ 2 + l1 C.QR) +
      nR / pR * (Fintype.card K * (‖z‖ ^ 2 + l1 C.QL))) ?_ fun z => ?_
    · exact (((polyGrowth_norm.pow 2).add (polyGrowth_const _)).const_mul _).add
        (((polyGrowth_norm.pow 2).add (polyGrowth_const _)).const_mul _ |>.const_mul _)
    · have h0 : 0 ≤ eΔ C (ofLp z) := add_nonneg (Est.fro_nonneg _)
        (mul_nonneg (by positivity) (Est.fro_nonneg _))
      rw [abs_of_nonneg h0, ← vn_ofLp]; exact eΔ_le C _
  exact m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) this

lemma continuous_δΔ {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) (s : ℝ) :
    Continuous (fun g => (rec H (θs s g)).δΔ) :=
  (continuous_eΔ C).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_X_s s))

lemma pg_δχ {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) (s : ℝ) : PolyGrowth (fun g => (rec H (θs s g)).δχ) := by
  have hc : 0 ≤ Q.μ⁻¹ := inv_nonneg.2 Q.hμ.le
  refine PolyGrowth.of_le (polyGrowth_const (Fintype.card K * (Q.μ⁻¹ + l1 C.χ0R) +
      nR / pR * (Fintype.card K * (Q.μ⁻¹ + l1 C.χ0L)))) fun g => ?_
  rw [abs_of_nonneg (rec H (θs s g)).hδχ]
  exact eχ_le C hc (rec H (θs s g)).hG

lemma continuous_δχ {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) (s : ℝ) :
    Continuous (fun g => (rec H (θs s g)).δχ) :=
  (continuous_eχ C).comp (continuous_mat.comp (m.contDiff_HiX.continuous.comp
    (Frozen.Core.continuous_th _ _)))

/-- **Derivative bound for `prop:O1`** (`lem:crossing` + `lem:firstorder`): with `E Z³ ≤ M₃`,
`E Z⁴ ≤ M₄` (`lem:apriori`), `|E RHS(s)| ≤ A₁M₃/√n + √M₄ (B₁ 𝓔_χ + C₁ 𝓔_Δ)`,
`𝓔_χ = (E‖δχ‖²)^{1/2}`, `𝓔_Δ = (E‖Δ‖²)^{1/2}`. -/
theorem bound_O1 {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) (s : ℝ) {M₃ M₄ : ℝ}
    (hM3 : ∫ g, (rec H (θs s g)).Z ^ 3 ∂γ ≤ M₃) (hM4 : ∫ g, (rec H (θs s g)).Z ^ 4 ∂γ ≤ M₄) :
    |∫ g, m.RHS o (θs s g) ∂γ| ≤ Est.Frozen.A1 (K := K) (Q := Q) * M₃ / Q.s +
      Real.sqrt M₄ * (Est.Frozen.B1 (Q := Q) * Real.sqrt (∫ g, (rec H (θs s g)).δχ ^ 2 ∂γ) +
        Est.Frozen.C1' (K := K) (Q := Q) * Real.sqrt (∫ g, (rec H (θs s g)).δΔ ^ 2 ∂γ)) := by
  obtain ⟨a1, b1, c1, -, -, -⟩ := Est.Frozen.consts_nonneg (K := K) (Q := Q)
  have hE := Est.Frozen.E_rhs1_le (P := γ) (fun g => rec H (θs s g))
    ((pg_Z H s 3).integrable (continuous_Z H s 3).aestronglyMeasurable) hM3
    (memLp_of_pg (continuous_Z H s 2) (pg_Z H s 2)) (memLp_of_pg (continuous_δχ H s) (pg_δχ H s))
    (memLp_of_pg (continuous_δΔ H s) (pg_δΔ H s))
  have h4 : Real.sqrt (∫ g, (rec H (θs s g)).Z ^ 4 ∂γ) ≤ Real.sqrt M₄ := Real.sqrt_le_sqrt hM4
  have hχ := Real.sqrt_nonneg (∫ g, (rec H (θs s g)).δχ ^ 2 ∂γ)
  have hΔ := Real.sqrt_nonneg (∫ g, (rec H (θs s g)).δΔ ^ 2 ∂γ)
  calc |∫ g, m.RHS o (θs s g) ∂γ| ≤ ∫ g, |m.RHS o (θs s g)| ∂γ := abs_integral_le_integral_abs
    _ = ∫ g, |(rec H (θs s g)).rhs1| ∂γ := by simp_rw [RHS_rec H]
    _ ≤ _ := hE
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right h4 hχ
        have := mul_le_mul_of_nonneg_right h4 hΔ
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hχ) b1,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hΔ) c1]

/-- **Derivative bound for `prop:O2`.** -/
theorem bound_O2 [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp}
    (H : Hyps C Q P o) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) {M₃ M₄ : ℝ}
    (hM3 : ∫ g, (rec H (θs s g)).Z ^ 3 ∂γ ≤ M₃) (hM4 : ∫ g, (rec H (θs s g)).Z ^ 4 ∂γ ≤ M₄) :
    |∫ g, m.RHS2 P s (θs s g) ∂γ| ≤ Est.Frozen.A2 (K := K) (Q := Q) * M₃ / Q.s +
      Real.sqrt M₄ * (Est.Frozen.B2 (K := K) (Q := Q) * Real.sqrt (∫ g, (rec H (θs s g)).δχ ^ 2 ∂γ) +
        Est.Frozen.C2 (K := K) (Q := Q) * Real.sqrt (∫ g, (rec H (θs s g)).δΔ ^ 2 ∂γ)) := by
  obtain ⟨-, -, -, a2, b2, c2⟩ := Est.Frozen.consts_nonneg (K := K) (Q := Q)
  have hE := Est.Frozen.E_rhs2_le (P := γ) (fun g => rec H (θs s g))
    ((pg_Z H s 3).integrable (continuous_Z H s 3).aestronglyMeasurable) hM3
    (memLp_of_pg (continuous_Z H s 2) (pg_Z H s 2)) (memLp_of_pg (continuous_δχ H s) (pg_δχ H s))
    (memLp_of_pg (continuous_δΔ H s) (pg_δΔ H s))
  have h4 : Real.sqrt (∫ g, (rec H (θs s g)).Z ^ 4 ∂γ) ≤ Real.sqrt M₄ := Real.sqrt_le_sqrt hM4
  have hχ := Real.sqrt_nonneg (∫ g, (rec H (θs s g)).δχ ^ 2 ∂γ)
  have hΔ := Real.sqrt_nonneg (∫ g, (rec H (θs s g)).δΔ ^ 2 ∂γ)
  calc |∫ g, m.RHS2 P s (θs s g) ∂γ| ≤ ∫ g, |m.RHS2 P s (θs s g)| ∂γ := abs_integral_le_integral_abs
    _ = ∫ g, |(rec H (θs s g)).rhs2| ∂γ := by simp_rw [RHS2_rec H h0 h1]
    _ ≤ _ := hE
    _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hχ) b2,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hΔ) c2]

end FrozenCGMT.Bridge
