/-
**`thm:obs`: the observable comparison in its quantitative form** (for fixed row inputs).

For any `C²` observable `ζ` of polynomial growth, with `E‖∇ζ(x_s)‖⁴ ≤ M₁⁴` and `E‖∇²ζ(x_s)‖² ≤ M₂²` on `(0,1)`,
`|E ζ(x₁) − E ζ(x₀)| ≤ C (M₁ + √n M₂)` (`obs_general`), with `C` depending only on the constants of the problem.

The proof is the paper's: the integrand of `prop:O1` is `rhs1` of a record (`RHS_loc`), whose six terms are bounded
pointwise in terms of `‖∇ζ‖`, `‖∇²ζ‖`, `Z = 1 + ‖x‖/√n`, `δχ` and `Δ` (`abs_rhs_loc`), and then Hölder.
-/
import FrozenCGMT.Frozen.RowLaw

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Emat bd Smat Wmat Somat Rmat χL χR ΓL ΓR vn OpLe TriB QuadB fro Consts nabla3)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS
local notation "𝔾[" m' "]" => Gm (ι := ι) (κ := κ) (K := K) m'

/-- `Q` with the observable constants replaced by values that may depend on the realisation. -/
def locQ (Q : Consts ι κ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Consts ι κ :=
  { Q with φ₁ := a, φ₂ := b, π₀ := 0, hφ₁ := ha, hφ₂ := hb, hπ₀ := le_rfl }

/-- The record of one realisation, with `φ₁ = √n‖∇ζ(x)‖`, `φ₂ = n‖∇²ζ(x)‖`. -/
noncomputable def locRec {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} (H : MHyps C Q)
    (o : Frozen.Obs Sp) (θ : Frozen.Par N) :
    Est.Frozen (locQ Q (Q.s * ‖o.gΦ (m.X θ)‖) (nR * ‖fderiv ℝ o.gΦ (m.X θ)‖)
      (mul_nonneg Q.s_pos.le (norm_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))) K where
  x := ofLp (m.X θ)
  G := 𝔾[m] θ
  P := 0
  M := mat (fderiv ℝ o.gΦ (m.X θ))
  g := ofLp (o.gΦ (m.X θ))
  T := C.T (m.X θ)
  F := C.F (m.X θ)
  Dχ := bd (dχR C (𝔾[m] θ)) ((nR / pR) • dχL C (𝔾[m] θ))
  DΔ := bd (dΓR C (ofLp (m.X θ))) ((nR / pR) • dΓL C (ofLp (m.X θ)))
  δχ := eχ C (𝔾[m] θ)
  δΔ := eΔ C (ofLp (m.X θ))
  hG := by show OpLe _ Q.μ⁻¹; rw [H.hμ]; exact opLe_mat (m.norm_HiX_le θ)
  hGs := G_symm m θ
  hP := by show OpLe _ (0 / nR); rw [zero_div]; intro x; simp [Est.vn]
  hPs := by simp
  hg := by
    show vn (ofLp (o.gΦ (m.X θ))) ≤ Q.s * ‖o.gΦ (m.X θ)‖ * (Q.s + vn (ofLp (m.X θ))) / nR
    have hs := Q.s_pos
    rw [vn_ofLp, vn_ofLp, ← Q.s_sq, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hs.le (norm_nonneg (o.gΦ (m.X θ)))) (norm_nonneg (m.X θ))]
  hM := Est.MBound.of_opLe (by
    show OpLe _ (nR * ‖fderiv ℝ o.gΦ (m.X θ)‖ / nR)
    rw [mul_div_cancel_left₀ _ (nR_pos Q).ne']
    exact opLe_mat le_rfl)
  hT := H.hT _
  hF := H.hF _
  hδχ := add_nonneg (Est.fro_nonneg _) (mul_nonneg (by positivity) (Est.fro_nonneg _))
  hδΔ := add_nonneg (Est.fro_nonneg _) (mul_nonneg (by positivity) (Est.fro_nonneg _))
  hDχ := Est.opLe_bd_smul _ _
  hDΔ := Est.opLe_bd_smul _ _
  xc := ofLp (m.X θ)
  Gc := 𝔾[m] θ
  Nc := 0
  hxc := le_rfl
  hGc := by show OpLe _ Q.μ⁻¹; rw [H.hμ]; exact opLe_mat (m.norm_HiX_le θ)
  hNc := by
    show OpLe _ (Q.μ⁻¹ * (0 / nR) * Q.μ⁻¹)
    rw [zero_div, mul_zero, zero_mul]; intro x; simp [Est.vn]

/-- **The integrand of `prop:O1` is `rhs1` of the local record.** -/
theorem RHS_loc {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} (H : MHyps C Q)
    (o : Frozen.Obs Sp) (θ : Frozen.Par N) : m.RHS o θ = (locRec H o θ).rhs1 := by
  have hn : nR ≠ 0 := (nR_pos Q).ne'
  have e1 : (locRec H o θ).dS = Smat (𝔾[m] θ) + S0m C := by rw [S0m, Est.decomp_S hn]; rfl
  have e2 : (locRec H o θ).dΞ = 𝔾[m] θ * Wmat (ofLp (m.X θ)) * 𝔾[m] θ -
      𝔾[m] θ * (∑ l, vecMulVec (C.w l) (C.w l)) * 𝔾[m] θ := by
    have h := Est.decomp_W hn (ofLp (m.X θ)) C.QL C.QR
    rw [← C.hw] at h
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, h]
    simp only [Est.Frozen.dΞ, Est.Frozen.AΔ, Est.Frozen.AR, Matrix.mul_add, Matrix.add_mul]
    rfl
  have e3 : (locRec H o θ).u = ofLp (m.U o θ) := by rw [ofLp_U]; rfl
  rw [RHS_eq C o θ, Est.Frozen.rhs1, e2, e1, e3]; rfl

/-- The constant of `thm:obs` in front of `(‖∇ζ‖ + ‖∇²ζ‖) Z²`. -/
noncomputable def cO1 (Q : Consts ι κ) (K : Type*) [Fintype K] : ℝ :=
  2 * Fintype.card K * Q.μ⁻¹ ^ 2 * Q.α + Fintype.card K * Q.μ⁻¹ ^ 2 * Q.α +
    Q.c₃ * Fintype.card K * Q.μ⁻¹ ^ 3 * Q.α

/-- The constant of `thm:obs` in front of the first-order terms. -/
noncomputable def cO2 (Q : Consts ι κ) (K : Type*) [Fintype K] : ℝ :=
  Q.μ⁻¹ + (1 + Q.α⁻¹) * Fintype.card K * Q.μ⁻¹ ^ 2 + Fintype.card K * Q.c₃ * Q.β * Q.μ⁻¹ ^ 3

lemma cO1_nonneg (Q : Consts ι κ) : 0 ≤ cO1 Q K := by
  have := Q.hμ; have := Q.hα; have := Q.hc₃; unfold cO1; positivity

lemma cO2_nonneg (Q : Consts ι κ) : 0 ≤ cO2 Q K := by
  have := Q.hμ; have := Q.hα; have := Q.hc₃; have := Q.β_nonneg; unfold cO2; positivity

/-- **The pointwise bound**, with `g = ‖∇ζ(x)‖`, `h = ‖∇²ζ(x)‖`, `Z = 1 + ‖x‖/√n`:
`|RHS| ≤ c₁ (g + h) Z² + c₂ (√n g Z δχ + n h δΔ + √n g δΔ)`. -/
theorem abs_rhs_loc {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} (H : MHyps C Q)
    (o : Frozen.Obs Sp) (θ : Frozen.Par N) :
    |m.RHS o θ| ≤ cO1 Q K * ((‖o.gΦ (m.X θ)‖ + ‖fderiv ℝ o.gΦ (m.X θ)‖) * (1 + ‖m.X θ‖ / Q.s) ^ 2) +
      cO2 Q K * (Q.s * (‖o.gΦ (m.X θ)‖ * (1 + ‖m.X θ‖ / Q.s) * eχ C (𝔾[m] θ)) +
        Q.s ^ 2 * (‖fderiv ℝ o.gΦ (m.X θ)‖ * eΔ C (ofLp (m.X θ))) +
        Q.s * (‖o.gΦ (m.X θ)‖ * eΔ C (ofLp (m.X θ)))) := by
  have hμ := Q.hμ; have hα := Q.hα; have hc₃ := Q.hc₃; have hβ := Q.β_nonneg
  have hs := Q.s_pos; have hs1 := Q.s_one
  have hp := Q.p_pos
  set S := locRec H o θ with hS
  set g := ‖o.gΦ (m.X θ)‖ with hg
  set h := ‖fderiv ℝ o.gΦ (m.X θ)‖ with hh
  set Z := 1 + ‖m.X θ‖ / Q.s with hZd
  set a := eχ C (𝔾[m] θ) with ha'
  set b := eΔ C (ofLp (m.X θ)) with hb'
  have hg0 : 0 ≤ g := norm_nonneg _
  have hh0 : 0 ≤ h := norm_nonneg _
  have ha : 0 ≤ a := S.hδχ
  have hb : 0 ≤ b := S.hδΔ
  have hZ1 : 1 ≤ Z := by have := div_nonneg (norm_nonneg (m.X θ)) hs.le; linarith
  have hZ0 : 0 ≤ Z := zero_le_one.trans hZ1
  have hx : vn S.x ≤ Q.s * Z := by
    show vn (ofLp (m.X θ)) ≤ _
    rw [vn_ofLp, hZd, mul_add, mul_div_cancel₀ _ hs.ne']; linarith
  have hu : vn S.u ≤ Q.μ⁻¹ * g := by
    have := S.hG S.g
    have e : vn S.g = g := vn_ofLp _
    rw [e] at this; exact this
  have hu0 : 0 ≤ vn S.u := Est.vn_nonneg _
  have hx0 : 0 ≤ vn S.x := Est.vn_nonneg _
  have hMop : OpLe S.M h := opLe_mat le_rfl
  have hμi : 0 < Q.μ⁻¹ := inv_pos.2 hμ
  have hG : OpLe S.G Q.μ⁻¹ := S.hG
  have hT : ∀ r, TriB (S.T r) Q.c₃ := S.hT
  have k0 : (0:ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
  have hZZ : Z ≤ Z ^ 2 := by nlinarith
  -- crossing terms
  have t1 : |S.u ⬝ᵥ (Somat (Fintype.card κ) S.Gc *ᵥ S.x)| ≤
      2 * Fintype.card K * Q.μ⁻¹ ^ 2 * Q.α * (g * Z ^ 2) := by
    calc _ ≤ 2 * (Fintype.card K : ℝ) * Q.μ⁻¹ * vn S.u * vn S.x / Fintype.card κ :=
          Est.cross_S hμ (show OpLe S.Gc Q.μ⁻¹ from S.hGc) hp S.u S.x
      _ ≤ 2 * (Fintype.card K : ℝ) * Q.μ⁻¹ * (Q.μ⁻¹ * g) * (Q.s * Z) / Fintype.card κ := by gcongr
      _ = 2 * Fintype.card K * Q.μ⁻¹ ^ 2 * Q.α * (g * (Z / Q.s)) := by rw [Q.p_eq]; field_simp
      _ ≤ _ := by
          have : Z / Q.s ≤ Z ^ 2 := (div_le_self hZ0 hs1).trans hZZ
          gcongr
  have t2 : |trace (S.M * S.AR)| ≤ 2 * (Fintype.card K * Q.μ⁻¹ ^ 2 * Q.α * (h * Z ^ 2)) := by
    calc _ ≤ 2 * (h * Q.μ⁻¹ ^ 2) * (Fintype.card K : ℝ) * vn S.x ^ 2 / Fintype.card κ :=
          Est.cross_Phi hμ hG S.hGs hp hh0 hMop S.x
      _ ≤ 2 * (h * Q.μ⁻¹ ^ 2) * (Fintype.card K : ℝ) * (Q.s * Z) ^ 2 / Fintype.card κ := by gcongr
      _ = _ := by rw [Q.p_eq]; field_simp
  have t3 : |nabla3 S.T S.u S.AR| ≤ 2 * (Q.c₃ * Fintype.card K * Q.μ⁻¹ ^ 3 * Q.α * (g * Z ^ 2)) := by
    calc _ ≤ 2 * (Q.c₃ * vn S.u * Q.μ⁻¹ ^ 2) * (Fintype.card K : ℝ) * vn S.x ^ 2 / Fintype.card κ :=
          Est.cross_nabla3 hμ hG S.hGs hp hc₃ hT S.u S.x
      _ ≤ 2 * (Q.c₃ * (Q.μ⁻¹ * g) * Q.μ⁻¹ ^ 2) * (Fintype.card K : ℝ) * (Q.s * Z) ^ 2 / Fintype.card κ := by
          gcongr
      _ = _ := by rw [Q.p_eq]; field_simp
  -- first-order terms
  have f1 : |S.u ⬝ᵥ (S.Dχ *ᵥ S.x)| ≤ Q.μ⁻¹ * (Q.s * (g * Z * a)) := by
    calc _ ≤ a * vn S.u * vn S.x := Est.fo_D S.hδχ S.hDχ S.u S.x
      _ ≤ a * (Q.μ⁻¹ * g) * (Q.s * Z) := by gcongr
      _ = _ := by ring
  have f2 : |trace (S.M * S.AΔ)| ≤ (1 + Q.α⁻¹) * Fintype.card K * Q.μ⁻¹ ^ 2 * (Q.s ^ 2 * (h * b)) := by
    calc _ ≤ h * (Fintype.card ((ι ⊕ κ) × K) : ℝ) * (Q.μ⁻¹ * b * Q.μ⁻¹) :=
          Est.fo_Phi hμ hG S.hδΔ S.hDΔ hh0 hMop
      _ = _ := by rw [Q.d_eq]; ring
  have f3 : |nabla3 S.T S.u S.AΔ| ≤ Fintype.card K * Q.c₃ * Q.β * Q.μ⁻¹ ^ 3 * (Q.s * (g * b)) := by
    calc _ ≤ (Fintype.card K : ℝ) * Q.c₃ * Real.sqrt (Fintype.card (ι ⊕ κ)) * vn S.u *
            (Q.μ⁻¹ * b * Q.μ⁻¹) := Est.fo_nabla3 hμ hG S.hδΔ S.hDΔ hc₃ hT S.u
      _ ≤ (Fintype.card K : ℝ) * Q.c₃ * (Q.s * Q.β) * (Q.μ⁻¹ * g) * (Q.μ⁻¹ * b * Q.μ⁻¹) := by
          rw [Q.sqrtR_eq]; gcongr
      _ = _ := by ring
  rw [RHS_loc H o θ, Est.Frozen.rhs1_split]
  have htri : ∀ x1 x2 x3 y1 y2 y3 : ℝ, |x1 + x2 / 2 - x3 / 2 + (y1 + y2 / 2 - y3 / 2)| ≤
      |x1| + |x2| / 2 + |x3| / 2 + (|y1| + |y2| + |y3|) := fun x1 x2 x3 y1 y2 y3 => by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le x1, neg_abs_le x2, neg_abs_le x3, neg_abs_le y1, neg_abs_le y2,
      neg_abs_le y3, le_abs_self x1, le_abs_self x2, le_abs_self x3, le_abs_self y1, le_abs_self y2,
      le_abs_self y3, abs_nonneg y2, abs_nonneg y3]
  refine (htri _ _ _ _ _ _).trans (add_le_add ?_ ?_)
  · have hgZ : 0 ≤ g * Z ^ 2 := by positivity
    have hhZ : 0 ≤ h * Z ^ 2 := by positivity
    have A1 : 0 ≤ 2 * Fintype.card K * Q.μ⁻¹ ^ 2 * Q.α := by positivity
    have A2 : 0 ≤ Fintype.card K * Q.μ⁻¹ ^ 2 * Q.α := by positivity
    have A3 : 0 ≤ Q.c₃ * Fintype.card K * Q.μ⁻¹ ^ 3 * Q.α := by positivity
    unfold cO1
    nlinarith [mul_nonneg A1 hhZ, mul_nonneg A2 hgZ, mul_nonneg A3 hhZ]
  · set X1 := Q.s * (g * Z * a)
    set X2 := Q.s ^ 2 * (h * b)
    set X3 := Q.s * (g * b)
    have x1 : 0 ≤ X1 := by positivity
    have x2 : 0 ≤ X2 := by positivity
    have x3 : 0 ≤ X3 := by positivity
    have B2 : 0 ≤ (1 + Q.α⁻¹) * Fintype.card K * Q.μ⁻¹ ^ 2 := by positivity
    have B3 : 0 ≤ Fintype.card K * Q.c₃ * Q.β * Q.μ⁻¹ ^ 3 := by positivity
    unfold cO2
    nlinarith [mul_nonneg hμi.le x2, mul_nonneg hμi.le x3, mul_nonneg B2 x1, mul_nonneg B2 x3,
      mul_nonneg B3 x1, mul_nonneg B3 x2]

/-! ### Hölder -/

/-- Cauchy–Schwarz for continuous functions of polynomial growth. -/
lemma cs_pg {D : ℕ} {F G : (Fin D → ℝ) → ℝ} (hF : Continuous F) (pF : PolyGrowth F) (hG : Continuous G)
    (pG : PolyGrowth G) (F0 : ∀ g, 0 ≤ F g) (G0 : ∀ g, 0 ≤ G g) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFA : ∫ g, F g ^ 2 ∂(gaussPi D) ≤ A ^ 2) (hGB : ∫ g, G g ^ 2 ∂(gaussPi D) ≤ B ^ 2) :
    ∫ g, F g * G g ∂(gaussPi D) ≤ A * B := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := gaussPi D) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall F0) (Filter.Eventually.of_forall G0)
    (by simpa using memLp_of_pg hF pF) (by simpa using memLp_of_pg hG pG)
  simp only [Real.rpow_two] at h
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  refine h.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) hA)
  · exact (Real.sqrt_le_sqrt hFA).trans_eq (Real.sqrt_sq hA)
  · exact (Real.sqrt_le_sqrt hGB).trans_eq (Real.sqrt_sq hB)

/-- The constant of `thm:obs`. -/
noncomputable def cObs {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*) [Fintype K]
    [DecidableEq K] (M D : ℝ) : ℝ :=
  cO1 Q K * M ^ 2 + cO2 Q K * (M * D + D + D)

/-- **`thm:obs`** (fixed row inputs): `|E ζ(x₁) − E ζ(x₀)| ≤ C (M₁ + √n M₂)`. The constant is
`C = c₁ M² + c₂ (M + 2) D`, `M = M₄^{1/4}`, `D = C_var E_b`, independent of `n` and of `ζ`. -/
theorem obs_general [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ} (hEb : 0 ≤ Eb)
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹) (o : Frozen.Obs Sp) {M₁ M₂ : ℝ}
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (h1 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, ‖o.gΦ (m.X (θs s g))‖ ^ 4 ∂γ ≤ M₁ ^ 4)
    (h2 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, ‖fderiv ℝ o.gΦ (m.X (θs s g))‖ ^ 2 ∂γ ≤ M₂ ^ 2) :
    |∫ g, o.Φ (m.X (θs 1 g)) ∂γ - ∫ g, o.Φ (m.X (θs 0 g)) ∂γ| ≤
      cObs C Q K (Real.sqrt (Real.sqrt (M4c C c₀))) (Cvar Q K (Vc C Q c₀) * Eb) * (M₁ + Q.s * M₂) := by
  have hs0 := Q.s_pos
  have hs1 := Q.s_one
  have hn := nR_pos Q
  set M := Real.sqrt (Real.sqrt (M4c C c₀)) with hMd
  set D := Cvar Q K (Vc C Q c₀) * Eb with hDd
  have hM4 := M4c_nonneg C hc₀
  have hMn : 0 ≤ M := Real.sqrt_nonneg _
  have hM2' : M ^ 2 = Real.sqrt (M4c C c₀) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hM44 : M ^ 4 = M4c C c₀ := by
    rw [show M ^ 4 = (M ^ 2) ^ 2 by ring, hM2', Real.sq_sqrt hM4]
  have hD : 0 ≤ D := by
    have : 0 ≤ Cvar Q K (Vc C Q c₀) := by unfold Cvar; have := Vc_nonneg C Q hc₀; positivity
    positivity
  refine m.O1_increment o fun s hs => ?_
  have hs' := Set.Ioo_subset_Icc_self hs
  have hT : Tv m.nv ≤ (trace C.QR + trace C.QL) * nR := by rw [Tv_eq C (Q := Q), mul_comm]
  -- the five random variables
  have cX := continuous_X_s (m := m) s
  let gg : (Fin (N + 1) → ℝ) → ℝ := fun g => ‖o.gΦ (m.X (θs s g))‖
  let hh : (Fin (N + 1) → ℝ) → ℝ := fun g => ‖fderiv ℝ o.gΦ (m.X (θs s g))‖
  let Z : (Fin (N + 1) → ℝ) → ℝ := fun g => 1 + ‖m.X (θs s g)‖ / Q.s
  let a : (Fin (N + 1) → ℝ) → ℝ := fun g => eχ C (𝔾[m] (θs s g))
  let b : (Fin (N + 1) → ℝ) → ℝ := fun g => eΔ C (ofLp (m.X (θs s g)))
  have cg : Continuous gg := (o.hgΦ.continuous.comp cX).norm
  have ch : Continuous hh := ((o.hgΦ.continuous_fderiv one_ne_zero).comp cX).norm
  have cZ : Continuous Z := by show Continuous fun g => 1 + ‖m.X (θs s g)‖ / Q.s; fun_prop
  have ca : Continuous a := (continuous_eχ C).comp (continuous_G s)
  have cb : Continuous b := (continuous_eΔ C).comp (continuous_x s)
  have pg : PolyGrowth gg := m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) o.p1
  have ph : PolyGrowth hh := m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) o.p2
  have pZ : PolyGrowth Z := by
    have : PolyGrowth (fun z : Sp => 1 + ‖z‖ / Q.s) := by
      have h := (polyGrowth_const (E := Sp) 1).add (polyGrowth_norm.const_mul Q.s⁻¹)
      simpa [div_eq_inv_mul] using h
    exact m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) this
  have pa : PolyGrowth a := by
    have hc : 0 ≤ Q.μ⁻¹ := inv_nonneg.2 Q.hμ.le
    refine PolyGrowth.of_le (polyGrowth_const (Fintype.card K * (Q.μ⁻¹ + l1 C.χ0R) +
      nR / pR * (Fintype.card K * (Q.μ⁻¹ + l1 C.χ0L)))) fun g => ?_
    have q : 0 ≤ a g := (locRec H o (θs s g)).hδχ
    rw [abs_of_nonneg q]
    exact eχ_le C hc (locRec H o (θs s g)).hG
  have pb : PolyGrowth b := by
    have : PolyGrowth (fun z : Sp => eΔ C (ofLp z)) := by
      refine PolyGrowth.of_le (h := fun z : Sp => Fintype.card K * (‖z‖ ^ 2 + l1 C.QR) +
        nR / pR * (Fintype.card K * (‖z‖ ^ 2 + l1 C.QL))) ?_ fun z => ?_
      · exact (((polyGrowth_norm.pow 2).add (polyGrowth_const _)).const_mul _).add
          (((polyGrowth_norm.pow 2).add (polyGrowth_const _)).const_mul _ |>.const_mul _)
      · have h0 : 0 ≤ eΔ C (ofLp z) := add_nonneg (Est.fro_nonneg _)
          (mul_nonneg (by positivity) (Est.fro_nonneg _))
        rw [abs_of_nonneg h0, ← vn_ofLp]; exact eΔ_le C _
    exact m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) this
  have g0 : ∀ g, 0 ≤ gg g := fun g => norm_nonneg _
  have h0 : ∀ g, 0 ≤ hh g := fun g => norm_nonneg _
  have Z0 : ∀ g, 0 ≤ Z g := fun g => add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hs0.le)
  have a0 : ∀ g, 0 ≤ a g := fun g => (locRec H o (θs s g)).hδχ
  have b0 : ∀ g, 0 ≤ b g := fun g => (locRec H o (θs s g)).hδΔ
  -- second moments
  have eZ4 : ∫ g, (Z g ^ 2) ^ 2 ∂γ ≤ (M ^ 2) ^ 2 := by
    rw [show (M ^ 2) ^ 2 = M ^ 4 by ring, hM44]
    have := m.apriori4 hn hc₀ hf0 hT hs'
    refine le_trans (le_of_eq ?_) this
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show (Z g ^ 2) ^ 2 = _
    rw [← pow_mul]; rfl
  have eg4 : ∫ g, (gg g ^ 2) ^ 2 ∂γ ≤ (M₁ ^ 2) ^ 2 := by
    rw [show (M₁ ^ 2) ^ 2 = M₁ ^ 4 by ring]
    refine le_trans (le_of_eq ?_) (h1 s hs)
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show (gg g ^ 2) ^ 2 = _
    rw [← pow_mul]
  have eh2 : ∫ g, hh g ^ 2 ∂γ ≤ M₂ ^ 2 := h2 s hs
  have eg2 : ∫ g, gg g ^ 2 ∂γ ≤ M₁ ^ 2 := by
    have := cs_pg (cg.pow 2) (pg.pow 2) (continuous_const (y := (1:ℝ))) (polyGrowth_const 1)
      (fun g => sq_nonneg _) (fun g => zero_le_one) (sq_nonneg M₁) zero_le_one eg4 (by simp)
    simpa using this
  obtain ⟨da, db⟩ := dev_leE H hc₀ hf0 hB hs'
  have hDs : 0 ≤ D * Q.s⁻¹ := by positivity
  have ea : ∫ g, a g ^ 2 ∂γ ≤ (D * Q.s⁻¹) ^ 2 := by
    have := (Real.sqrt_le_left hDs).1 (da.trans_eq (by rw [hDd]; ring))
    exact this
  have eb : ∫ g, b g ^ 2 ∂γ ≤ (D * Q.s⁻¹) ^ 2 := by
    have := (Real.sqrt_le_left hDs).1 (db.trans_eq (by rw [hDd]; ring))
    exact this
  -- Hölder
  have egZ : ∫ g, (gg g * Z g) ^ 2 ∂γ ≤ (M₁ * M) ^ 2 := by
    have := cs_pg (cg.pow 2) (pg.pow 2) (cZ.pow 2) (pZ.pow 2) (fun g => sq_nonneg _)
      (fun g => sq_nonneg _) (sq_nonneg M₁) (sq_nonneg M) eg4 eZ4
    rw [mul_pow]
    refine le_trans (le_of_eq ?_) this
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => mul_pow _ _ _)
  have i1 := cs_pg cg pg (cZ.pow 2) (pZ.pow 2) g0 (fun g => sq_nonneg _) hM1 (sq_nonneg M) eg2 eZ4
  have i2 := cs_pg ch ph (cZ.pow 2) (pZ.pow 2) h0 (fun g => sq_nonneg _) hM2 (sq_nonneg M) eh2 eZ4
  have i3 := cs_pg (cg.mul cZ) (pg.mul pZ) ca pa (fun g => mul_nonneg (g0 g) (Z0 g)) a0
    (mul_nonneg hM1 hMn) hDs egZ ea
  have i4 := cs_pg ch ph cb pb h0 b0 hM2 hDs eh2 eb
  have i5 := cs_pg cg pg cb pb g0 b0 hM1 hDs eg2 eb
  -- integrability
  have n1 : Integrable (fun g => gg g * Z g ^ 2) γ :=
    (pg.mul (pZ.pow 2)).integrable (cg.mul (cZ.pow 2)).aestronglyMeasurable
  have n2 : Integrable (fun g => hh g * Z g ^ 2) γ :=
    (ph.mul (pZ.pow 2)).integrable (ch.mul (cZ.pow 2)).aestronglyMeasurable
  have n3 : Integrable (fun g => gg g * Z g * a g) γ :=
    ((pg.mul pZ).mul pa).integrable ((cg.mul cZ).mul ca).aestronglyMeasurable
  have n4 : Integrable (fun g => hh g * b g) γ := (ph.mul pb).integrable (ch.mul cb).aestronglyMeasurable
  have n5 : Integrable (fun g => gg g * b g) γ := (pg.mul pb).integrable (cg.mul cb).aestronglyMeasurable
  have k1 := cO1_nonneg (K := K) Q
  have k2 := cO2_nonneg (K := K) Q
  have hint : Integrable (fun g => cO1 Q K * (gg g * Z g ^ 2 + hh g * Z g ^ 2) +
      cO2 Q K * (Q.s * (gg g * Z g * a g) + Q.s ^ 2 * (hh g * b g) + Q.s * (gg g * b g))) γ :=
    ((n1.add n2).const_mul _).add ((((n3.const_mul _).add (n4.const_mul _)).add
      (n5.const_mul _)).const_mul _)
  have hval : ∫ g, (cO1 Q K * (gg g * Z g ^ 2 + hh g * Z g ^ 2) +
      cO2 Q K * (Q.s * (gg g * Z g * a g) + Q.s ^ 2 * (hh g * b g) + Q.s * (gg g * b g))) ∂γ =
      cO1 Q K * (∫ g, gg g * Z g ^ 2 ∂γ + ∫ g, hh g * Z g ^ 2 ∂γ) +
      cO2 Q K * (Q.s * ∫ g, gg g * Z g * a g ∂γ + Q.s ^ 2 * ∫ g, hh g * b g ∂γ +
        Q.s * ∫ g, gg g * b g ∂γ) := by
    have hA : Integrable (fun g => cO1 Q K * (gg g * Z g ^ 2 + hh g * Z g ^ 2)) γ :=
      (n1.add n2).const_mul _
    have hB1 : Integrable (fun g => Q.s * (gg g * Z g * a g)) γ := n3.const_mul _
    have hB2 : Integrable (fun g => Q.s ^ 2 * (hh g * b g)) γ := n4.const_mul _
    have hB3 : Integrable (fun g => Q.s * (gg g * b g)) γ := n5.const_mul _
    have hB12 : Integrable (fun g => Q.s * (gg g * Z g * a g) + Q.s ^ 2 * (hh g * b g)) γ :=
      hB1.add hB2
    have hBB : Integrable (fun g => cO2 Q K * (Q.s * (gg g * Z g * a g) + Q.s ^ 2 * (hh g * b g) +
        Q.s * (gg g * b g))) γ := (hB12.add hB3).const_mul _
    rw [integral_add hA hBB, integral_const_mul, integral_const_mul, integral_add n1 n2,
      integral_add hB12 hB3, integral_add hB1 hB2, integral_const_mul, integral_const_mul,
      integral_const_mul]
  calc |∫ g, m.RHS o (θs s g) ∂γ| ≤ ∫ g, |m.RHS o (θs s g)| ∂γ := abs_integral_le_integral_abs
    _ ≤ _ := integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => abs_nonneg _) hint
        (Filter.Eventually.of_forall fun g => by
          refine (abs_rhs_loc H o (θs s g)).trans (le_of_eq ?_)
          show cO1 Q K * ((gg g + hh g) * Z g ^ 2) + cO2 Q K * (Q.s * (gg g * Z g * a g) +
            Q.s ^ 2 * (hh g * b g) + Q.s * (gg g * b g)) = _
          ring)
    _ = _ := hval
    _ ≤ cO1 Q K * (M₁ * M ^ 2 + M₂ * M ^ 2) + cO2 Q K * (Q.s * (M₁ * M * (D * Q.s⁻¹)) +
          Q.s ^ 2 * (M₂ * (D * Q.s⁻¹)) + Q.s * (M₁ * (D * Q.s⁻¹))) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add i1 i2) k1)
          (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left i3 hs0.le)
            (mul_le_mul_of_nonneg_left i4 (sq_nonneg _))) (mul_le_mul_of_nonneg_left i5 hs0.le)) k2)
    _ = cO1 Q K * M ^ 2 * (M₁ + M₂) + cO2 Q K * (M₁ * (M * D + D) + Q.s * M₂ * D) := by
        field_simp; ring
    _ ≤ _ := by
        unfold cObs
        have q1 : M₂ ≤ Q.s * M₂ := le_mul_of_one_le_left hM2 hs1
        have q2 : 0 ≤ cO1 Q K * M ^ 2 := by positivity
        have q3 : 0 ≤ cO2 Q K * (M * D) := by positivity
        have q4 : 0 ≤ cO2 Q K * D := by positivity
        have q5 : 0 ≤ Q.s * M₂ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left q1 q2, mul_nonneg q3 q5, mul_nonneg q4 q5,
          mul_nonneg q4 hM1]

end FrozenCGMT.Bridge
