/-
**`thm:obs` for the causal (MSR) case: the observable comparison in its quantitative form**, with row-local variables
and a random bound `κ` on `‖H⁻¹‖` (for fixed row inputs).

For any `C²` observable `ζ` of polynomial growth, with `E‖∇ζ(x_s)‖⁴ ≤ M₁⁴` and `E‖∇²ζ(x_s)‖² ≤ M₂²` on `(0,1)`,
`|E ζ(x₁) − E ζ(x₀)| ≤ C (M₁ + √n M₂)` (`obsC_general`). Because `‖H⁻¹‖` is random, the term
`E[‖∇²ζ‖ W ‖Δ‖]` has three factors. With `∇²ζ` in `L²` it needs `‖Δ‖` in `L⁴` at the rate `n^{-1/2}`, which is
`eΔC_four` (from `gaussian_poincare4` and `E W⁸`). Strong convexity (`Bridge.obs_general`) needs only the `L²` bound on `‖Δ‖`.

* `locRecC`, `RHS_locC`: the integrand of `prop:O1` is `rhs1` of the record of one realisation;
* `rhs1_loc_le`: the pointwise bound, for any record of the estimates;
* `abs_rhs_locC`: the pointwise bound at the stationary point, with the weight `W = κ⁵(1 + ‖x‖/√n)`.
* **`obsC_general`**: the comparison; **`obsC_var_general`**: `Var ζ(x_s) ≤ (4α + G₀) M₁² M^{1/2}`.
-/
import FrozenCGMT.Mask.Fourth
import FrozenCGMT.Frozen.ObsGen

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Mask

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Emat Pm bd Smat Wmat χL χR ΓL ΓR vn OpLe TriB QuadB fro Consts nabla3 Somat)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

/-- **The pointwise bound for a record**, with `g = ‖∇ζ‖`, `h ≥ ‖∇²ζ‖` and `Z = 1 + ‖x‖/√n`. -/
theorem rhs1_loc_le {Q : Consts ι κ} (S : Est.Frozen Q K) {h : ℝ} (hh0 : 0 ≤ h) (hM : OpLe S.M h) :
    |S.rhs1| ≤ cO1 Q K * ((vn S.g + h) * (1 + vn S.x / Q.s) ^ 2) +
      cO2 Q K * (Q.s * (vn S.g * (1 + vn S.x / Q.s) * S.δχ) + Q.s ^ 2 * (h * S.δΔ) +
        Q.s * (vn S.g * S.δΔ)) := by
  have hμ := Q.hμ; have hα := Q.hα; have hc₃ := Q.hc₃; have hβ := Q.β_nonneg
  have hs := Q.s_pos; have hs1 := Q.s_one
  have hp := Q.p_pos
  set g := vn S.g with hg
  set Z := 1 + vn S.x / Q.s with hZd
  set a := S.δχ with ha'
  set b := S.δΔ with hb'
  have hg0 : 0 ≤ g := Est.vn_nonneg _
  have ha : 0 ≤ a := S.hδχ
  have hb : 0 ≤ b := S.hδΔ
  have hZ1 : 1 ≤ Z := by have := div_nonneg (Est.vn_nonneg S.x) hs.le; linarith
  have hZ0 : 0 ≤ Z := zero_le_one.trans hZ1
  have hx : vn S.x ≤ Q.s * Z := by
    rw [hZd, mul_add, mul_div_cancel₀ _ hs.ne']; linarith
  have hu : vn S.u ≤ Q.μ⁻¹ * g := by
    exact S.hG S.g
  have hu0 : 0 ≤ vn S.u := Est.vn_nonneg _
  have hx0 : 0 ≤ vn S.x := Est.vn_nonneg _
  have hMop : OpLe S.M h := hM
  have hμi : 0 < Q.μ⁻¹ := inv_pos.2 hμ
  have hG : OpLe S.G Q.μ⁻¹ := S.hG
  have hT : ∀ r, TriB (S.T r) Q.c₃ := S.hT
  have k0 : (0:ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
  have hZZ : Z ≤ Z ^ 2 := by nlinarith
  have hxc : vn S.xc ≤ Q.s * Z := (show vn S.xc ≤ vn S.x from S.hxc).trans hx
  have hxc0 : 0 ≤ vn S.xc := Est.vn_nonneg _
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
    calc _ ≤ 2 * (h * Q.μ⁻¹ ^ 2) * (Fintype.card K : ℝ) * vn S.xc ^ 2 / Fintype.card κ :=
          Est.cross_Phi hμ hG S.hGs hp hh0 hMop S.xc
      _ ≤ 2 * (h * Q.μ⁻¹ ^ 2) * (Fintype.card K : ℝ) * (Q.s * Z) ^ 2 / Fintype.card κ := by gcongr
      _ = _ := by rw [Q.p_eq]; field_simp
  have t3 : |nabla3 S.T S.u S.AR| ≤ 2 * (Q.c₃ * Fintype.card K * Q.μ⁻¹ ^ 3 * Q.α * (g * Z ^ 2)) := by
    calc _ ≤ 2 * (Q.c₃ * vn S.u * Q.μ⁻¹ ^ 2) * (Fintype.card K : ℝ) * vn S.xc ^ 2 / Fintype.card κ :=
          Est.cross_nabla3 hμ hG S.hGs hp hc₃ hT S.u S.xc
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
  rw [Est.Frozen.rhs1_split]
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


lemma cO_atK (Q : Consts ι κ) {k : ℝ} (hk : 0 < k) (h1 : 1 ≤ k) :
    cO1 (Q.atK k hk) K ≤ k ^ 5 * cO1 Q.base K ∧ cO2 (Q.atK k hk) K ≤ k ^ 5 * cO2 Q.base K := by
  have hα := Q.hα; have hc₃ := Q.hc₃; have hβ := Q.β_nonneg
  have k0 : (0:ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
  have p1 : k ≤ k ^ 5 := le_self_pow₀ h1 (by norm_num)
  have p2 : k ^ 2 ≤ k ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  have p3 : k ^ 3 ≤ k ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  have eα : (Q.atK k hk).α = Q.α := rfl
  have ec : (Q.atK k hk).c₃ = Q.c₃ := rfl
  have eb : (Q.atK k hk).β = Q.β := rfl
  have eα' : Q.base.α = Q.α := rfl
  have ec' : Q.base.c₃ = Q.c₃ := rfl
  have eb' : Q.base.β = Q.β := rfl
  unfold cO1 cO2
  rw [eα, ec, eb, eα', ec', eb', Consts.atK_μ, Consts.base_μ]
  have a1 : 0 ≤ (Fintype.card K : ℝ) * Q.α := by positivity
  have a2 : 0 ≤ Q.c₃ * (Fintype.card K : ℝ) * Q.α := by positivity
  have a3 : 0 ≤ (1 + Q.α⁻¹) * (Fintype.card K : ℝ) := by positivity
  have a4 : 0 ≤ (Fintype.card K : ℝ) * Q.c₃ * Q.β := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left p2 a1, mul_le_mul_of_nonneg_left p3 a2]
  · nlinarith [mul_le_mul_of_nonneg_left p2 a3, mul_le_mul_of_nonneg_left p3 a4]

variable {N : ℕ} {Λ : Type*} [Fintype Λ] {A : Finset K}
variable {m : Frozen.Core (EuclideanSpace ℝ ((ι ⊕ κ) × K)) N}
variable {C : MCoords m A Λ} {Q : Consts ι κ}

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- The record of one realisation at `θ`, with `μ⁻¹ = κ(θ)`, `φ₁ = √n‖∇ζ(x)‖` and `φ₂ = n‖∇²ζ(x)‖`. -/
noncomputable def locRecC (H : BHyps C Q) (o : Frozen.Obs Sp) (θ : Frozen.Par N) :
    Est.Frozen ((locQ Q (Q.s * ‖o.gΦ (m.X θ)‖) (nR * ‖fderiv ℝ o.gΦ (m.X θ)‖)
      (mul_nonneg Q.s_pos.le (norm_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))).atK
        (m.κb θ) (zero_lt_one.trans_le (H.hκ θ))) K where
  x := ofLp (m.X θ)
  G := GC m θ
  P := 0
  M := mat (fderiv ℝ o.gΦ (m.X θ))
  g := ofLp (o.gΦ (m.X θ))
  T := C.T (m.X θ)
  F := C.F (m.X θ)
  Dχ := bd (χR (Gcp m A θ) - C.χ0R) ((nR / pR) • (χL (Gcp m A θ) - C.χ0L))
  DΔ := bd (ΓR (xcp m A θ) - C.QR) ((nR / pR) • (ΓL (xcp m A θ) - C.QL))
  δχ := eχC C (Gcp m A θ)
  δΔ := eΔC C (xcp m A θ)
  hG := by rw [Consts.atK_μ]; exact opLe_GC m θ
  hGs := GC_symm m θ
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
  hT := H.hT θ
  hF := H.hF θ
  hδχ := eχC_nonneg C _
  hδΔ := eΔC_nonneg C _
  hDχ := Est.opLe_bd_smul _ _
  hDΔ := Est.opLe_bd_smul _ _
  xc := xcp m A θ
  Gc := Gcp m A θ
  Nc := 0
  hxc := vn_xcp_le m A θ
  hGc := by rw [Consts.atK_μ]; exact opLe_Gcp m A θ
  hNc := by
    show OpLe _ (_ * (0 / nR) * _)
    rw [zero_div, mul_zero, zero_mul]; intro x; simp [Est.vn]

/-- **The integrand of `prop:O1` is `rhs1` of the local record.** -/
theorem RHS_locC (H : BHyps C Q) (o : Frozen.Obs Sp) (θ : Frozen.Par N) :
    m.RHS o θ = (locRecC H o θ).rhs1 := by
  have hn : nR ≠ 0 := (nR_pos Q).ne'
  have e1 : (locRecC H o θ).dS = Smat (Gcp m A θ) + S0C C := by rw [S0C, Est.decomp_S hn]; rfl
  have e2 : (locRecC H o θ).dΞ = dXi C θ := by
    have h := Est.decomp_W hn (xcp m A θ) C.QL C.QR
    rw [← C.hw] at h
    rw [dXi, ← Matrix.sub_mul, ← Matrix.mul_sub, h]
    simp only [Est.Frozen.dΞ, Est.Frozen.AΔ, Est.Frozen.AR, Matrix.mul_add, Matrix.add_mul]
    rfl
  have e3 : (locRecC H o θ).u = ofLp (m.U o θ) := by rw [ofLp_U]; rfl
  rw [RHS_mask C o θ, Est.Frozen.rhs1, e2, e1, e3]; rfl

/-- **The pointwise bound at the stationary point**, with `W = κ⁵(1 + ‖x‖/√n)`:
`|RHS| ≤ c₁ (g + h) W² + c₂ (√n g W δχ + n h W δΔ + √n g W δΔ)`. -/
theorem abs_rhs_locC (H : BHyps C Q) (o : Frozen.Obs Sp) (θ : Frozen.Par N) :
    |m.RHS o θ| ≤ cO1 Q.base K * ((‖o.gΦ (m.X θ)‖ + ‖fderiv ℝ o.gΦ (m.X θ)‖) * Wt m θ ^ 2) +
      cO2 Q.base K * (Q.s * (‖o.gΦ (m.X θ)‖ * Wt m θ * eχC C (Gcp m A θ)) +
        Q.s ^ 2 * (‖fderiv ℝ o.gΦ (m.X θ)‖ * Wt m θ * eΔC C (xcp m A θ)) +
        Q.s * (‖o.gΦ (m.X θ)‖ * Wt m θ * eΔC C (xcp m A θ))) := by
  have hs := Q.s_pos
  have hn := nR_pos Q
  -- the observable constants of this realisation: the record does not need them to be uniform
  let R : Consts ι κ := locQ Q (Q.s * ‖o.gΦ (m.X θ)‖) (nR * ‖fderiv ℝ o.gΦ (m.X θ)‖)
    (mul_nonneg hs.le (norm_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  set g := ‖o.gΦ (m.X θ)‖ with hg
  set h := ‖fderiv ℝ o.gΦ (m.X θ)‖ with hh
  have hg0 : 0 ≤ g := norm_nonneg _
  have hh0 : 0 ≤ h := norm_nonneg _
  have hk1 := H.hκ θ
  have hk : 0 < m.κb θ := zero_lt_one.trans_le hk1
  let S : Est.Frozen (R.atK (m.κb θ) hk) K := locRecC H o θ
  have hM : OpLe S.M h := opLe_mat le_rfl
  have e0 : m.RHS o θ = S.rhs1 := RHS_locC H o θ
  have hb := rhs1_loc_le S hh0 hM
  rw [← e0] at hb
  have eg : vn S.g = g := vn_ofLp _
  have ex : vn S.x = ‖m.X θ‖ := vn_ofLp _
  have es : (R.atK (m.κb θ) hk).s = Q.s := rfl
  have ea : S.δχ = eχC C (Gcp m A θ) := rfl
  have ed : S.δΔ = eΔC C (xcp m A θ) := rfl
  rw [eg, ex, es, ea, ed] at hb
  obtain ⟨c1, c2⟩ := cO_atK (K := K) R hk hk1
  have e1 : cO1 R.base K = cO1 Q.base K := rfl
  have e2 : cO2 R.base K = cO2 Q.base K := rfl
  rw [e1] at c1
  rw [e2] at c2
  have n1 := cO1_nonneg (K := K) Q.base
  have n2 := cO2_nonneg (K := K) Q.base
  have ha := eχC_nonneg C (Gcp m A θ)
  have hd := eΔC_nonneg C (xcp m A θ)
  have hW : Wt m θ = m.κb θ ^ 5 * (1 + ‖m.X θ‖ / Q.s) := rfl
  rw [hW]
  generalize eχC C (Gcp m A θ) = a at *
  generalize eΔC C (xcp m A θ) = d at *
  set Z := 1 + ‖m.X θ‖ / Q.s with hZ
  have hZ1 : 1 ≤ Z := by have := div_nonneg (norm_nonneg (m.X θ)) hs.le; linarith
  have hZ0 : 0 ≤ Z := zero_le_one.trans hZ1
  set k5 := m.κb θ ^ 5 with hk5
  have h5 : 1 ≤ k5 := one_le_pow₀ hk1
  have h50 : 0 ≤ k5 := zero_le_one.trans h5
  refine hb.trans (add_le_add ?_ ?_)
  · calc _ ≤ k5 * cO1 Q.base K * ((g + h) * Z ^ 2) := mul_le_mul_of_nonneg_right c1 (by positivity)
      _ = cO1 Q.base K * ((g + h) * (k5 * Z ^ 2)) := by ring
      _ ≤ _ := by
          have : k5 * Z ^ 2 ≤ (k5 * Z) ^ 2 := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (le_self_pow₀ h5 (by norm_num)) (by positivity)
          gcongr
  · calc _ ≤ k5 * cO2 Q.base K * (Q.s * (g * Z * a) + Q.s ^ 2 * (h * d) + Q.s * (g * d)) :=
          mul_le_mul_of_nonneg_right c2 (by positivity)
      _ = cO2 Q.base K * (Q.s * (g * (k5 * Z) * a) + Q.s ^ 2 * (h * k5 * d) + Q.s * (g * k5 * d)) := by ring
      _ ≤ _ := by
          have : k5 ≤ k5 * Z := le_mul_of_one_le_right h50 hZ1
          gcongr

/-! ### Hölder -/

/-- The constant of `thm:obs`. -/
noncomputable def cObsC (Q : Consts ι κ) (K : Type*) [Fintype K] [DecidableEq K] (M D D' : ℝ) : ℝ :=
  cO1 Q.base K * M ^ 2 + cO2 Q.base K * (M * (2 * D + D'))

/-- **`thm:obs` for the causal case** (fixed row inputs): `|E ζ(x₁) − E ζ(x₀)| ≤ C (M₁ + √n M₂)`, with `M₁` a
bound on the `L⁴` norm of `‖∇ζ(x_s)‖` and `M₂` a bound on the **`L²`** norm of `‖∇²ζ(x_s)‖`, as in the paper. The constant does not depend on `n` or on `ζ`. -/
theorem obsC_general (H : BHyps C Q) (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖))
    {M : ℝ} (hM : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M)
    {M₈ : ℝ} (hM8 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, Wt m (θs s g) ^ 8 ∂γ ≤ M₈)
    {Eb : ℝ} (hB : ∀ s ∈ Set.Ioo (0:ℝ) 1, ‖βC C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹) (o : Frozen.Obs Sp) {M₁ M₂ : ℝ}
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (h1 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, ‖o.gΦ (m.X (θs s g))‖ ^ 4 ∂γ ≤ M₁ ^ 4)
    (h2 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, ‖fderiv ℝ o.gΦ (m.X (θs s g))‖ ^ 2 ∂γ ≤ M₂ ^ 2) :
    |∫ g, o.Φ (m.X (θs 1 g)) ∂γ - ∫ g, o.Φ (m.X (θs 0 g)) ∂γ| ≤
      cObsC Q K (Real.sqrt (Real.sqrt M)) (Cvar Q K ((KΦC C Q + KΨC C Q) * M) * Eb)
        (Real.sqrt (Real.sqrt (cΔ4 Q K (KΦC C Q) M₈ Eb))) * (M₁ + Q.s * M₂) := by
  have hs0 := Q.s_pos
  have hs1 := Q.s_one
  have hM0 : 0 ≤ M := (integral_nonneg fun g => by positivity).trans (hM (1 / 2) (by norm_num))
  have hV : 0 ≤ (KΦC C Q + KΨC C Q) * M :=
    mul_nonneg (add_nonneg (KΦC_nonneg C Q) (KΨC_nonneg C Q)) hM0
  have hCv : 0 ≤ Cvar Q K ((KΦC C Q + KΨC C Q) * M) := by unfold Cvar; positivity
  have hEb : 0 ≤ Eb := by
    have := hB (1 / 2) (by norm_num)
    have h0 : 0 < Q.s⁻¹ := inv_pos.2 hs0
    by_contra hc
    nlinarith [norm_nonneg (βC C (1 / 2)), mul_neg_of_neg_of_pos (not_le.1 hc) h0]
  set T := Real.sqrt (Real.sqrt M) with hTd
  set D := Cvar Q K ((KΦC C Q + KΨC C Q) * M) * Eb with hDd
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hT4 : T ^ 4 = M := by
    rw [show T ^ 4 = (T ^ 2) ^ 2 by ring, hTd, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hM0]
  have hD : 0 ≤ D := mul_nonneg hCv hEb
  set D' := Real.sqrt (Real.sqrt (cΔ4 Q K (KΦC C Q) M₈ Eb)) with hD'd
  have hD' : 0 ≤ D' := Real.sqrt_nonneg _
  have hM80 : 0 ≤ M₈ := (integral_nonneg fun g => (even_iff_two_dvd.2 (by norm_num)).pow_nonneg _).trans
    (hM8 (1 / 2) (by norm_num))
  have hc4 : 0 ≤ cΔ4 Q K (KΦC C Q) M₈ Eb := by
    have := Q.hα
    unfold cΔ4; positivity
  have hD4 : D' ^ 4 = cΔ4 Q K (KΦC C Q) M₈ Eb := by
    rw [show D' ^ 4 = (D' ^ 2) ^ 2 by ring, hD'd, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hc4]
  refine m.O1_increment o fun s hs => ?_
  have hs' := Set.Ioo_subset_Icc_self hs
  have h4 := hM s hs
  have cX : Continuous fun g : Fin (N + 1) → ℝ => m.X (θs s g) :=
    m.contDiff_X.continuous.comp (Frozen.Core.continuous_th _ _)
  let gg : (Fin (N + 1) → ℝ) → ℝ := fun g => ‖o.gΦ (m.X (θs s g))‖
  let hh : (Fin (N + 1) → ℝ) → ℝ := fun g => ‖fderiv ℝ o.gΦ (m.X (θs s g))‖
  let W : (Fin (N + 1) → ℝ) → ℝ := fun g => Wt m (θs s g)
  let a : (Fin (N + 1) → ℝ) → ℝ := fun g => eχC C (Gcp m A (θs s g))
  let b : (Fin (N + 1) → ℝ) → ℝ := fun g => eΔC C (xcp m A (θs s g))
  have cg : Continuous gg := (o.hgΦ.continuous.comp cX).norm
  have ch : Continuous hh := ((o.hgΦ.continuous_fderiv one_ne_zero).comp cX).norm
  have cW : Continuous W := (continuous_Wt m).comp (Frozen.Core.continuous_th _ _)
  have ca : Continuous a := (continuous_eχC C).comp (Frozen.Core.continuous_th _ _)
  have cb : Continuous b := (continuous_eΔC C).comp (Frozen.Core.continuous_th _ _)
  have pg : PolyGrowth gg := m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) o.p1
  have ph : PolyGrowth hh := m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) o.p2
  have pW : PolyGrowth W := (pgP_Wt m).comp (Frozen.Core.norm_th_le (Real.sqrt s) (Real.sqrt (1 - s)))
  have pa : PolyGrowth a := (pgP_eχC C).comp (Frozen.Core.norm_th_le (Real.sqrt s) (Real.sqrt (1 - s)))
  have pb : PolyGrowth b := (pgP_eΔC C).comp (Frozen.Core.norm_th_le (Real.sqrt s) (Real.sqrt (1 - s)))
  have g0 : ∀ g, 0 ≤ gg g := fun g => norm_nonneg _
  have h0 : ∀ g, 0 ≤ hh g := fun g => norm_nonneg _
  have W0 : ∀ g, 0 ≤ W g := fun g => zero_le_one.trans (one_le_Wt H _)
  have a0 : ∀ g, 0 ≤ a g := fun g => eχC_nonneg C _
  have b0 : ∀ g, 0 ≤ b g := fun g => eΔC_nonneg C _
  have sq4 : ∀ {F : (Fin (N + 1) → ℝ) → ℝ} {B : ℝ}, ∫ g, F g ^ 4 ∂γ ≤ B ^ 4 →
      ∫ g, (F g ^ 2) ^ 2 ∂γ ≤ (B ^ 2) ^ 2 := fun {F B} hF => by
    simp_rw [← pow_mul]; exact hF
  have eW4 : ∫ g, (W g ^ 2) ^ 2 ∂γ ≤ (T ^ 2) ^ 2 := sq4 (by rw [hT4]; exact h4)
  have eg4 : ∫ g, (gg g ^ 2) ^ 2 ∂γ ≤ (M₁ ^ 2) ^ 2 := sq4 (h1 s hs)
  have l2 : ∀ {F : (Fin (N + 1) → ℝ) → ℝ} {B : ℝ}, Continuous F → PolyGrowth F →
      ∫ g, (F g ^ 2) ^ 2 ∂γ ≤ (B ^ 2) ^ 2 → ∫ g, F g ^ 2 ∂γ ≤ B ^ 2 := fun {F B} cF pF hF => by
    have := cs_pg (cF.pow 2) (pF.pow 2) (continuous_const (y := (1:ℝ))) (polyGrowth_const 1)
      (fun g => sq_nonneg _) (fun g => zero_le_one) (sq_nonneg B) zero_le_one hF (by simp)
    simpa using this
  have eg2 := l2 cg pg eg4
  have eh2 : ∫ g, hh g ^ 2 ∂γ ≤ M₂ ^ 2 := h2 s hs
  have prod2 : ∀ {F : (Fin (N + 1) → ℝ) → ℝ} {B : ℝ}, Continuous F → PolyGrowth F →
      ∫ g, (F g ^ 2) ^ 2 ∂γ ≤ (B ^ 2) ^ 2 → ∫ g, (F g * W g) ^ 2 ∂γ ≤ (B * T) ^ 2 := fun {F B} cF pF hF => by
    have := cs_pg (cF.pow 2) (pF.pow 2) (cW.pow 2) (pW.pow 2) (fun g => sq_nonneg _)
      (fun g => sq_nonneg _) (sq_nonneg B) (sq_nonneg T) hF eW4
    simp_rw [mul_pow]; exact this
  have egW := prod2 cg pg eg4
  -- the order parameters
  have hvar := varC_ent H g4 hs' h4
  have hX : Real.sqrt (∫ g, eχC C (Gcp m A (θs s g)) ^ 2 ∂γ) ≤
      Cvar Q K ((KΦC C Q + KΨC C Q) * M) * (‖βC C s‖ + Q.s⁻¹) :=
    combinedC C Q s hV 3 2 hvar (D := fun θ => eχC C (Gcp m A θ)) (fun θ => rfl) (continuous_eχC C)
  have hY : Real.sqrt (∫ g, eΔC C (xcp m A (θs s g)) ^ 2 ∂γ) ≤
      Cvar Q K ((KΦC C Q + KΨC C Q) * M) * (‖βC C s‖ + Q.s⁻¹) :=
    combinedC C Q s hV 1 0 hvar (D := fun θ => eΔC C (xcp m A θ)) (fun θ => rfl) (continuous_eΔC C)
  have hb := (mul_le_mul_of_nonneg_left (hB s hs) hCv).trans_eq
    (show _ = D * Q.s⁻¹ by rw [hDd]; ring)
  have hDs : 0 ≤ D * Q.s⁻¹ := mul_nonneg hD (inv_nonneg.2 hs0.le)
  have ea : ∫ g, a g ^ 2 ∂γ ≤ (D * Q.s⁻¹) ^ 2 := (Real.sqrt_le_left hDs).1 (hX.trans hb)
  have hDs' : 0 ≤ D' * Q.s⁻¹ := mul_nonneg hD' (inv_nonneg.2 hs0.le)
  have eb4 : ∫ g, b g ^ 4 ∂γ ≤ (D' * Q.s⁻¹) ^ 4 := by
    refine (eΔC_four H hs' (hM8 s hs) ((le_add_of_nonneg_right (inv_nonneg.2 hs0.le)).trans (hB s hs))).trans
      (le_of_eq ?_)
    rw [mul_pow, hD4, inv_pow, show Q.s ^ 4 = (Q.s ^ 2) ^ 2 by ring, Q.s_sq]; rfl
  have ebW := prod2 cb pb (sq4 eb4)
  have eb : ∫ g, b g ^ 2 ∂γ ≤ (D * Q.s⁻¹) ^ 2 := (Real.sqrt_le_left hDs).1 (hY.trans hb)
  -- Hölder
  have i1 := cs_pg cg pg (cW.pow 2) (pW.pow 2) g0 (fun g => sq_nonneg _) hM1 (sq_nonneg T) eg2 eW4
  have i2 := cs_pg ch ph (cW.pow 2) (pW.pow 2) h0 (fun g => sq_nonneg _) hM2 (sq_nonneg T) eh2 eW4
  have i3 := cs_pg (cg.mul cW) (pg.mul pW) ca pa (fun g => mul_nonneg (g0 g) (W0 g)) a0
    (mul_nonneg hM1 hT0) hDs egW ea
  have i4 : ∫ g, hh g * W g * b g ∂γ ≤ M₂ * (D' * Q.s⁻¹ * T) := by
    have h := cs_pg ch ph (cb.mul cW) (pb.mul pW) h0 (fun g => mul_nonneg (b0 g) (W0 g)) hM2
      (mul_nonneg hDs' hT0) eh2 ebW
    refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_))) h
    show hh g * W g * b g = hh g * (b g * W g)
    ring
  have i5 := cs_pg (cg.mul cW) (pg.mul pW) cb pb (fun g => mul_nonneg (g0 g) (W0 g)) b0
    (mul_nonneg hM1 hT0) hDs egW eb
  have n1 : Integrable (fun g => gg g * W g ^ 2) γ :=
    (pg.mul (pW.pow 2)).integrable (cg.mul (cW.pow 2)).aestronglyMeasurable
  have n2 : Integrable (fun g => hh g * W g ^ 2) γ :=
    (ph.mul (pW.pow 2)).integrable (ch.mul (cW.pow 2)).aestronglyMeasurable
  have n3 : Integrable (fun g => gg g * W g * a g) γ :=
    ((pg.mul pW).mul pa).integrable ((cg.mul cW).mul ca).aestronglyMeasurable
  have n4 : Integrable (fun g => hh g * W g * b g) γ :=
    ((ph.mul pW).mul pb).integrable ((ch.mul cW).mul cb).aestronglyMeasurable
  have n5 : Integrable (fun g => gg g * W g * b g) γ :=
    ((pg.mul pW).mul pb).integrable ((cg.mul cW).mul cb).aestronglyMeasurable
  have k1 := cO1_nonneg (K := K) Q.base
  have k2 := cO2_nonneg (K := K) Q.base
  have hA : Integrable (fun g => cO1 Q.base K * (gg g * W g ^ 2 + hh g * W g ^ 2)) γ :=
    (n1.add n2).const_mul _
  have hB1 : Integrable (fun g => Q.s * (gg g * W g * a g)) γ := n3.const_mul _
  have hB2 : Integrable (fun g => Q.s ^ 2 * (hh g * W g * b g)) γ := n4.const_mul _
  have hB3 : Integrable (fun g => Q.s * (gg g * W g * b g)) γ := n5.const_mul _
  have hB12 : Integrable (fun g => Q.s * (gg g * W g * a g) + Q.s ^ 2 * (hh g * W g * b g)) γ :=
    hB1.add hB2
  have hBB : Integrable (fun g => cO2 Q.base K * (Q.s * (gg g * W g * a g) +
      Q.s ^ 2 * (hh g * W g * b g) + Q.s * (gg g * W g * b g))) γ := (hB12.add hB3).const_mul _
  have hval : ∫ g, (cO1 Q.base K * (gg g * W g ^ 2 + hh g * W g ^ 2) +
      cO2 Q.base K * (Q.s * (gg g * W g * a g) + Q.s ^ 2 * (hh g * W g * b g) +
        Q.s * (gg g * W g * b g))) ∂γ =
      cO1 Q.base K * (∫ g, gg g * W g ^ 2 ∂γ + ∫ g, hh g * W g ^ 2 ∂γ) +
      cO2 Q.base K * (Q.s * ∫ g, gg g * W g * a g ∂γ + Q.s ^ 2 * ∫ g, hh g * W g * b g ∂γ +
        Q.s * ∫ g, gg g * W g * b g ∂γ) := by
    rw [integral_add hA hBB, integral_const_mul, integral_const_mul, integral_add n1 n2,
      integral_add hB12 hB3, integral_add hB1 hB2, integral_const_mul, integral_const_mul,
      integral_const_mul]
  calc |∫ g, m.RHS o (θs s g) ∂γ| ≤ ∫ g, |m.RHS o (θs s g)| ∂γ := abs_integral_le_integral_abs
    _ ≤ _ := integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => abs_nonneg _) (hA.add hBB)
        (Filter.Eventually.of_forall fun g => by
          refine (abs_rhs_locC H o (θs s g)).trans (le_of_eq ?_)
          show cO1 Q.base K * ((gg g + hh g) * W g ^ 2) + cO2 Q.base K * (Q.s * (gg g * W g * a g) +
            Q.s ^ 2 * (hh g * W g * b g) + Q.s * (gg g * W g * b g)) =
            cO1 Q.base K * (gg g * W g ^ 2 + hh g * W g ^ 2) + cO2 Q.base K * (Q.s * (gg g * W g * a g) +
            Q.s ^ 2 * (hh g * W g * b g) + Q.s * (gg g * W g * b g))
          ring)
    _ = _ := hval
    _ ≤ cO1 Q.base K * (M₁ * T ^ 2 + M₂ * T ^ 2) + cO2 Q.base K * (Q.s * (M₁ * T * (D * Q.s⁻¹)) +
          Q.s ^ 2 * (M₂ * (D' * Q.s⁻¹ * T)) + Q.s * (M₁ * T * (D * Q.s⁻¹))) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add i1 i2) k1)
          (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left i3 hs0.le)
            (mul_le_mul_of_nonneg_left i4 (sq_nonneg _))) (mul_le_mul_of_nonneg_left i5 hs0.le)) k2)
    _ = cO1 Q.base K * T ^ 2 * (M₁ + M₂) + cO2 Q.base K * T * (2 * D * M₁ + D' * (Q.s * M₂)) := by
        field_simp; ring
    _ ≤ _ := by
        unfold cObsC
        have q1 : M₂ ≤ Q.s * M₂ := le_mul_of_one_le_left hM2 hs1
        have q2 : 0 ≤ cO1 Q.base K * T ^ 2 := by positivity
        have q3 : 0 ≤ cO2 Q.base K * T := by positivity
        have q5 : 0 ≤ Q.s * M₂ := by positivity
        have q6 : 2 * D * M₁ + D' * (Q.s * M₂) ≤ (2 * D + D') * (M₁ + Q.s * M₂) := by
          nlinarith [mul_nonneg hD q5, mul_nonneg hD' hM1]
        have q7 := mul_le_mul_of_nonneg_left q6 q3
        have q8 := mul_le_mul_of_nonneg_left (add_le_add_right q1 M₁) q2
        refine (add_le_add q8 q7).trans (le_of_eq ?_)
        ring

/-- **The variance of an observable**: `Var ζ(x_s) ≤ (4α + G₀) M₁² M^{1/2}`. -/
theorem obsC_var_general (H : BHyps C Q) {s M : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hM : ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M) (o : Frozen.Obs Sp) {M₁ : ℝ} (hM1 : 0 ≤ M₁)
    (h1 : ∫ g, ‖o.gΦ (m.X (θs s g))‖ ^ 4 ∂γ ≤ M₁ ^ 4) :
    ∫ g, o.Φ (m.X (θs s g)) ^ 2 ∂γ - (∫ g, o.Φ (m.X (θs s g)) ∂γ) ^ 2 ≤
      (4 * Q.α + G0C C) * (M₁ ^ 2 * Real.sqrt M) := by
  obtain ⟨b1, b2⟩ := sqrt_s_le hs
  have hM0 : 0 ≤ M := (integral_nonneg fun g => by positivity).trans hM
  have hα := Q.hα
  have hG := G0C_nonneg C
  have cX : Continuous fun g : Fin (N + 1) → ℝ => m.X (θs s g) :=
    m.contDiff_X.continuous.comp (Frozen.Core.continuous_th _ _)
  let gg : (Fin (N + 1) → ℝ) → ℝ := fun g => ‖o.gΦ (m.X (θs s g))‖
  let W : (Fin (N + 1) → ℝ) → ℝ := fun g => Wt m (θs s g)
  have cg : Continuous gg := (o.hgΦ.continuous.comp cX).norm
  have cW : Continuous W := (continuous_Wt m).comp (Frozen.Core.continuous_th _ _)
  have pg : PolyGrowth gg := m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) o.p1
  have pW : PolyGrowth W := (pgP_Wt m).comp (Frozen.Core.norm_th_le (Real.sqrt s) (Real.sqrt (1 - s)))
  have hi : ∀ c, Integrable (fun g => m.FΦd o (Real.sqrt s) (Real.sqrt (1 - s)) c g ^ 2) γ := fun c =>
    ((m.pg_FΦd o _ _ c).pow 2).integrable (((m.contDiff_FΦd o _ _ c).continuous.pow 2).aestronglyMeasurable)
  have hpt : ∀ g, ∑ c, m.FΦd o (Real.sqrt s) (Real.sqrt (1 - s)) c g ^ 2 ≤
      (4 * Q.α + G0C C) * (gg g ^ 2 * W g ^ 2) := fun g => by
    set θ := θs s g with hθ
    have hk := H.hκ θ
    have hk0 := m.κb_nonneg θ
    obtain ⟨-, -, hZ⟩ := Z_facts Q ‖m.X θ‖ (norm_nonneg _)
    have hsum := grad_sumC C Q 0 θ (m.U o θ) b1 b2
    have hz : Est.froSq (mat (0 : Sp →L[ℝ] Sp) * Pm A) = 0 := by
      rw [mat_zero, Matrix.zero_mul]; simp [Est.froSq]
    simp only [ContinuousLinearMap.zero_comp, map_zero, mul_zero, neg_zero, zero_add, hz] at hsum
    simp_rw [m.FΦd_eq o _ _, neg_sq]
    refine hsum.trans ?_
    have hU : ‖m.U o θ‖ ^ 2 ≤ (m.κb θ * gg g) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (m.norm_U_le_κ o θ) 2
    have hW : W g = m.κb θ ^ 5 * (1 + ‖m.X θ‖ / Real.sqrt nR) := rfl
    have hc := coef_le C Q ‖m.X θ‖ (norm_nonneg _)
    rw [hW]
    set Z := 1 + ‖m.X θ‖ / Real.sqrt nR
    have hk5 : m.κb θ ^ 2 ≤ (m.κb θ ^ 5) ^ 2 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hk (by norm_num)
    calc _ ≤ ((4 * Q.α + G0C C) * Z ^ 2) * (m.κb θ * gg g) ^ 2 :=
          mul_le_mul hc hU (sq_nonneg _) (by positivity)
      _ = (4 * Q.α + G0C C) * (gg g ^ 2 * (m.κb θ ^ 2 * Z ^ 2)) := by ring
      _ ≤ (4 * Q.α + G0C C) * (gg g ^ 2 * ((m.κb θ ^ 5) ^ 2 * Z ^ 2)) := by gcongr
      _ = _ := by ring
  have hA1 : ∫ g, (gg g ^ 2) ^ 2 ∂γ ≤ (M₁ ^ 2) ^ 2 := by simp_rw [← pow_mul]; exact h1
  have hA2 : ∫ g, (W g ^ 2) ^ 2 ∂γ ≤ Real.sqrt M ^ 2 := by
    rw [Real.sq_sqrt hM0]; simp_rw [← pow_mul]; exact hM
  have hh := cs_pg (cg.pow 2) (pg.pow 2) (cW.pow 2) (pW.pow 2) (fun g => sq_nonneg _)
    (fun g => sq_nonneg _) (sq_nonneg M₁) (Real.sqrt_nonneg M)
    hA1 hA2
  have hI : Integrable (fun g => gg g ^ 2 * W g ^ 2) γ :=
    ((pg.pow 2).mul (pW.pow 2)).integrable ((cg.pow 2).mul (cW.pow 2)).aestronglyMeasurable
  refine (m.var_Φ o (Real.sqrt s) (Real.sqrt (1 - s))).trans ?_
  rw [← integral_finsetSum _ fun c _ => hi c]
  calc _ ≤ ∫ g, (4 * Q.α + G0C C) * (gg g ^ 2 * W g ^ 2) ∂γ :=
        integral_mono (integrable_finsetSum _ fun c _ => hi c) (hI.const_mul _) hpt
    _ = (4 * Q.α + G0C C) * ∫ g, gg g ^ 2 * W g ^ 2 ∂γ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

end FrozenCGMT.Mask
