/-
`lem:crossing` and `lem:firstorder` of Paper I in their stated form: expectations bounded by `C n^{-1/2}` and
by `C 𝓔(s)`, with explicit `C` depending only on `(μ, c₃, c₄, k, α)`, the observable constants
`(π₀, φ₁, φ₂)` and the moments of `Z = 1 + ‖x‖/√n` (`lem:apriori`, taken as a hypothesis).

* `Consts`: the constants, with `n = α p` and `n ≥ 1`.
* `Frozen Q K`: one realisation of the frozen-path data at a fixed `s`, satisfying the hypotheses of
  `eq:rowbounds`, `eq:detbounds` and `eq:Phiass`, namely `‖Π‖ ≤ π₀/n`, `‖∇Φ‖ ≤ φ₁(√n + ‖x‖)/n` and
  `‖∇²Φ‖ ≤ φ₂/n`.
* Step 1 (deterministic): each crossing term is `≤ K_t Z³/√n` and each first-order term is `≤ K_t Z² δ`,
  where `δ ∈ {δ_χ, δ_Δ}` bounds `‖D_χ‖` or `‖D_Δ‖`.
* Step 2: for a random `S : Ω → Frozen Q K`,
  `E|t| ≤ K_t E[Z³]/√n` (`lem_crossing`) and `E|t| ≤ K_t (E Z⁴)^{1/2} (E δ²)^{1/2}` (`lem_firstorder`).
  The second uses Cauchy–Schwarz.
-/
import FrozenCGMT.Estimates.Pointwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix Finset MeasureTheory

/-- `field_simp`, then `ring` if anything is left. -/
macro "fsr" : tactic => `(tactic| (field_simp; try ring))

namespace FrozenCGMT.Est

/-- The constants of `lem:crossing` / `lem:firstorder` (`n = |ι|`, `p = |κ|`). -/
structure Consts (ι κ : Type*) [Fintype ι] [Fintype κ] where
  (μ c₃ c₄ π₀ φ₁ φ₂ α : ℝ)
  hμ : 0 < μ
  hc₃ : 0 ≤ c₃
  hc₄ : 0 ≤ c₄
  hπ₀ : 0 ≤ π₀
  hφ₁ : 0 ≤ φ₁
  hφ₂ : 0 ≤ φ₂
  hα : 0 < α
  hnp : (Fintype.card ι : ℝ) = α * Fintype.card κ
  hn : 1 ≤ (Fintype.card ι : ℝ)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K

/-- The Hessian hypothesis of `lem:crossing`/`lem:firstorder`: `‖M‖ ≤ φ₂(√n + ‖x‖)/n` and, for `‖A‖ ≤ c`,
`|tr(MA)| ≤ φ₂(1 + 1/α) k (1 + ‖x‖/√n) c`. Both follow from `‖M‖ ≤ φ₂/n` (`MBound.of_opLe`); the second is what
a row-block Hessian with blocks `‖H_i‖ ≤ C(1 + |x_i|)/n` gives. -/
structure MBound (Q : Consts ι κ) (M : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ) (x : (ι ⊕ κ) × K → ℝ) : Prop where
  op : OpLe M (Q.φ₂ * (Real.sqrt (Fintype.card ι) + vn x) / Fintype.card ι)
  tr : ∀ (A : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ) (c : ℝ), 0 ≤ c → OpLe A c →
    |trace (M * A)| ≤ Q.φ₂ * (1 + Q.α⁻¹) * Fintype.card K * (1 + vn x / Real.sqrt (Fintype.card ι)) * c

/-- One realisation of the frozen-path data. If only some columns are coupled (`Π` is the projection onto them),
the matrices `E_ij` act through `xc = Πx`, `Gc = ΠGΠ` and `Nc = NΠ`; if all of them are, `xc = x`, `Gc = G`,
`Nc = N = GPG`. -/
structure Frozen (Q : Consts ι κ) (K : Type*) [Fintype K] [DecidableEq K] where
  x : (ι ⊕ κ) × K → ℝ
  G : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ
  P : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ
  M : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ
  g : (ι ⊕ κ) × K → ℝ
  T : (ι ⊕ κ) → K → K → K → ℝ
  F : (ι ⊕ κ) → K → K → K → K → ℝ
  Dχ : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ
  DΔ : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ
  δχ : ℝ
  δΔ : ℝ
  hG : OpLe G Q.μ⁻¹
  hGs : Gᵀ = G
  hP : OpLe P (Q.π₀ / Fintype.card ι)
  hPs : Pᵀ = P
  hg : vn g ≤ Q.φ₁ * (Real.sqrt (Fintype.card ι) + vn x) / Fintype.card ι
  hM : MBound Q M x
  hT : ∀ r, TriB (T r) Q.c₃
  hF : ∀ r, QuadB (F r) Q.c₄
  hδχ : 0 ≤ δχ
  hδΔ : 0 ≤ δΔ
  hDχ : OpLe Dχ δχ
  hDΔ : OpLe DΔ δΔ
  xc : (ι ⊕ κ) × K → ℝ
  Gc : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ
  Nc : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ
  hxc : vn xc ≤ vn x
  hGc : OpLe Gc Q.μ⁻¹
  hNc : OpLe Nc (Q.μ⁻¹ * (Q.π₀ / Fintype.card ι) * Q.μ⁻¹)

namespace Consts

variable (Q : Consts ι κ)

/-- `s = √n`. -/
noncomputable def s (_Q : Consts ι κ) : ℝ := Real.sqrt (Fintype.card ι)
/-- `β = √(1 + 1/α)`, so that `√(n+p) = β √n`. -/
noncomputable def β : ℝ := Real.sqrt (1 + Q.α⁻¹)

lemma s_one : 1 ≤ Q.s := by
  unfold s; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt Q.hn
lemma s_pos : 0 < Q.s := lt_of_lt_of_le one_pos Q.s_one
lemma s_sq : Q.s ^ 2 = Fintype.card ι := Real.sq_sqrt (Nat.cast_nonneg _)
lemma p_eq : (Fintype.card κ : ℝ) = Q.s ^ 2 / Q.α := by
  rw [Q.s_sq, Q.hnp]; field_simp [Q.hα.ne']
include Q in
lemma p_pos : 0 < (Fintype.card κ : ℝ) := by
  rw [Q.p_eq]; exact div_pos (pow_pos Q.s_pos 2) Q.hα
lemma np_eq : (Fintype.card ι : ℝ) + Fintype.card κ = Q.s ^ 2 * (1 + Q.α⁻¹) := by
  rw [Q.p_eq, ← Q.s_sq]; field_simp [Q.hα.ne']
lemma d_eq : (Fintype.card ((ι ⊕ κ) × K) : ℝ) = Q.s ^ 2 * (1 + Q.α⁻¹) * Fintype.card K := by
  rw [Fintype.card_prod, Fintype.card_sum]; push_cast; rw [Q.np_eq]
lemma sqrtR_eq : Real.sqrt (Fintype.card (ι ⊕ κ)) = Q.s * Q.β := by
  rw [Fintype.card_sum]; push_cast; rw [Q.np_eq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq Q.s_pos.le]; rfl
lemma β_nonneg : 0 ≤ Q.β := Real.sqrt_nonneg _
lemma one_add_inv_pos : 0 < 1 + Q.α⁻¹ := by have := inv_pos.mpr Q.hα; linarith

end Consts

/-- The uniform Hessian bound `‖M‖ ≤ φ₂/n` gives `MBound`. -/
lemma MBound.of_opLe {Q : Consts ι κ} {M : Matrix Ix Ix ℝ} {x : Ix → ℝ} (h : OpLe M (Q.φ₂ / Fintype.card ι)) :
    MBound Q M x := by
  have hs := Q.s_pos; have hs1 := Q.s_one; have hφ := Q.hφ₂
  have hn : (0:ℝ) < Fintype.card ι := lt_of_lt_of_le one_pos Q.hn
  have hx := vn_nonneg x
  have hZ : 1 ≤ 1 + vn x / Q.s := by have := div_nonneg hx hs.le; linarith
  refine ⟨h.mono ?_, fun A c hc hA => ?_⟩
  · refine div_le_div_of_nonneg_right ?_ hn.le
    change Q.φ₂ ≤ Q.φ₂ * (Q.s + vn x)
    have : 1 ≤ Q.s + vn x := by linarith
    nlinarith
  · have := phi_col_le (trL M) (div_nonneg hφ hn.le) (trL_rankOne h) hA
    rw [trL_apply, Q.d_eq, ← Q.s_sq] at this
    refine this.trans ?_
    have e : Q.φ₂ / Q.s ^ 2 * (Q.s ^ 2 * (1 + Q.α⁻¹) * Fintype.card K) * c =
        Q.φ₂ * (1 + Q.α⁻¹) * Fintype.card K * 1 * c := by field_simp
    rw [e]
    have := Q.one_add_inv_pos
    have : 0 ≤ Q.φ₂ * (1 + Q.α⁻¹) * Fintype.card K := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ this) hc

namespace Consts

variable (Q : Consts ι κ)

/-- `ν = π₀/(nμ²)`, the bound on `‖N‖`. -/
noncomputable def ν : ℝ := Q.μ⁻¹ * (Q.π₀ / Fintype.card ι) * Q.μ⁻¹
lemma ν_eq : Q.ν = Q.π₀ * Q.μ⁻¹ ^ 2 / Q.s ^ 2 := by unfold ν; rw [← Q.s_sq]; ring
lemma ν_nonneg : 0 ≤ Q.ν := by
  rw [ν_eq]; have := Q.hπ₀; have := Q.hμ; have := Q.s_pos; positivity

/-- The bound `‖v‖ ≤ V/√n`, with `V = c₃ k π₀ β / μ³`. -/
noncomputable def V : ℝ := Q.c₃ * Fintype.card K * Q.π₀ * Q.β * Q.μ⁻¹ ^ 3

end Consts

namespace Frozen

variable {Q : Consts ι κ} (S : Frozen Q K)

noncomputable def N : Matrix Ix Ix ℝ := S.G * S.P * S.G
noncomputable def u : Ix → ℝ := S.G *ᵥ S.g
noncomputable def v : Ix → ℝ := S.G *ᵥ wv S.T S.N
noncomputable def AR : Matrix Ix Ix ℝ := S.G * Rmat (Fintype.card κ) S.xc * S.G
noncomputable def AΔ : Matrix Ix Ix ℝ := S.G * S.DΔ * S.G
/-- The normalised size `Z = 1 + ‖x‖/√n`. -/
noncomputable def Z : ℝ := 1 + vn S.x / Q.s

lemma Z_one : 1 ≤ S.Z := by
  unfold Z; have := div_nonneg (vn_nonneg S.x) Q.s_pos.le; linarith
lemma Z_nonneg : 0 ≤ S.Z := zero_le_one.trans S.Z_one
lemma vn_x_le : vn S.x ≤ Q.s * S.Z := by
  unfold Z; rw [mul_add, mul_div_cancel₀ _ Q.s_pos.ne']; linarith [Q.s_pos]
lemma vn_xc_le : vn S.xc ≤ Q.s * S.Z := S.hxc.trans S.vn_x_le
lemma vn_u_le : vn S.u ≤ Q.μ⁻¹ * Q.φ₁ * S.Z / Q.s := by
  have h1 : vn S.u ≤ Q.μ⁻¹ * vn S.g := S.hG S.g
  have h2 : vn S.g ≤ Q.φ₁ * (Q.s + vn S.x) / Fintype.card ι := S.hg
  have hs := Q.s_pos
  rw [← Q.s_sq] at h2
  have : Q.φ₁ * (Q.s + vn S.x) / Q.s ^ 2 = Q.φ₁ * S.Z / Q.s := by
    unfold Z; field_simp
  rw [this] at h2
  calc vn S.u ≤ Q.μ⁻¹ * vn S.g := h1
    _ ≤ Q.μ⁻¹ * (Q.φ₁ * S.Z / Q.s) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr Q.hμ.le)
    _ = _ := by ring
lemma N_op : OpLe S.N Q.ν :=
  (N_props Q.hμ S.hG S.hGs S.hP S.hPs (div_nonneg Q.hπ₀ (Nat.cast_nonneg _))).1
lemma N_symm : S.Nᵀ = S.N :=
  (N_props Q.hμ S.hG S.hGs S.hP S.hPs (div_nonneg Q.hπ₀ (Nat.cast_nonneg _))).2
lemma vn_v_le' : vn S.v ≤ (Consts.V (K := K) Q) / Q.s := by
  have h := vn_v_le Q.hμ Q.hc₃ Q.ν_nonneg S.hT S.hG S.N_op S.N_symm
  rw [Q.sqrtR_eq, Q.ν_eq] at h
  have hs := Q.s_pos
  refine h.trans (le_of_eq ?_)
  unfold Consts.V; field_simp

/-! ### Step 1: deterministic normalised bounds -/

lemma shape3 {K' a' : ℝ} (hK : 0 ≤ K') {Z s : ℝ} (hZ : 1 ≤ Z) (hs : 1 ≤ s) (n m : ℕ)
    (hn : n ≤ 3) (hm : 1 ≤ m) (h : a' = K' * Z ^ n / s ^ m) : a' ≤ K' * Z ^ 3 / s := by
  subst h
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have h1 : Z ^ n ≤ Z ^ 3 := pow_le_pow_right₀ hZ hn
  have h2 : s ^ 1 ≤ s ^ m := pow_le_pow_right₀ hs hm
  rw [pow_one] at h2
  rw [div_le_div_iff₀ (pow_pos hs0 m) hs0]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hK) h2 hs0.le
    (mul_nonneg hK (pow_nonneg (zero_le_one.trans hZ) 3))

/-- As `shape3`, keeping the rate `s⁻² = n⁻¹`. -/
lemma shape3' {K' a' : ℝ} (hK : 0 ≤ K') {Z s : ℝ} (hZ : 1 ≤ Z) (hs : 1 ≤ s) (n m : ℕ)
    (hn : n ≤ 3) (hm : 2 ≤ m) (h : a' = K' * Z ^ n / s ^ m) : a' ≤ K' * Z ^ 3 / s ^ 2 := by
  subst h
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have h1 : Z ^ n ≤ Z ^ 3 := pow_le_pow_right₀ hZ hn
  have h2 : s ^ 2 ≤ s ^ m := pow_le_pow_right₀ hs hm
  rw [div_le_div_iff₀ (pow_pos hs0 m) (pow_pos hs0 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hK) h2 (pow_pos hs0 2).le
    (mul_nonneg hK (pow_nonneg (zero_le_one.trans hZ) 3))

/-- `K' Z³/s² ≤ K' Z³/s` for `s ≥ 1`. -/
lemma s2_le {K' Z s : ℝ} (hK : 0 ≤ K') (hZ : 0 ≤ Z) (hs : 1 ≤ s) : K' * Z ^ 3 / s ^ 2 ≤ K' * Z ^ 3 / s := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  exact div_le_div_of_nonneg_left (by positivity) hs0 (by nlinarith)

lemma shape2 {K' a' δ : ℝ} (hK : 0 ≤ K') (hδ : 0 ≤ δ) {Z : ℝ} (hZ : 1 ≤ Z) (n : ℕ)
    (hn : n ≤ 2) (h : a' = K' * Z ^ n * δ) : a' ≤ K' * Z ^ 2 * δ := by
  subst h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ hn) hK) hδ

section Constants
variable (Q) (K)
/-! The explicit constants (`k = |K|`). -/
noncomputable def K1 : ℝ := 2 * Fintype.card K * Q.μ⁻¹ ^ 2 * Q.φ₁ * Q.α
noncomputable def K2 : ℝ := 2 * Q.φ₂ * Q.μ⁻¹ ^ 2 * Fintype.card K * Q.α
noncomputable def K3 : ℝ := 2 * Q.c₃ * Q.φ₁ * Q.μ⁻¹ ^ 3 * Fintype.card K * Q.α
noncomputable def K4 : ℝ := 2 * (Fintype.card K : ℝ) ^ 2 * Q.μ⁻¹ ^ 3 * Q.α * (1 + Q.α⁻¹) * Q.π₀
noncomputable def K5 : ℝ := 2 * Fintype.card K * Q.μ⁻¹ * (Consts.V (K := K) Q) * Q.α
noncomputable def K6 : ℝ := 2 * Q.c₃ * (Consts.V (K := K) Q) * Q.μ⁻¹ ^ 2 * Fintype.card K * Q.α
noncomputable def K7 : ℝ := 2 * Q.c₄ * (Fintype.card K : ℝ) ^ 2 * Q.π₀ * Q.μ⁻¹ ^ 4 * Q.α
noncomputable def K8 : ℝ := 2 * (Fintype.card K : ℝ) ^ 2 * Q.c₃ ^ 2 * Q.π₀ * Q.μ⁻¹ ^ 5 * Q.α
noncomputable def K9 : ℝ := 2 * (1 + Q.α⁻¹) * Q.α * (Fintype.card K * Real.sqrt (Fintype.card K)) *
  Q.c₃ * Q.π₀ * Q.μ⁻¹ ^ 4
noncomputable def K10 : ℝ := 2 * Q.μ⁻¹ * Fintype.card K * Q.α
noncomputable def K11 : ℝ := Q.μ⁻¹ * Q.φ₁
noncomputable def K12 : ℝ := Q.φ₂ * (1 + Q.α⁻¹) * Fintype.card K * Q.μ⁻¹ ^ 2
noncomputable def K13 : ℝ := Fintype.card K * Q.c₃ * Q.β * Q.φ₁ * Q.μ⁻¹ ^ 3
noncomputable def K14 : ℝ := (1 + Q.α⁻¹) * Fintype.card K * Q.π₀ * Q.μ⁻¹ ^ 2
noncomputable def K15 : ℝ := Consts.V (K := K) Q
noncomputable def K16 : ℝ := Fintype.card K * Q.c₃ * Q.β * (Consts.V (K := K) Q) * Q.μ⁻¹ ^ 2
noncomputable def K17 : ℝ := Q.c₄ * (Fintype.card K : ℝ) ^ 2 * (1 + Q.α⁻¹) * Q.π₀ * Q.μ⁻¹ ^ 4
noncomputable def K18 : ℝ := (Fintype.card K : ℝ) ^ 2 * Q.c₃ ^ 2 * (1 + Q.α⁻¹) * Q.π₀ * Q.μ⁻¹ ^ 5
end Constants

/-! ### The ten crossing terms, normalised -/

theorem t1_le' : |S.u ⬝ᵥ (Somat (Fintype.card κ) S.Gc *ᵥ S.x)| ≤ K1 K Q * S.Z ^ 3 / Q.s ^ 2 := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hZ := S.Z_nonneg
  calc _ ≤ 2 * (Fintype.card K : ℝ) * Q.μ⁻¹ * vn S.u * vn S.x / Fintype.card κ :=
        cross_S Q.hμ S.hGc Q.p_pos S.u S.x
    _ ≤ 2 * (Fintype.card K : ℝ) * Q.μ⁻¹ * (Q.μ⁻¹ * Q.φ₁ * S.Z / Q.s) * (Q.s * S.Z) /
          Fintype.card κ := by
          gcongr
          all_goals first | exact S.vn_u_le | exact S.vn_x_le | exact vn_nonneg _ | positivity
    _ ≤ _ := shape3' (by unfold K1; positivity) S.Z_one Q.s_one 2 2 (by norm_num) le_rfl
        (by rw [Q.p_eq]; unfold K1; fsr)

theorem t1_le : |S.u ⬝ᵥ (Somat (Fintype.card κ) S.Gc *ᵥ S.x)| ≤ K1 K Q * S.Z ^ 3 / Q.s :=
  (S.t1_le').trans (s2_le (by have := Q.hμ; have := Q.hα; have := Q.hφ₁; have := Q.hφ₂; have := Q.hc₃; have := Q.hc₄; have := Q.hπ₀; have := Q.β_nonneg; have := Q.one_add_inv_pos; have : 0 ≤ Consts.V (K := K) Q := (by unfold Consts.V; positivity); unfold K1; positivity) S.Z_nonneg Q.s_one)

theorem t2_le : |trace (S.M * S.AR)| ≤ K2 K Q * S.Z ^ 3 / Q.s := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₂ := Q.hφ₂; have hZ := S.Z_nonneg
  have hx := vn_nonneg S.x
  have h0 : 0 ≤ Q.φ₂ * (Real.sqrt (Fintype.card ι) + vn S.x) / Fintype.card ι := by
    have := Real.sqrt_nonneg (Fintype.card ι : ℝ); have : (0:ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    positivity
  have e : Q.φ₂ * (Real.sqrt (Fintype.card ι) + vn S.x) / Fintype.card ι = Q.φ₂ * S.Z / Q.s := by
    change Q.φ₂ * (Q.s + vn S.x) / Fintype.card ι = _
    rw [← Q.s_sq]; unfold Frozen.Z; field_simp
  calc _ ≤ 2 * (Q.φ₂ * (Real.sqrt (Fintype.card ι) + vn S.x) / Fintype.card ι * Q.μ⁻¹ ^ 2) *
          Fintype.card K * vn S.xc ^ 2 / Fintype.card κ :=
        cross_Phi Q.hμ S.hG S.hGs Q.p_pos h0 S.hM.op S.xc
    _ = 2 * (Q.φ₂ * S.Z / Q.s * Q.μ⁻¹ ^ 2) * Fintype.card K * vn S.xc ^ 2 / Fintype.card κ := by
          rw [e]
    _ ≤ 2 * (Q.φ₂ * S.Z / Q.s * Q.μ⁻¹ ^ 2) * Fintype.card K * (Q.s * S.Z) ^ 2 /
          Fintype.card κ := by
          gcongr
          all_goals first | exact S.vn_xc_le | exact vn_nonneg _
    _ = K2 K Q * S.Z ^ 3 / Q.s := by rw [Q.p_eq]; unfold K2; fsr

/-- Term 2 at the rate `n⁻¹`, under the paper's `‖∇²Φ‖ ≤ φ₂/n` (`eq:Phiass`). -/
theorem t2_le' (hop : OpLe S.M (Q.φ₂ / Fintype.card ι)) :
    |trace (S.M * S.AR)| ≤ K2 K Q * S.Z ^ 3 / Q.s ^ 2 := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₂ := Q.hφ₂; have hZ := S.Z_nonneg
  have h0 : 0 ≤ Q.φ₂ / Fintype.card ι := div_nonneg hφ₂ (Nat.cast_nonneg _)
  calc _ ≤ 2 * (Q.φ₂ / Fintype.card ι * Q.μ⁻¹ ^ 2) * Fintype.card K * vn S.xc ^ 2 / Fintype.card κ :=
        cross_Phi Q.hμ S.hG S.hGs Q.p_pos h0 hop S.xc
    _ ≤ 2 * (Q.φ₂ / Fintype.card ι * Q.μ⁻¹ ^ 2) * Fintype.card K * (Q.s * S.Z) ^ 2 / Fintype.card κ := by
          gcongr
          all_goals first | exact S.vn_xc_le | exact vn_nonneg _
    _ ≤ _ := shape3' (by unfold K2; positivity) S.Z_one Q.s_one 2 2 (by norm_num) le_rfl
        (by rw [Q.p_eq, ← Q.s_sq]; unfold K2; fsr)

theorem t3_le : |nabla3 S.T S.u S.AR| ≤ K3 K Q * S.Z ^ 3 / Q.s := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hφ₂ := Q.hφ₂
  have hc₃ := Q.hc₃; have hc₄ := Q.hc₄; have hπ := Q.hπ₀; have hZ := S.Z_nonneg; have hβ := Q.β_nonneg
  have hαi := Q.one_add_inv_pos; have hV : 0 ≤ Consts.V (K := K) Q := by unfold Consts.V; positivity
  calc _ ≤ 2 * (Q.c₃ * vn S.u * Q.μ⁻¹ ^ 2) * Fintype.card K * vn S.xc ^ 2 / Fintype.card κ :=
        cross_nabla3 Q.hμ S.hG S.hGs Q.p_pos Q.hc₃ S.hT S.u S.xc
    _ ≤ 2 * (Q.c₃ * (Q.μ⁻¹ * Q.φ₁ * S.Z / Q.s) * Q.μ⁻¹ ^ 2) * Fintype.card K * (Q.s * S.Z) ^ 2 /
          Fintype.card κ := by
          gcongr
          all_goals first | exact S.vn_u_le | exact S.vn_xc_le | exact S.vn_v_le' | exact vn_nonneg _ | positivity
    _ ≤ _ := shape3 (by unfold K3; positivity) S.Z_one Q.s_one 3 1 (by norm_num) (by norm_num)
        (by rw [Q.p_eq]; unfold K3; fsr)

theorem t4_le' : |trace (S.N * Somat (Fintype.card κ) S.Gc)| ≤ K4 K Q * S.Z ^ 3 / Q.s ^ 2 := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hφ₂ := Q.hφ₂
  have hc₃ := Q.hc₃; have hc₄ := Q.hc₄; have hπ := Q.hπ₀; have hZ := S.Z_nonneg; have hβ := Q.β_nonneg
  have hαi := Q.one_add_inv_pos; have hV : 0 ≤ Consts.V (K := K) Q := by unfold Consts.V; positivity
  calc _ ≤ 2 * (Fintype.card K : ℝ) * Q.μ⁻¹ / Fintype.card κ * Fintype.card ((ι ⊕ κ) × K) * Q.ν :=
        cross_NS Q.hμ S.hGc Q.p_pos Q.ν_nonneg S.N_op S.N_symm
    _ ≤ _ := shape3' (by unfold K4; positivity) S.Z_one Q.s_one 0 2 (by norm_num) le_rfl
        (by rw [Q.d_eq, Q.p_eq, Q.ν_eq]; unfold K4; fsr)

theorem t4_le : |trace (S.N * Somat (Fintype.card κ) S.Gc)| ≤ K4 K Q * S.Z ^ 3 / Q.s :=
  (S.t4_le').trans (s2_le (by have := Q.hμ; have := Q.hα; have := Q.hφ₁; have := Q.hφ₂; have := Q.hc₃; have := Q.hc₄; have := Q.hπ₀; have := Q.β_nonneg; have := Q.one_add_inv_pos; have : 0 ≤ Consts.V (K := K) Q := (by unfold Consts.V; positivity); unfold K4; positivity) S.Z_nonneg Q.s_one)

theorem t5_le' : |S.v ⬝ᵥ (Somat (Fintype.card κ) S.Gc *ᵥ S.x)| ≤ K5 K Q * S.Z ^ 3 / Q.s ^ 2 := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hφ₂ := Q.hφ₂
  have hc₃ := Q.hc₃; have hc₄ := Q.hc₄; have hπ := Q.hπ₀; have hZ := S.Z_nonneg; have hβ := Q.β_nonneg
  have hαi := Q.one_add_inv_pos; have hV : 0 ≤ Consts.V (K := K) Q := by unfold Consts.V; positivity
  calc _ ≤ 2 * (Fintype.card K : ℝ) * Q.μ⁻¹ * vn S.v * vn S.x / Fintype.card κ :=
        cross_S Q.hμ S.hGc Q.p_pos S.v S.x
    _ ≤ 2 * (Fintype.card K : ℝ) * Q.μ⁻¹ * (Consts.V (K := K) Q / Q.s) * (Q.s * S.Z) /
          Fintype.card κ := by
          gcongr
          all_goals first | exact S.vn_u_le | exact S.vn_x_le | exact S.vn_v_le' | exact vn_nonneg _ | positivity
    _ ≤ _ := shape3' (by unfold K5; positivity) S.Z_one Q.s_one 1 2 (by norm_num) le_rfl
        (by rw [Q.p_eq]; unfold K5; fsr)

theorem t5_le : |S.v ⬝ᵥ (Somat (Fintype.card κ) S.Gc *ᵥ S.x)| ≤ K5 K Q * S.Z ^ 3 / Q.s :=
  (S.t5_le').trans (s2_le (by have := Q.hμ; have := Q.hα; have := Q.hφ₁; have := Q.hφ₂; have := Q.hc₃; have := Q.hc₄; have := Q.hπ₀; have := Q.β_nonneg; have := Q.one_add_inv_pos; have : 0 ≤ Consts.V (K := K) Q := (by unfold Consts.V; positivity); unfold K5; positivity) S.Z_nonneg Q.s_one)

theorem t6_le : |nabla3 S.T S.v S.AR| ≤ K6 K Q * S.Z ^ 3 / Q.s := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hφ₂ := Q.hφ₂
  have hc₃ := Q.hc₃; have hc₄ := Q.hc₄; have hπ := Q.hπ₀; have hZ := S.Z_nonneg; have hβ := Q.β_nonneg
  have hαi := Q.one_add_inv_pos; have hV : 0 ≤ Consts.V (K := K) Q := by unfold Consts.V; positivity
  calc _ ≤ 2 * (Q.c₃ * vn S.v * Q.μ⁻¹ ^ 2) * Fintype.card K * vn S.xc ^ 2 / Fintype.card κ :=
        cross_nabla3 Q.hμ S.hG S.hGs Q.p_pos Q.hc₃ S.hT S.v S.xc
    _ ≤ 2 * (Q.c₃ * (Consts.V (K := K) Q / Q.s) * Q.μ⁻¹ ^ 2) * Fintype.card K * (Q.s * S.Z) ^ 2 /
          Fintype.card κ := by
          gcongr
          all_goals first | exact S.vn_u_le | exact S.vn_xc_le | exact S.vn_v_le' | exact vn_nonneg _ | positivity
    _ ≤ _ := shape3 (by unfold K6; positivity) S.Z_one Q.s_one 2 1 (by norm_num) (by norm_num)
        (by rw [Q.p_eq]; unfold K6; fsr)

theorem t7_le' : |nabla4 S.F S.N S.AR| ≤ K7 K Q * S.Z ^ 3 / Q.s ^ 2 := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hφ₂ := Q.hφ₂
  have hc₃ := Q.hc₃; have hc₄ := Q.hc₄; have hπ := Q.hπ₀; have hZ := S.Z_nonneg; have hβ := Q.β_nonneg
  have hαi := Q.one_add_inv_pos; have hV : 0 ≤ Consts.V (K := K) Q := by unfold Consts.V; positivity
  calc _ ≤ 2 * (Q.c₄ * Fintype.card K * Q.ν * Q.μ⁻¹ ^ 2) * Fintype.card K * vn S.xc ^ 2 /
          Fintype.card κ :=
        cross_nabla4 Q.hμ S.hG S.hGs Q.p_pos Q.hc₄ S.hF Q.ν_nonneg S.N_op S.N_symm S.xc
    _ ≤ 2 * (Q.c₄ * Fintype.card K * Q.ν * Q.μ⁻¹ ^ 2) * Fintype.card K * (Q.s * S.Z) ^ 2 /
          Fintype.card κ := by
          have := Q.ν_nonneg
          gcongr
          all_goals first | exact S.vn_xc_le | exact vn_nonneg _
    _ ≤ _ := shape3' (by unfold K7; positivity) S.Z_one Q.s_one 2 2 (by norm_num) le_rfl
        (by rw [Q.p_eq, Q.ν_eq]; unfold K7; fsr)

theorem t7_le : |nabla4 S.F S.N S.AR| ≤ K7 K Q * S.Z ^ 3 / Q.s :=
  (S.t7_le').trans (s2_le (by have := Q.hμ; have := Q.hα; have := Q.hφ₁; have := Q.hφ₂; have := Q.hc₃; have := Q.hc₄; have := Q.hπ₀; have := Q.β_nonneg; have := Q.one_add_inv_pos; have : 0 ≤ Consts.V (K := K) Q := (by unfold Consts.V; positivity); unfold K7; positivity) S.Z_nonneg Q.s_one)

theorem t8_le' : |calT S.T S.G S.N S.AR| ≤ K8 K Q * S.Z ^ 3 / Q.s ^ 2 := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hφ₂ := Q.hφ₂
  have hc₃ := Q.hc₃; have hc₄ := Q.hc₄; have hπ := Q.hπ₀; have hZ := S.Z_nonneg; have hβ := Q.β_nonneg
  have hαi := Q.one_add_inv_pos; have hV : 0 ≤ Consts.V (K := K) Q := by unfold Consts.V; positivity
  calc _ ≤ 2 * (Fintype.card K * Q.c₃ ^ 2 * Q.ν * Q.μ⁻¹ * Q.μ⁻¹ ^ 2) * Fintype.card K *
          vn S.xc ^ 2 / Fintype.card κ :=
        cross_calT Q.hμ S.hG S.hGs Q.p_pos Q.hc₃ S.hT Q.ν_nonneg S.N_op S.N_symm S.xc
    _ ≤ 2 * (Fintype.card K * Q.c₃ ^ 2 * Q.ν * Q.μ⁻¹ * Q.μ⁻¹ ^ 2) * Fintype.card K *
          (Q.s * S.Z) ^ 2 / Fintype.card κ := by
          have := Q.ν_nonneg
          gcongr
          all_goals first | exact S.vn_xc_le | exact vn_nonneg _
    _ ≤ _ := shape3' (by unfold K8; positivity) S.Z_one Q.s_one 2 2 (by norm_num) le_rfl
        (by rw [Q.p_eq, Q.ν_eq]; unfold K8; fsr)

theorem t8_le : |calT S.T S.G S.N S.AR| ≤ K8 K Q * S.Z ^ 3 / Q.s :=
  (S.t8_le').trans (s2_le (by have := Q.hμ; have := Q.hα; have := Q.hφ₁; have := Q.hφ₂; have := Q.hc₃; have := Q.hc₄; have := Q.hπ₀; have := Q.β_nonneg; have := Q.one_add_inv_pos; have : 0 ≤ Consts.V (K := K) Q := (by unfold Consts.V; positivity); unfold K8; positivity) S.Z_nonneg Q.s_one)

theorem t9_le : |C1 (Fintype.card κ) S.T S.G S.Nc S.xc| ≤ K9 K Q * S.Z ^ 3 / Q.s := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hφ₂ := Q.hφ₂
  have hc₃ := Q.hc₃; have hc₄ := Q.hc₄; have hπ := Q.hπ₀; have hZ := S.Z_nonneg; have hβ := Q.β_nonneg
  have hαi := Q.one_add_inv_pos; have hV : 0 ≤ Consts.V (K := K) Q := by unfold Consts.V; positivity
  calc _ ≤ 2 * ((Fintype.card ι : ℝ) + Fintype.card κ) *
          (Fintype.card K * Real.sqrt (Fintype.card K)) * (Q.c₃ * Q.μ⁻¹ ^ 2 * Q.ν) * vn S.xc /
          Fintype.card κ :=
        C1_le Q.p_pos Q.hc₃ Q.hμ Q.ν_nonneg S.hT S.hG S.hGs S.hNc S.xc
    _ ≤ 2 * ((Fintype.card ι : ℝ) + Fintype.card κ) *
          (Fintype.card K * Real.sqrt (Fintype.card K)) * (Q.c₃ * Q.μ⁻¹ ^ 2 * Q.ν) * (Q.s * S.Z) /
          Fintype.card κ := by
          have := Q.ν_nonneg
          gcongr
          all_goals first | exact S.vn_xc_le | exact vn_nonneg _
    _ ≤ _ := shape3 (by unfold K9; positivity) S.Z_one Q.s_one 1 1 (by norm_num) (by norm_num)
        (by rw [Q.np_eq, Q.p_eq, Q.ν_eq]; unfold K9; fsr)

theorem t10_le' : |trace (S.G * Rmat (Fintype.card κ) S.x)| / Fintype.card ι ≤ K10 K Q * S.Z ^ 3 / Q.s ^ 2 := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hφ₂ := Q.hφ₂
  have hc₃ := Q.hc₃; have hc₄ := Q.hc₄; have hπ := Q.hπ₀; have hZ := S.Z_nonneg; have hβ := Q.β_nonneg
  have hαi := Q.one_add_inv_pos; have hV : 0 ≤ Consts.V (K := K) Q := by unfold Consts.V; positivity
  calc _ ≤ 2 * Q.μ⁻¹ * Fintype.card K * vn S.x ^ 2 / Fintype.card κ / Fintype.card ι :=
        div_le_div_of_nonneg_right (cross_GR Q.hμ S.hG Q.p_pos S.x) (Nat.cast_nonneg _)
    _ ≤ 2 * Q.μ⁻¹ * Fintype.card K * (Q.s * S.Z) ^ 2 / Fintype.card κ / Fintype.card ι := by
          gcongr
          all_goals first | exact S.vn_u_le | exact S.vn_x_le | exact S.vn_v_le' | exact vn_nonneg _ | positivity
    _ ≤ _ := shape3' (by unfold K10; positivity) S.Z_one Q.s_one 2 2 (by norm_num) le_rfl
        (by rw [Q.p_eq, ← Q.s_sq]; unfold K10; fsr)

theorem t10_le : |trace (S.G * Rmat (Fintype.card κ) S.x)| / Fintype.card ι ≤ K10 K Q * S.Z ^ 3 / Q.s :=
  (S.t10_le').trans (s2_le (by have := Q.hμ; have := Q.hα; have := Q.hφ₁; have := Q.hφ₂; have := Q.hc₃; have := Q.hc₄; have := Q.hπ₀; have := Q.β_nonneg; have := Q.one_add_inv_pos; have : 0 ≤ Consts.V (K := K) Q := (by unfold Consts.V; positivity); unfold K10; positivity) S.Z_nonneg Q.s_one)

/-! ### The eight first-order terms, normalised -/

theorem f11_le : |S.u ⬝ᵥ (S.Dχ *ᵥ S.x)| ≤ K11 Q * S.Z ^ 2 * S.δχ := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hφ₂ := Q.hφ₂
  have hc₃ := Q.hc₃; have hc₄ := Q.hc₄; have hπ := Q.hπ₀; have hZ := S.Z_nonneg; have hβ := Q.β_nonneg
  have hαi := Q.one_add_inv_pos; have hV : 0 ≤ Consts.V (K := K) Q := by unfold Consts.V; positivity
  have := S.hδχ
  calc _ ≤ S.δχ * vn S.u * vn S.x := fo_D S.hδχ S.hDχ S.u S.x
    _ ≤ S.δχ * (Q.μ⁻¹ * Q.φ₁ * S.Z / Q.s) * (Q.s * S.Z) := by
          gcongr
          all_goals first | exact S.vn_u_le | exact S.vn_x_le | exact S.vn_v_le' | exact vn_nonneg _ | positivity
    _ ≤ _ := shape2 (by unfold K11; positivity) S.hδχ S.Z_one 2 le_rfl (by unfold K11; fsr)

theorem f12_le : |trace (S.M * S.AΔ)| ≤ K12 K Q * S.Z ^ 2 * S.δΔ := by
  have hμ := Q.hμ; have hφ₂ := Q.hφ₂; have hαi := Q.one_add_inv_pos
  have := S.hδΔ
  have hc : 0 ≤ Q.μ⁻¹ * S.δΔ * Q.μ⁻¹ := by have := inv_nonneg.2 hμ.le; positivity
  calc _ ≤ Q.φ₂ * (1 + Q.α⁻¹) * Fintype.card K * (1 + vn S.x / Real.sqrt (Fintype.card ι)) *
          (Q.μ⁻¹ * S.δΔ * Q.μ⁻¹) :=
        S.hM.tr _ _ hc (opLe_AΔ Q.hμ S.hδΔ S.hG S.hDΔ)
    _ = K12 K Q * S.Z ^ 1 * S.δΔ := by unfold K12 Frozen.Z Consts.s; ring
    _ ≤ _ := shape2 (by unfold K12; positivity) S.hδΔ S.Z_one 1 (by norm_num) rfl

theorem f13_le : |nabla3 S.T S.u S.AΔ| ≤ K13 K Q * S.Z ^ 2 * S.δΔ := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hφ₂ := Q.hφ₂
  have hc₃ := Q.hc₃; have hc₄ := Q.hc₄; have hπ := Q.hπ₀; have hZ := S.Z_nonneg; have hβ := Q.β_nonneg
  have hαi := Q.one_add_inv_pos; have hV : 0 ≤ Consts.V (K := K) Q := by unfold Consts.V; positivity
  have := S.hδΔ
  calc _ ≤ Fintype.card K * Q.c₃ * (Q.s * Q.β) * vn S.u * (Q.μ⁻¹ * S.δΔ * Q.μ⁻¹) := by
        have h := fo_nabla3 Q.hμ S.hG S.hδΔ S.hDΔ Q.hc₃ S.hT S.u
        rwa [Q.sqrtR_eq] at h
    _ ≤ Fintype.card K * Q.c₃ * (Q.s * Q.β) * (Q.μ⁻¹ * Q.φ₁ * S.Z / Q.s) *
          (Q.μ⁻¹ * S.δΔ * Q.μ⁻¹) := by
          gcongr
          all_goals first | exact S.vn_u_le | exact S.vn_x_le | exact S.vn_v_le' | exact vn_nonneg _ | positivity
    _ ≤ _ := shape2 (by unfold K13; positivity) S.hδΔ S.Z_one 1 (by norm_num) (by unfold K13; fsr)

theorem f14_le : |trace (S.N * S.Dχ)| ≤ K14 K Q * S.Z ^ 2 * S.δχ := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hφ₂ := Q.hφ₂
  have hc₃ := Q.hc₃; have hc₄ := Q.hc₄; have hπ := Q.hπ₀; have hZ := S.Z_nonneg; have hβ := Q.β_nonneg
  have hαi := Q.one_add_inv_pos; have hV : 0 ≤ Consts.V (K := K) Q := by unfold Consts.V; positivity
  have := S.hδχ
  calc _ ≤ S.δχ * Fintype.card ((ι ⊕ κ) × K) * Q.ν := fo_ND S.hδχ S.hDχ Q.ν_nonneg S.N_op S.N_symm
    _ ≤ _ := shape2 (by unfold K14; positivity) S.hδχ S.Z_one 0 (by norm_num)
        (by rw [Q.d_eq, Q.ν_eq]; unfold K14; fsr)

theorem f15_le : |S.v ⬝ᵥ (S.Dχ *ᵥ S.x)| ≤ K15 K Q * S.Z ^ 2 * S.δχ := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hφ₂ := Q.hφ₂
  have hc₃ := Q.hc₃; have hc₄ := Q.hc₄; have hπ := Q.hπ₀; have hZ := S.Z_nonneg; have hβ := Q.β_nonneg
  have hαi := Q.one_add_inv_pos; have hV : 0 ≤ Consts.V (K := K) Q := by unfold Consts.V; positivity
  have := S.hδχ
  calc _ ≤ S.δχ * vn S.v * vn S.x := fo_D S.hδχ S.hDχ S.v S.x
    _ ≤ S.δχ * (Consts.V (K := K) Q / Q.s) * (Q.s * S.Z) := by
          gcongr
          all_goals first | exact S.vn_u_le | exact S.vn_x_le | exact S.vn_v_le' | exact vn_nonneg _ | positivity
    _ ≤ _ := shape2 (by unfold K15; positivity) S.hδχ S.Z_one 1 (by norm_num) (by unfold K15; fsr)

theorem f16_le : |nabla3 S.T S.v S.AΔ| ≤ K16 K Q * S.Z ^ 2 * S.δΔ := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hφ₂ := Q.hφ₂
  have hc₃ := Q.hc₃; have hc₄ := Q.hc₄; have hπ := Q.hπ₀; have hZ := S.Z_nonneg; have hβ := Q.β_nonneg
  have hαi := Q.one_add_inv_pos; have hV : 0 ≤ Consts.V (K := K) Q := by unfold Consts.V; positivity
  have := S.hδΔ
  calc _ ≤ Fintype.card K * Q.c₃ * (Q.s * Q.β) * vn S.v * (Q.μ⁻¹ * S.δΔ * Q.μ⁻¹) := by
        have h := fo_nabla3 Q.hμ S.hG S.hδΔ S.hDΔ Q.hc₃ S.hT S.v
        rwa [Q.sqrtR_eq] at h
    _ ≤ Fintype.card K * Q.c₃ * (Q.s * Q.β) * (Consts.V (K := K) Q / Q.s) *
          (Q.μ⁻¹ * S.δΔ * Q.μ⁻¹) := by
          gcongr
          all_goals first | exact S.vn_u_le | exact S.vn_x_le | exact S.vn_v_le' | exact vn_nonneg _ | positivity
    _ ≤ _ := shape2 (by unfold K16; positivity) S.hδΔ S.Z_one 0 (by norm_num) (by unfold K16; fsr)

theorem f17_le : |nabla4 S.F S.N S.AΔ| ≤ K17 K Q * S.Z ^ 2 * S.δΔ := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hφ₂ := Q.hφ₂
  have hc₃ := Q.hc₃; have hc₄ := Q.hc₄; have hπ := Q.hπ₀; have hZ := S.Z_nonneg; have hβ := Q.β_nonneg
  have hαi := Q.one_add_inv_pos; have hV : 0 ≤ Consts.V (K := K) Q := by unfold Consts.V; positivity
  have := S.hδΔ
  calc _ ≤ Q.c₄ * Fintype.card K * Q.ν * Fintype.card ((ι ⊕ κ) × K) * (Q.μ⁻¹ * S.δΔ * Q.μ⁻¹) :=
        fo_nabla4 Q.hμ S.hG S.hδΔ S.hDΔ Q.hc₄ S.hF Q.ν_nonneg S.N_op S.N_symm
    _ ≤ _ := shape2 (by unfold K17; positivity) S.hδΔ S.Z_one 0 (by norm_num)
        (by rw [Q.d_eq, Q.ν_eq]; unfold K17; fsr)

theorem f18_le : |calT S.T S.G S.N S.AΔ| ≤ K18 K Q * S.Z ^ 2 * S.δΔ := by
  have hμ := Q.hμ; have hs := Q.s_pos; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hφ₂ := Q.hφ₂
  have hc₃ := Q.hc₃; have hc₄ := Q.hc₄; have hπ := Q.hπ₀; have hZ := S.Z_nonneg; have hβ := Q.β_nonneg
  have hαi := Q.one_add_inv_pos; have hV : 0 ≤ Consts.V (K := K) Q := by unfold Consts.V; positivity
  have := S.hδΔ
  calc _ ≤ Fintype.card K * Q.c₃ ^ 2 * Q.ν * Q.μ⁻¹ * Fintype.card ((ι ⊕ κ) × K) *
          (Q.μ⁻¹ * S.δΔ * Q.μ⁻¹) :=
        fo_calT Q.hμ S.hG S.hGs S.hδΔ S.hDΔ Q.hc₃ S.hT Q.ν_nonneg S.N_op S.N_symm
    _ ≤ _ := shape2 (by unfold K18; positivity) S.hδΔ S.Z_one 0 (by norm_num)
        (by rw [Q.d_eq, Q.ν_eq]; unfold K18; fsr)


/-! ### Step 2: expectations -/

include Q in
lemma Ks_nonneg : 0 ≤ K1 K Q ∧
    0 ≤ K2 K Q ∧
    0 ≤ K3 K Q ∧
    0 ≤ K4 K Q ∧
    0 ≤ K5 K Q ∧
    0 ≤ K6 K Q ∧
    0 ≤ K7 K Q ∧
    0 ≤ K8 K Q ∧
    0 ≤ K9 K Q ∧
    0 ≤ K10 K Q ∧
    0 ≤ K11 Q ∧
    0 ≤ K12 K Q ∧
    0 ≤ K13 K Q ∧
    0 ≤ K14 K Q ∧
    0 ≤ K15 K Q ∧
    0 ≤ K16 K Q ∧
    0 ≤ K17 K Q ∧
    0 ≤ K18 K Q := by
  have hμ := Q.hμ; have hα := Q.hα; have hφ₁ := Q.hφ₁; have hφ₂ := Q.hφ₂
  have hc₃ := Q.hc₃; have hc₄ := Q.hc₄; have hπ := Q.hπ₀; have hβ := Q.β_nonneg
  have hαi := Q.one_add_inv_pos
  unfold K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11 K12 K13 K14 K15 K16 K17 K18 Consts.V
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Generic step for the crossing terms. -/
lemma E_cross {t Z : Ω → ℝ} {K' s M : ℝ} (hK : 0 ≤ K') (hs : 0 < s) (ht0 : ∀ ω, 0 ≤ t ω)
    (ht : ∀ ω, t ω ≤ K' * Z ω ^ 3 / s) (hZ : Integrable (fun ω => Z ω ^ 3) P)
    (hM : ∫ ω, Z ω ^ 3 ∂P ≤ M) : ∫ ω, t ω ∂P ≤ K' * M / s := by
  calc ∫ ω, t ω ∂P ≤ ∫ ω, K' * Z ω ^ 3 / s ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall ht0) ((hZ.const_mul K').div_const s)
          (Filter.Eventually.of_forall ht)
    _ = K' * (∫ ω, Z ω ^ 3 ∂P) / s := by rw [integral_div, integral_const_mul]
    _ ≤ K' * M / s := by gcongr

/-- Generic step for the first-order terms (Cauchy–Schwarz). -/
lemma E_fo {t Z δ : Ω → ℝ} {K' : ℝ} (hK : 0 ≤ K') (hZ0 : ∀ ω, 0 ≤ Z ω) (hδ0 : ∀ ω, 0 ≤ δ ω)
    (ht0 : ∀ ω, 0 ≤ t ω) (ht : ∀ ω, t ω ≤ K' * Z ω ^ 2 * δ ω)
    (hZ : MemLp (fun ω => Z ω ^ 2) 2 P) (hδ : MemLp δ 2 P) :
    ∫ ω, t ω ∂P ≤ K' * (Real.sqrt (∫ ω, Z ω ^ 4 ∂P) * Real.sqrt (∫ ω, δ ω ^ 2 ∂P)) := by
  have hint : Integrable (fun ω => Z ω ^ 2 * δ ω) P := hZ.integrable_mul hδ
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun ω => pow_nonneg (hZ0 ω) 2) (Filter.Eventually.of_forall hδ0)
    (by simpa using hZ) (by simpa using hδ)
  have e : ∀ ω, (Z ω ^ 2) ^ 2 = Z ω ^ 4 := fun ω => by ring
  simp only [Real.rpow_two, e] at hH
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
  calc ∫ ω, t ω ∂P ≤ ∫ ω, K' * (Z ω ^ 2 * δ ω) ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall ht0) (hint.const_mul K')
          (Filter.Eventually.of_forall fun ω => (ht ω).trans_eq (by ring))
    _ = K' * ∫ ω, Z ω ^ 2 * δ ω ∂P := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hH hK

/-- **`lem:crossing`**. For a random frozen-path realisation `S` with `E[Z³] ≤ M₃`
(`Z = 1 + ‖x‖/√n`, `lem:apriori`), each of the ten crossing terms has expectation
`≤ K_t M₃ / √n`, where `K_t` depends only on `(μ, c₃, c₄, k, α, π₀, φ₁, φ₂)`. -/
theorem lem_crossing (S : Ω → Frozen Q K) {M₃ : ℝ}
    (hZ : Integrable (fun ω => (S ω).Z ^ 3) P) (hM : ∫ ω, (S ω).Z ^ 3 ∂P ≤ M₃) :
    ∫ ω, |(S ω).u ⬝ᵥ (Somat (Fintype.card κ) (S ω).Gc *ᵥ (S ω).x)| ∂P ≤ K1 K Q * M₃ / Q.s ∧
    ∫ ω, |trace ((S ω).M * (S ω).AR)| ∂P ≤ K2 K Q * M₃ / Q.s ∧
    ∫ ω, |nabla3 (S ω).T (S ω).u (S ω).AR| ∂P ≤ K3 K Q * M₃ / Q.s ∧
    ∫ ω, |trace ((S ω).N * Somat (Fintype.card κ) (S ω).Gc)| ∂P ≤ K4 K Q * M₃ / Q.s ∧
    ∫ ω, |(S ω).v ⬝ᵥ (Somat (Fintype.card κ) (S ω).Gc *ᵥ (S ω).x)| ∂P ≤ K5 K Q * M₃ / Q.s ∧
    ∫ ω, |nabla3 (S ω).T (S ω).v (S ω).AR| ∂P ≤ K6 K Q * M₃ / Q.s ∧
    ∫ ω, |nabla4 (S ω).F (S ω).N (S ω).AR| ∂P ≤ K7 K Q * M₃ / Q.s ∧
    ∫ ω, |calT (S ω).T (S ω).G (S ω).N (S ω).AR| ∂P ≤ K8 K Q * M₃ / Q.s ∧
    ∫ ω, |C1 (Fintype.card κ) (S ω).T (S ω).G (S ω).Nc (S ω).xc| ∂P ≤ K9 K Q * M₃ / Q.s ∧
    ∫ ω, |trace ((S ω).G * Rmat (Fintype.card κ) (S ω).x)| / Fintype.card ι ∂P ≤ K10 K Q * M₃ / Q.s := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18⟩ := Ks_nonneg (K := K) (Q := Q)
  exact ⟨E_cross k1 Q.s_pos (fun ω => abs_nonneg _) (fun ω => (S ω).t1_le) hZ hM,
    E_cross k2 Q.s_pos (fun ω => abs_nonneg _) (fun ω => (S ω).t2_le) hZ hM,
    E_cross k3 Q.s_pos (fun ω => abs_nonneg _) (fun ω => (S ω).t3_le) hZ hM,
    E_cross k4 Q.s_pos (fun ω => abs_nonneg _) (fun ω => (S ω).t4_le) hZ hM,
    E_cross k5 Q.s_pos (fun ω => abs_nonneg _) (fun ω => (S ω).t5_le) hZ hM,
    E_cross k6 Q.s_pos (fun ω => abs_nonneg _) (fun ω => (S ω).t6_le) hZ hM,
    E_cross k7 Q.s_pos (fun ω => abs_nonneg _) (fun ω => (S ω).t7_le) hZ hM,
    E_cross k8 Q.s_pos (fun ω => abs_nonneg _) (fun ω => (S ω).t8_le) hZ hM,
    E_cross k9 Q.s_pos (fun ω => abs_nonneg _) (fun ω => (S ω).t9_le) hZ hM,
    E_cross k10 Q.s_pos (fun ω => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (fun ω => (S ω).t10_le) hZ hM⟩

/-- **`lem:crossing`, the rates of its last sentence.** Under the paper's `‖∇²Φ‖ ≤ φ₂/n` (`eq:Phiass`), the first,
second, fourth, fifth, seventh and eighth crossing terms, and `|tr(H⁻¹𝓡)|/n`, have expectation `≤ K_t E[Z³]/n`.
(The third, sixth and ninth are `≤ K_t E[Z³]/√n` by `lem_crossing`.) The constants `K1`–`K10` carry at most
`k²` (`k^{3/2}` for `K9`), within the paper's `k³` and `k^{5/2}`. -/
theorem lem_crossing_rate (S : Ω → Frozen Q K) {M₃ : ℝ}
    (hZ : Integrable (fun ω => (S ω).Z ^ 3) P) (hM : ∫ ω, (S ω).Z ^ 3 ∂P ≤ M₃)
    (hop : ∀ ω, OpLe (S ω).M (Q.φ₂ / Fintype.card ι)) :
    ∫ ω, |(S ω).u ⬝ᵥ (Somat (Fintype.card κ) (S ω).Gc *ᵥ (S ω).x)| ∂P ≤ K1 K Q * M₃ / Fintype.card ι ∧
    ∫ ω, |trace ((S ω).M * (S ω).AR)| ∂P ≤ K2 K Q * M₃ / Fintype.card ι ∧
    ∫ ω, |trace ((S ω).N * Somat (Fintype.card κ) (S ω).Gc)| ∂P ≤ K4 K Q * M₃ / Fintype.card ι ∧
    ∫ ω, |(S ω).v ⬝ᵥ (Somat (Fintype.card κ) (S ω).Gc *ᵥ (S ω).x)| ∂P ≤ K5 K Q * M₃ / Fintype.card ι ∧
    ∫ ω, |nabla4 (S ω).F (S ω).N (S ω).AR| ∂P ≤ K7 K Q * M₃ / Fintype.card ι ∧
    ∫ ω, |calT (S ω).T (S ω).G (S ω).N (S ω).AR| ∂P ≤ K8 K Q * M₃ / Fintype.card ι ∧
    ∫ ω, |trace ((S ω).G * Rmat (Fintype.card κ) (S ω).x)| / Fintype.card ι ∂P ≤
      K10 K Q * M₃ / Fintype.card ι := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, -⟩ := Ks_nonneg (K := K) (Q := Q)
  have hs2 : 0 < Q.s ^ 2 := pow_pos Q.s_pos 2
  rw [← Q.s_sq]
  exact ⟨E_cross k1 hs2 (fun ω => abs_nonneg _) (fun ω => (S ω).t1_le') hZ hM,
    E_cross k2 hs2 (fun ω => abs_nonneg _) (fun ω => (S ω).t2_le' (hop ω)) hZ hM,
    E_cross k4 hs2 (fun ω => abs_nonneg _) (fun ω => (S ω).t4_le') hZ hM,
    E_cross k5 hs2 (fun ω => abs_nonneg _) (fun ω => (S ω).t5_le') hZ hM,
    E_cross k7 hs2 (fun ω => abs_nonneg _) (fun ω => (S ω).t7_le') hZ hM,
    E_cross k8 hs2 (fun ω => abs_nonneg _) (fun ω => (S ω).t8_le') hZ hM,
    E_cross k10 hs2 (fun ω => div_nonneg (abs_nonneg _) hs2.le)
      (fun ω => by have h := (S ω).t10_le'; rwa [← Q.s_sq] at h) hZ hM⟩

/-- **`lem:firstorder`**. Each of the eight first-order terms has expectation
`≤ K_t (E Z⁴)^{1/2} (E δ²)^{1/2}`, where `δ = δ_χ` (a bound on `‖D_χ‖`, e.g. `(1+α)‖δχ‖`) or
`δ = δ_Δ` (a bound on `‖D_Δ‖`). Summing gives `C 𝓔(s)`. -/
theorem lem_firstorder (S : Ω → Frozen Q K)
    (hZ : MemLp (fun ω => (S ω).Z ^ 2) 2 P) (hχ : MemLp (fun ω => (S ω).δχ) 2 P)
    (hΔ : MemLp (fun ω => (S ω).δΔ) 2 P) :
    ∫ ω, |(S ω).u ⬝ᵥ ((S ω).Dχ *ᵥ (S ω).x)| ∂P ≤ K11 Q * (Real.sqrt (∫ ω, (S ω).Z ^ 4 ∂P) * Real.sqrt (∫ ω, (S ω).δχ ^ 2 ∂P)) ∧
    ∫ ω, |trace ((S ω).M * (S ω).AΔ)| ∂P ≤ K12 K Q * (Real.sqrt (∫ ω, (S ω).Z ^ 4 ∂P) * Real.sqrt (∫ ω, (S ω).δΔ ^ 2 ∂P)) ∧
    ∫ ω, |nabla3 (S ω).T (S ω).u (S ω).AΔ| ∂P ≤ K13 K Q * (Real.sqrt (∫ ω, (S ω).Z ^ 4 ∂P) * Real.sqrt (∫ ω, (S ω).δΔ ^ 2 ∂P)) ∧
    ∫ ω, |trace ((S ω).N * (S ω).Dχ)| ∂P ≤ K14 K Q * (Real.sqrt (∫ ω, (S ω).Z ^ 4 ∂P) * Real.sqrt (∫ ω, (S ω).δχ ^ 2 ∂P)) ∧
    ∫ ω, |(S ω).v ⬝ᵥ ((S ω).Dχ *ᵥ (S ω).x)| ∂P ≤ K15 K Q * (Real.sqrt (∫ ω, (S ω).Z ^ 4 ∂P) * Real.sqrt (∫ ω, (S ω).δχ ^ 2 ∂P)) ∧
    ∫ ω, |nabla3 (S ω).T (S ω).v (S ω).AΔ| ∂P ≤ K16 K Q * (Real.sqrt (∫ ω, (S ω).Z ^ 4 ∂P) * Real.sqrt (∫ ω, (S ω).δΔ ^ 2 ∂P)) ∧
    ∫ ω, |nabla4 (S ω).F (S ω).N (S ω).AΔ| ∂P ≤ K17 K Q * (Real.sqrt (∫ ω, (S ω).Z ^ 4 ∂P) * Real.sqrt (∫ ω, (S ω).δΔ ^ 2 ∂P)) ∧
    ∫ ω, |calT (S ω).T (S ω).G (S ω).N (S ω).AΔ| ∂P ≤ K18 K Q * (Real.sqrt (∫ ω, (S ω).Z ^ 4 ∂P) * Real.sqrt (∫ ω, (S ω).δΔ ^ 2 ∂P)) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18⟩ := Ks_nonneg (K := K) (Q := Q)
  exact ⟨E_fo k11 (fun ω => (S ω).Z_nonneg) (fun ω => (S ω).hδχ) (fun ω => abs_nonneg _) (fun ω => (S ω).f11_le) hZ hχ,
    E_fo k12 (fun ω => (S ω).Z_nonneg) (fun ω => (S ω).hδΔ) (fun ω => abs_nonneg _) (fun ω => (S ω).f12_le) hZ hΔ,
    E_fo k13 (fun ω => (S ω).Z_nonneg) (fun ω => (S ω).hδΔ) (fun ω => abs_nonneg _) (fun ω => (S ω).f13_le) hZ hΔ,
    E_fo k14 (fun ω => (S ω).Z_nonneg) (fun ω => (S ω).hδχ) (fun ω => abs_nonneg _) (fun ω => (S ω).f14_le) hZ hχ,
    E_fo k15 (fun ω => (S ω).Z_nonneg) (fun ω => (S ω).hδχ) (fun ω => abs_nonneg _) (fun ω => (S ω).f15_le) hZ hχ,
    E_fo k16 (fun ω => (S ω).Z_nonneg) (fun ω => (S ω).hδΔ) (fun ω => abs_nonneg _) (fun ω => (S ω).f16_le) hZ hΔ,
    E_fo k17 (fun ω => (S ω).Z_nonneg) (fun ω => (S ω).hδΔ) (fun ω => abs_nonneg _) (fun ω => (S ω).f17_le) hZ hΔ,
    E_fo k18 (fun ω => (S ω).Z_nonneg) (fun ω => (S ω).hδΔ) (fun ω => abs_nonneg _) (fun ω => (S ω).f18_le) hZ hΔ⟩

end Expectation
end Frozen

end FrozenCGMT.Est
