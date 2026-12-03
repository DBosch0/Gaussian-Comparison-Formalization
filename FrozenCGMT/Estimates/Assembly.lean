/-
The right-hand sides of `prop:O1` and `prop:O2` after `eq:decomp`, for one frozen-path realisation
`S : Frozen Q K`, and their expectation bounds (`sec:est-summary` of Paper I).

With `Δ𝒮 = D_χ + 𝒮_o[H⁻¹]` and `Ξ - Ξ_Q = A_Δ + A_𝓡`:

* `rhs1 = uᵀΔ𝒮x + ½ tr(∇²Φ (Ξ-Ξ_Q)) - ½ ∇³f[u, Ξ-Ξ_Q]`,
* `rhs2 = tr(NΔ𝒮) - vᵀΔ𝒮x + ½∇³f[v,Ξ-Ξ_Q] - ½∇⁴f[Ξ-Ξ_Q,N] + 𝒯(Ξ-Ξ_Q) - 2C₁`.

Each is a sum of crossing terms (`t1`-`t9`) and first-order terms (`f11`-`f18`), so pointwise
`|rhs| ≤ A Z³/√n + B Z² δ_χ + C Z² δ_Δ` (`rhs1_le`, `rhs2_le`), and in expectation
`E|rhs| ≤ A M₃/√n + (E Z⁴)^{1/2} (B (E δ_χ²)^{1/2} + C (E δ_Δ²)^{1/2})` (`E_rhs1_le`, `E_rhs2_le`).
-/
import FrozenCGMT.Estimates.Decomp

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix Finset MeasureTheory

namespace FrozenCGMT.Est

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

namespace Frozen

variable {Q : Consts ι κ} (S : Frozen Q K)

/-- `Δ𝒮 = D_χ + 𝒮_o[H⁻¹]`. -/
noncomputable def dS : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ := S.Dχ + Somat (Fintype.card κ) S.Gc
/-- `Ξ - Ξ_Q = A_Δ + A_𝓡`. -/
noncomputable def dΞ : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ := S.AΔ + S.AR

/-- The right-hand side of `prop:O1`. -/
noncomputable def rhs1 : ℝ :=
  S.u ⬝ᵥ (S.dS *ᵥ S.x) + trace (S.M * S.dΞ) / 2 - nabla3 S.T S.u S.dΞ / 2

/-- The right-hand side of `prop:O2`. -/
noncomputable def rhs2 : ℝ :=
  trace (S.N * S.dS) - S.v ⬝ᵥ (S.dS *ᵥ S.x) + nabla3 S.T S.v S.dΞ / 2 - nabla4 S.F S.N S.dΞ / 2 +
    calT S.T S.G S.N S.dΞ - 2 * C1 (Fintype.card κ) S.T S.G S.Nc S.xc

/-- `rhs1` split into crossing and first-order terms. -/
lemma rhs1_split : S.rhs1 =
    (S.u ⬝ᵥ (Somat (Fintype.card κ) S.Gc *ᵥ S.x) + trace (S.M * S.AR) / 2 - nabla3 S.T S.u S.AR / 2) +
    (S.u ⬝ᵥ (S.Dχ *ᵥ S.x) + trace (S.M * S.AΔ) / 2 - nabla3 S.T S.u S.AΔ / 2) := by
  simp only [rhs1, dS, dΞ, add_mulVec, dotProduct_add, Matrix.mul_add, trace_add, map_add]
  ring

/-- `rhs2` split into crossing and first-order terms. -/
lemma rhs2_split : S.rhs2 =
    (trace (S.N * Somat (Fintype.card κ) S.Gc) - S.v ⬝ᵥ (Somat (Fintype.card κ) S.Gc *ᵥ S.x) +
      nabla3 S.T S.v S.AR / 2 - nabla4 S.F S.N S.AR / 2 + calT S.T S.G S.N S.AR -
      2 * C1 (Fintype.card κ) S.T S.G S.Nc S.xc) +
    (trace (S.N * S.Dχ) - S.v ⬝ᵥ (S.Dχ *ᵥ S.x) + nabla3 S.T S.v S.AΔ / 2 - nabla4 S.F S.N S.AΔ / 2 +
      calT S.T S.G S.N S.AΔ) := by
  simp only [rhs2, dS, dΞ, add_mulVec, dotProduct_add, Matrix.mul_add, trace_add, map_add]
  ring

/-- Crossing constant of `prop:O1`. -/
noncomputable def A1 : ℝ := K1 K Q + K2 K Q / 2 + K3 K Q / 2
/-- First-order constants of `prop:O1`. -/
noncomputable def B1 : ℝ := K11 Q
noncomputable def C1' : ℝ := K12 K Q / 2 + K13 K Q / 2
/-- Crossing constant of `prop:O2`. -/
noncomputable def A2 : ℝ := K4 K Q + K5 K Q + K6 K Q / 2 + K7 K Q / 2 + K8 K Q + 2 * K9 K Q
/-- First-order constants of `prop:O2`. -/
noncomputable def B2 : ℝ := K14 K Q + K15 K Q
noncomputable def C2 : ℝ := K16 K Q / 2 + K17 K Q / 2 + K18 K Q

lemma consts_nonneg : 0 ≤ A1 (K := K) (Q := Q) ∧ 0 ≤ B1 (Q := Q) ∧ 0 ≤ C1' (K := K) (Q := Q) ∧
    0 ≤ A2 (K := K) (Q := Q) ∧ 0 ≤ B2 (K := K) (Q := Q) ∧ 0 ≤ C2 (K := K) (Q := Q) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18⟩ :=
    Ks_nonneg (K := K) (Q := Q)
  unfold A1 B1 C1' A2 B2 C2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity

/-- **Pointwise bound for `prop:O1`.** -/
theorem rhs1_le : |S.rhs1| ≤ A1 (K := K) (Q := Q) * S.Z ^ 3 / Q.s + B1 (Q := Q) * S.Z ^ 2 * S.δχ +
    C1' (K := K) (Q := Q) * S.Z ^ 2 * S.δΔ := by
  rw [rhs1_split]
  have h1 := S.t1_le; have h2 := S.t2_le; have h3 := S.t3_le
  have h11 := S.f11_le; have h12 := S.f12_le; have h13 := S.f13_le
  unfold A1 B1 C1'
  calc _ ≤ |S.u ⬝ᵥ (Somat (Fintype.card κ) S.Gc *ᵥ S.x)| + |trace (S.M * S.AR)| / 2 +
        |nabla3 S.T S.u S.AR| / 2 + (|S.u ⬝ᵥ (S.Dχ *ᵥ S.x)| + |trace (S.M * S.AΔ)| / 2 +
        |nabla3 S.T S.u S.AΔ| / 2) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
        refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_) <;>
        rw [abs_div, abs_two]
    _ ≤ _ := by
        have : K2 K Q * S.Z ^ 3 / Q.s / 2 + K3 K Q * S.Z ^ 3 / Q.s / 2 + K1 K Q * S.Z ^ 3 / Q.s =
          (K1 K Q + K2 K Q / 2 + K3 K Q / 2) * S.Z ^ 3 / Q.s := by ring
        nlinarith

/-- **Pointwise bound for `prop:O2`.** -/
theorem rhs2_le : |S.rhs2| ≤ A2 (K := K) (Q := Q) * S.Z ^ 3 / Q.s + B2 (K := K) (Q := Q) * S.Z ^ 2 * S.δχ +
    C2 (K := K) (Q := Q) * S.Z ^ 2 * S.δΔ := by
  rw [rhs2_split]
  have h4 := S.t4_le; have h5 := S.t5_le; have h6 := S.t6_le; have h7 := S.t7_le
  have h8 := S.t8_le; have h9 := S.t9_le
  have h14 := S.f14_le; have h15 := S.f15_le; have h16 := S.f16_le; have h17 := S.f17_le
  have h18 := S.f18_le
  unfold A2 B2 C2
  have e : ∀ a b c d e f g h i j k : ℝ,
      |a - b + c / 2 - d / 2 + e - 2 * f + (g - h + i / 2 - j / 2 + k)| ≤
        |a| + |b| + |c| / 2 + |d| / 2 + |e| + 2 * |f| + (|g| + |h| + |i| / 2 + |j| / 2 + |k|) := by
    intro a b c d e f g h i j k
    have := abs_add_le (a - b + c / 2 - d / 2 + e - 2 * f) (g - h + i / 2 - j / 2 + k)
    have h1 : |a - b + c / 2 - d / 2 + e - 2 * f| ≤ |a| + |b| + |c| / 2 + |d| / 2 + |e| + 2 * |f| := by
      have := abs_sub (a - b + c / 2 - d / 2 + e) (2 * f)
      have := abs_add_le (a - b + c / 2 - d / 2) e
      have := abs_sub (a - b + c / 2) (d / 2)
      have := abs_add_le (a - b) (c / 2)
      have := abs_sub a b
      simp only [abs_mul, abs_div, abs_two] at *
      linarith
    have h2 : |g - h + i / 2 - j / 2 + k| ≤ |g| + |h| + |i| / 2 + |j| / 2 + |k| := by
      have := abs_add_le (g - h + i / 2 - j / 2) k
      have := abs_sub (g - h + i / 2) (j / 2)
      have := abs_add_le (g - h) (i / 2)
      have := abs_sub g h
      simp only [abs_div, abs_two] at *
      linarith
    linarith
  refine (e _ _ _ _ _ _ _ _ _ _ _).trans ?_
  have hs := Q.s_pos
  have : (K4 K Q + K5 K Q + K6 K Q / 2 + K7 K Q / 2 + K8 K Q + 2 * K9 K Q) * S.Z ^ 3 / Q.s =
      K4 K Q * S.Z ^ 3 / Q.s + K5 K Q * S.Z ^ 3 / Q.s + K6 K Q * S.Z ^ 3 / Q.s / 2 +
        K7 K Q * S.Z ^ 3 / Q.s / 2 + K8 K Q * S.Z ^ 3 / Q.s + 2 * (K9 K Q * S.Z ^ 3 / Q.s) := by ring
  rw [this]
  nlinarith

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Generic expectation step: `|t| ≤ A Z³/s + B Z² δ + C Z² δ'`. -/
lemma E_mix {t Z δ δ' : Ω → ℝ} {A B C s M₃ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hs : 0 < s)
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hδ0 : ∀ ω, 0 ≤ δ ω) (hδ0' : ∀ ω, 0 ≤ δ' ω)
    (ht : ∀ ω, |t ω| ≤ A * Z ω ^ 3 / s + B * Z ω ^ 2 * δ ω + C * Z ω ^ 2 * δ' ω)
    (hZ3 : Integrable (fun ω => Z ω ^ 3) P) (hM : ∫ ω, Z ω ^ 3 ∂P ≤ M₃)
    (hZ : MemLp (fun ω => Z ω ^ 2) 2 P) (hδ : MemLp δ 2 P) (hδ' : MemLp δ' 2 P) :
    ∫ ω, |t ω| ∂P ≤ A * M₃ / s + (B * (Real.sqrt (∫ ω, Z ω ^ 4 ∂P) * Real.sqrt (∫ ω, δ ω ^ 2 ∂P)) +
      C * (Real.sqrt (∫ ω, Z ω ^ 4 ∂P) * Real.sqrt (∫ ω, δ' ω ^ 2 ∂P))) := by
  have i1 : Integrable (fun ω => A * Z ω ^ 3 / s) P := (hZ3.const_mul A).div_const s
  have i2 : Integrable (fun ω => B * Z ω ^ 2 * δ ω) P := by
    have := (hZ.integrable_mul hδ).const_mul B
    simpa [mul_assoc] using this
  have i3 : Integrable (fun ω => C * Z ω ^ 2 * δ' ω) P := by
    have := (hZ.integrable_mul hδ').const_mul C
    simpa [mul_assoc] using this
  have e1 := E_cross (P := P) (t := fun ω => A * Z ω ^ 3 / s) hA hs
    (fun ω => by have := hZ0 ω; positivity) (fun ω => le_rfl) hZ3 hM
  have e2 := E_fo (P := P) (t := fun ω => B * Z ω ^ 2 * δ ω) hB hZ0 hδ0
    (fun ω => by have := hZ0 ω; have := hδ0 ω; positivity) (fun ω => le_rfl) hZ hδ
  have e3 := E_fo (P := P) (t := fun ω => C * Z ω ^ 2 * δ' ω) hC hZ0 hδ0'
    (fun ω => by have := hZ0 ω; have := hδ0' ω; positivity) (fun ω => le_rfl) hZ hδ'
  calc ∫ ω, |t ω| ∂P ≤ ∫ ω, (A * Z ω ^ 3 / s + B * Z ω ^ 2 * δ ω + C * Z ω ^ 2 * δ' ω) ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _)
          ((i1.add i2).add i3) (Filter.Eventually.of_forall ht)
    _ = ∫ ω, A * Z ω ^ 3 / s ∂P + ∫ ω, B * Z ω ^ 2 * δ ω ∂P + ∫ ω, C * Z ω ^ 2 * δ' ω ∂P := by
        have h1 := integral_add (i1.add i2) i3
        have h2 := integral_add i1 i2
        simp only [Pi.add_apply] at h1 h2
        rw [h1, h2]
    _ ≤ _ := by linarith

/-- **Expectation bound for `prop:O1`** (`lem:crossing` + `lem:firstorder`). -/
theorem E_rhs1_le (S : Ω → Frozen Q K) {M₃ : ℝ}
    (hZ3 : Integrable (fun ω => (S ω).Z ^ 3) P) (hM : ∫ ω, (S ω).Z ^ 3 ∂P ≤ M₃)
    (hZ : MemLp (fun ω => (S ω).Z ^ 2) 2 P) (hχ : MemLp (fun ω => (S ω).δχ) 2 P)
    (hΔ : MemLp (fun ω => (S ω).δΔ) 2 P) :
    ∫ ω, |(S ω).rhs1| ∂P ≤ A1 (K := K) (Q := Q) * M₃ / Q.s +
      (B1 (Q := Q) * (Real.sqrt (∫ ω, (S ω).Z ^ 4 ∂P) * Real.sqrt (∫ ω, (S ω).δχ ^ 2 ∂P)) +
       C1' (K := K) (Q := Q) * (Real.sqrt (∫ ω, (S ω).Z ^ 4 ∂P) * Real.sqrt (∫ ω, (S ω).δΔ ^ 2 ∂P))) := by
  obtain ⟨a1, b1, c1, -, -, -⟩ := consts_nonneg (K := K) (Q := Q)
  exact E_mix a1 b1 c1 Q.s_pos (fun ω => (S ω).Z_nonneg) (fun ω => (S ω).hδχ) (fun ω => (S ω).hδΔ)
    (fun ω => (S ω).rhs1_le) hZ3 hM hZ hχ hΔ

/-- **Expectation bound for `prop:O2`** (`lem:crossing` + `lem:firstorder`). -/
theorem E_rhs2_le (S : Ω → Frozen Q K) {M₃ : ℝ}
    (hZ3 : Integrable (fun ω => (S ω).Z ^ 3) P) (hM : ∫ ω, (S ω).Z ^ 3 ∂P ≤ M₃)
    (hZ : MemLp (fun ω => (S ω).Z ^ 2) 2 P) (hχ : MemLp (fun ω => (S ω).δχ) 2 P)
    (hΔ : MemLp (fun ω => (S ω).δΔ) 2 P) :
    ∫ ω, |(S ω).rhs2| ∂P ≤ A2 (K := K) (Q := Q) * M₃ / Q.s +
      (B2 (K := K) (Q := Q) * (Real.sqrt (∫ ω, (S ω).Z ^ 4 ∂P) * Real.sqrt (∫ ω, (S ω).δχ ^ 2 ∂P)) +
       C2 (K := K) (Q := Q) * (Real.sqrt (∫ ω, (S ω).Z ^ 4 ∂P) * Real.sqrt (∫ ω, (S ω).δΔ ^ 2 ∂P))) := by
  obtain ⟨-, -, -, a2, b2, c2⟩ := consts_nonneg (K := K) (Q := Q)
  exact E_mix a2 b2 c2 Q.s_pos (fun ω => (S ω).Z_nonneg) (fun ω => (S ω).hδχ) (fun ω => (S ω).hδΔ)
    (fun ω => (S ω).rhs2_le) hZ3 hM hZ hχ hΔ

end Expectation

end Frozen

end FrozenCGMT.Est
