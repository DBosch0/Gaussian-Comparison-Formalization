/-
Paper I: the finite-dimensional trace algebra behind `def:fp`, `prop:V` and `prop:fp-exist`.

* `cstar_eq`: `c⋆ = ½[tr(χ⁰_R Q_L) + tr(χ⁰_L Q_R)] = -tr(S_L Q_L) - α⁻¹ tr(S_R Q_R)` (`def:fp`).
* `onsager_value`: with `S_L = -½ χ⁰_R`, `S_R = -(α/2) χ⁰_L` and `n = α p`,
  `-𝖲(x) = -tr(L S_L Lᵀ) - tr(R S_R Rᵀ) = (n/2)[tr(χ⁰_R Γ_L) + tr(χ⁰_L Γ_R)]` (proof of `prop:V`).
* `trace_mul_kron`: `tr(A (I_n ⊗ D)) = ∑_i tr(A_{ii} D) = n tr(χ(A) D)` (proof of `prop:V`).
* `value_identity_algebra`: the passage from the first to the second form of `prop:V`
  (expansion around `(χ⁰, Q)`).
* `trace_sym_swap`, `apriori_cancellation`: `tr(JQχ) = tr(JχQ)` for symmetric matrices, and the exact
  cancellation of the two a-priori identities in the proof of `prop:fp-exist`.
-/
import Mathlib

open Matrix

namespace FrozenCGMT

variable {k : Type*} [Fintype k]

/-- `def:fp`: the two expressions for `c⋆` agree. -/
theorem cstar_eq {α : ℝ} (hα : α ≠ 0) (χ0L χ0R QL QR : Matrix k k ℝ) :
    let SL := -(1/2 : ℝ) • χ0R
    let SR := -(α/2) • χ0L
    (1/2 : ℝ) * (trace (χ0R * QL) + trace (χ0L * QR)) =
      -trace (SL * QL) - α⁻¹ * trace (SR * QR) := by
  intro SL SR
  simp only [SL, SR, Matrix.smul_mul, trace_smul, smul_eq_mul]
  field_simp
  ring

/-- Proof of `prop:V`: the Onsager term at the fixed point. Here `Γ_L = n⁻¹ LᵀL`,
`Γ_R = p⁻¹ RᵀR` and `n = α p`. -/
theorem onsager_value {ι κ : Type*} [Fintype ι] [Fintype κ] {α n p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0)
    (hnp : n = α * p) (L : Matrix ι k ℝ) (R : Matrix κ k ℝ) (χ0L χ0R : Matrix k k ℝ) :
    let SL := -(1/2 : ℝ) • χ0R
    let SR := -(α/2) • χ0L
    let GamL := n⁻¹ • (Lᵀ * L)
    let GamR := p⁻¹ • (Rᵀ * R)
    (-(trace (L * SL * Lᵀ) + trace (R * SR * Rᵀ))) =
      n / 2 * (trace (χ0R * GamL) + trace (χ0L * GamR)) := by
  intro SL SR GamL GamR
  have h1 : ∀ S : Matrix k k ℝ, trace (L * S * Lᵀ) = trace (S * (Lᵀ * L)) := fun S => by
    rw [trace_mul_cycle, trace_mul_comm]
  have h2 : ∀ S : Matrix k k ℝ, trace (R * S * Rᵀ) = trace (S * (Rᵀ * R)) := fun S => by
    rw [trace_mul_cycle, trace_mul_comm]
  rw [h1, h2]
  simp only [SL, SR, GamL, GamR, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  subst hnp
  have hα : α ≠ 0 := left_ne_zero_of_mul hn
  field_simp
  ring

/-- Proof of `prop:V`: `tr(A (I_n ⊗ D)) = ∑_i tr(A_{ii} D)`, where `A_{ii}` is the `i`-th diagonal
`k × k` block. Dividing by `n` this is `n tr(χ(A) D)`. -/
theorem trace_mul_kron {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (ι × k) (ι × k) ℝ) (D : Matrix k k ℝ) :
    trace (A * kroneckerMap (· * ·) (1 : Matrix ι ι ℝ) D) =
      ∑ i, trace (Matrix.of (fun a b => A (i, a) (i, b)) * D) := by
  simp only [trace, diag_apply, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- `prop:V`, from the first to the second form. With `t = tr(H⁻¹ 𝓡)`, the first form
`-½ tr(H⁻¹(W - G(Q))) - 𝖲 = -½(n[tr(χ_L Δ_R) + tr(χ_R Δ_L)] + t) + (n/2)[tr(χ⁰_R Γ_L) + tr(χ⁰_L Γ_R)]`
equals `n c⋆ - (n/2)[tr(δχ_L Δ_R) + tr(δχ_R Δ_L)] - t/2`. -/
theorem value_identity_algebra (n t : ℝ) (χL χR χ0L χ0R GamL GamR QL QR : Matrix k k ℝ) :
    let cstar := (1/2 : ℝ) * (trace (χ0R * QL) + trace (χ0L * QR))
    (-(1/2 : ℝ) * (n * (trace (χL * (GamR - QR)) + trace (χR * (GamL - QL))) + t)
        + n / 2 * (trace (χ0R * GamL) + trace (χ0L * GamR))) =
      n * cstar - n / 2 * (trace ((χL - χ0L) * (GamR - QR)) + trace ((χR - χ0R) * (GamL - QL))) - t / 2 := by
  intro cstar
  simp only [cstar, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
  ring

/-- `tr(J Q χ) = tr(J χ Q)` for symmetric `J`, `Q`, `χ`. -/
theorem trace_sym_swap (J Q χ : Matrix k k ℝ) (hJ : Jᵀ = J) (hQ : Qᵀ = Q) (hχ : χᵀ = χ) :
    trace (J * Q * χ) = trace (J * χ * Q) := by
  rw [← trace_transpose (J * Q * χ), transpose_mul, transpose_mul, hJ, hQ, hχ,
    ← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Proof of `prop:fp-exist`: the two a-priori identities cancel exactly,
`τ[tr(J Q_R χ_L) + tr(J χ_R Q_L)] + α⁻¹ · (-τα)[tr(J Q_L χ_R) + tr(J χ_L Q_R)] = 0`. -/
theorem apriori_cancellation {α τ : ℝ} (hα : α ≠ 0) (J QL QR χL χR : Matrix k k ℝ)
    (hJ : Jᵀ = J) (hQL : QLᵀ = QL) (hQR : QRᵀ = QR) (hχL : χLᵀ = χL) (hχR : χRᵀ = χR) :
    τ * (trace (J * QR * χL) + trace (J * χR * QL)) +
      α⁻¹ * (-(τ * α) * (trace (J * QL * χR) + trace (J * χL * QR))) = 0 := by
  rw [trace_sym_swap J QR χL hJ hQR hχL, trace_sym_swap J QL χR hJ hQL hχR]
  field_simp
  ring

end FrozenCGMT
