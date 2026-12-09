/-
Paper II, `sec:orbit`: the rotation-orbit model (`k = 2`, `Q_L = Q_R = I`).

* `rot ψ = O_ψ`, `rot_T_mul` (`O_θᵀ O_φ = O_{φ−θ}`), `rot_mul_T`.
* The orbits lie on the shells (`orbit_onShell`) and their cross-Grams are rotations (`orbit_cg`).
* The bracket on the orbits: `orbit_piSym` (`Π_sym = 2(1 − cos Δθ)(1 − cos Δφ)`), `orbit_piSkew`
  (`Π_skew = 2 sin Δθ sin Δφ`), `orbit_bracket`.
* The field depends only on `φ − θ`: `orbit_field` (`tr(L_θᵀXR_φ) = tr(G O_{φ−θ})`, `G = L₀ᵀXR₀`), and
  `trace_mul_rot` (`tr(G O_ψ) = g₁ cos ψ + g₂ sin ψ`).
* `rem:rsb` (a), the skew kernel is not a covariance: `skewKernel_orbit` (`K = 2` at a pair of orbit points)
  and `skewKernel_not_psd`.
-/
import FrozenCGMT.Static.Shell

open Matrix Finset Real

set_option linter.unusedSectionVars false

noncomputable section

namespace FrozenCGMT.Static

/-- The rotation `O_ψ`. -/
def rot (ψ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos ψ, -sin ψ; sin ψ, cos ψ]

@[simp] lemma rot_00 (ψ : ℝ) : rot ψ 0 0 = cos ψ := rfl
@[simp] lemma rot_01 (ψ : ℝ) : rot ψ 0 1 = -sin ψ := rfl
@[simp] lemma rot_10 (ψ : ℝ) : rot ψ 1 0 = sin ψ := rfl
@[simp] lemma rot_11 (ψ : ℝ) : rot ψ 1 1 = cos ψ := rfl

lemma one2_00 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := rfl
lemma one2_11 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := rfl
lemma one2_01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simp [Matrix.one_apply]
lemma one2_10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by simp [Matrix.one_apply]

lemma rot_T_mul (θ φ : ℝ) : (rot θ)ᵀ * rot φ = rot (φ - θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, cos_sub, sin_sub] <;> ring

lemma rot_mul_T (θ φ : ℝ) : rot φ * (rot θ)ᵀ = rot (φ - θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, cos_sub, sin_sub] <;> ring

lemma rot_zero : rot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The orbits lie on the shells: `L_θᵀL_θ = O_θᵀ(nI)O_θ = nI`. -/
theorem orbit_onShell {n : ℝ} {L0 : Matrix ι (Fin 2) ℝ} (h : OnShell n 1 L0) (θ : ℝ) :
    OnShell n 1 (L0 * rot θ) := by
  unfold OnShell at *
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L0ᵀ, h, smul_mul_assoc, Matrix.one_mul,
    mul_smul_comm, rot_T_mul, sub_self, rot_zero]

/-- The cross-Gram of two orbit points is a rotation: `Γ¹² = O_{θ₂−θ₁}`. -/
theorem orbit_cg {n : ℝ} (hn : n ≠ 0) {L0 : Matrix ι (Fin 2) ℝ} (h : OnShell n 1 L0) (θ1 θ2 : ℝ) :
    cg n (L0 * rot θ1) (L0 * rot θ2) = rot (θ2 - θ1) := by
  unfold OnShell at h
  rw [cg, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L0ᵀ, h, smul_mul_assoc, Matrix.one_mul,
    mul_smul_comm, rot_T_mul, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- **`sec:orbit`**: `Π_sym = 2(1 − cos Δθ)(1 − cos Δφ)` on the orbits. -/
theorem orbit_piSym {n p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0) {L0 : Matrix ι (Fin 2) ℝ} {R0 : Matrix κ (Fin 2) ℝ}
    (hL : OnShell n 1 L0) (hR : OnShell p 1 R0) (θ1 θ2 φ1 φ2 : ℝ) :
    piSym n p 1 1 (L0 * rot θ1) (L0 * rot θ2) (R0 * rot φ1) (R0 * rot φ2) =
      2 * (1 - cos (θ2 - θ1)) * (1 - cos (φ2 - φ1)) := by
  rw [piSym, orbit_cg hn hL, orbit_cg hp hR]
  simp only [frob, symPart, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    transpose_apply, rot_00, rot_01, rot_10, rot_11, smul_eq_mul, one2_00, one2_11, one2_01, one2_10]
  ring

/-- **`sec:orbit`**: `Π_skew = 2 sin Δθ sin Δφ` on the orbits. -/
theorem orbit_piSkew {n p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0) {L0 : Matrix ι (Fin 2) ℝ} {R0 : Matrix κ (Fin 2) ℝ}
    (hL : OnShell n 1 L0) (hR : OnShell p 1 R0) (θ1 θ2 φ1 φ2 : ℝ) :
    piSkew n p (L0 * rot θ1) (L0 * rot θ2) (R0 * rot φ1) (R0 * rot φ2) =
      2 * sin (θ2 - θ1) * sin (φ2 - φ1) := by
  rw [piSkew, orbit_cg hn hL, orbit_cg hp hR]
  simp only [frob, skewPart, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    transpose_apply, rot_00, rot_01, rot_10, rot_11, smul_eq_mul, one2_00, one2_11, one2_01, one2_10]
  ring

/-- **`sec:orbit`**: `Π = Π_sym + Π_skew` on the orbits. -/
theorem orbit_bracket {n p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0) {L0 : Matrix ι (Fin 2) ℝ} {R0 : Matrix κ (Fin 2) ℝ}
    (hL : OnShell n 1 L0) (hR : OnShell p 1 R0) (θ1 θ2 φ1 φ2 : ℝ) :
    bracket n p 1 1 (L0 * rot θ1) (L0 * rot θ2) (R0 * rot φ1) (R0 * rot φ2) =
      2 * (1 - cos (θ2 - θ1)) * (1 - cos (φ2 - φ1)) + 2 * sin (θ2 - θ1) * sin (φ2 - φ1) := by
  rw [bracket_split n p transpose_one transpose_one, orbit_piSym hn hp hL hR, orbit_piSkew hn hp hL hR]

/-- **`sec:orbit`**: `tr(O_θᵀ G O_φ) = tr(G O_{φ−θ})`, so `tr(L_θᵀ X R_φ)` depends only on `φ − θ`. -/
theorem orbit_field (L0 : Matrix ι (Fin 2) ℝ) (X : Matrix ι κ ℝ) (R0 : Matrix κ (Fin 2) ℝ) (θ φ : ℝ) :
    trace ((L0 * rot θ)ᵀ * X * (R0 * rot φ)) = trace (L0ᵀ * X * R0 * rot (φ - θ)) := by
  rw [transpose_mul, ← rot_mul_T, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm (rot θ)ᵀ]
  simp only [Matrix.mul_assoc]

/-- **`sec:orbit`**: `z(ψ) = tr(G O_ψ) = g₁ cos ψ + g₂ sin ψ` with `g₁ = G₁₁ + G₂₂`, `g₂ = G₁₂ − G₂₁`. -/
theorem trace_mul_rot (G : Matrix (Fin 2) (Fin 2) ℝ) (ψ : ℝ) :
    trace (G * rot ψ) = (G 0 0 + G 1 1) * cos ψ + (G 0 1 - G 1 0) * sin ψ := by
  simp [trace, Matrix.mul_apply, Fin.sum_univ_two, rot]
  ring

/-- **`rem:rsb` (a)**: on the orbit model, the skew kernel takes the value `2` at the pair
`x = (L₀, R₀)`, `y = (L₀O_{π/2}, R₀O_{π/2})`. -/
theorem skewKernel_orbit {n p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0) {L0 : Matrix ι (Fin 2) ℝ} {R0 : Matrix κ (Fin 2) ℝ}
    (hL : OnShell n 1 L0) (hR : OnShell p 1 R0) :
    skewKernel n p (L0 * rot 0, R0 * rot 0) (L0 * rot (π / 2), R0 * rot (π / 2)) = 2 := by
  rw [skewKernel, orbit_piSkew hn hp hL hR]
  simp

/-- **`rem:rsb` (a)**: neither `K` nor `−K` is positive semi-definite on the product of the shells (whenever the
shells are non-empty, e.g. `n, p ≥ 2`): a positive semi-definite kernel with vanishing diagonal is zero. -/
theorem skewKernel_not_psd {n p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0) {L0 : Matrix ι (Fin 2) ℝ} {R0 : Matrix κ (Fin 2) ℝ}
    (hL : OnShell n 1 L0) (hR : OnShell p 1 R0) (σ : ℝ) (hσ : σ ≠ 0) :
    ¬ ∀ x y : Matrix ι (Fin 2) ℝ × Matrix κ (Fin 2) ℝ, OnShell n 1 x.1 → OnShell n 1 y.1 →
      ∀ s t : ℝ, 0 ≤ s * s * (σ * skewKernel n p x x) + s * t * (σ * skewKernel n p x y) +
        t * s * (σ * skewKernel n p y x) + t * t * (σ * skewKernel n p y y) := by
  intro hpsd
  set x := (L0 * rot 0, R0 * rot 0)
  set y := (L0 * rot (π / 2), R0 * rot (π / 2))
  have h0 := skewKernel_not_cov p hn transpose_one σ x y (orbit_onShell hL 0) (orbit_onShell hL _)
    (hpsd x y (orbit_onShell hL 0) (orbit_onShell hL _))
  rw [skewKernel_orbit hn hp hL hR] at h0
  exact hσ (by linarith)

end FrozenCGMT.Static

end
