/-
**Gaussian interpolation and Kahane's comparison inequality** (the analytic core of Gordon's inequality,
`lem:gedge`, `prop:Scrit`).

For `X = A g` and `Y = B h` with `g, h` independent standard Gaussians on `ℝ^{n+1}`, put
`Z_θ = sin θ · X + cos θ · Y`, so `Z_0 = Y` and `Z_{π/2} = X`. For `F ∈ C²` with `F`, `∂F`, `∂²F` of polynomial
growth, integration by parts in `g` and in `h` gives (`hasDerivAt_interp`)
  `d/dθ E F(Z_θ) = sin θ cos θ · E Σ_{a,b} (AAᵀ − BBᵀ)_{ab} ∂_a∂_b F(Z_θ)`.
Hence **Kahane's inequality** (`kahane`): if `Σ_{a,b} (AAᵀ − BBᵀ)_{ab} ∂_a∂_b F ≥ 0` everywhere, then
`E F(Y) ≤ E F(X)`.
-/
import FrozenCGMT.Gaussian.Correlated

open MeasureTheory ProbabilityTheory Real Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

variable {n m : ℕ}

local notation "Ed" => Fin (n + 1) → ℝ
local notation "Pr" => (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)
local notation "Em" => Fin m → ℝ

/-- The interpolation `Z_θ = sin θ · A g + cos θ · B h`. -/
noncomputable def interpZ (A B : Matrix (Fin m) (Fin (n + 1)) ℝ) (θ : ℝ) (p : Pr) : Em :=
  Real.sin θ • (A *ᵥ p.1) + Real.cos θ • (B *ᵥ p.2)

lemma continuous_interpZ (A B : Matrix (Fin m) (Fin (n + 1)) ℝ) (θ : ℝ) : Continuous (interpZ A B θ) := by
  unfold interpZ
  have h1 : Continuous fun p : Pr => A *ᵥ p.1 := (Lmat A).continuous.comp continuous_fst
  have h2 : Continuous fun p : Pr => B *ᵥ p.2 := (Lmat B).continuous.comp continuous_snd
  fun_prop

lemma norm_interpZ_le (A B : Matrix (Fin m) (Fin (n + 1)) ℝ) (θ : ℝ) (p : Pr) :
    ‖interpZ A B θ p‖ ≤ (‖Lmat A‖ + ‖Lmat B‖) * (1 + ‖p‖) := by
  unfold interpZ
  have hA : ‖A *ᵥ p.1‖ ≤ ‖Lmat A‖ * ‖p‖ := by
    rw [← Lmat_apply]
    exact ((Lmat A).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _))
  have hB : ‖B *ᵥ p.2‖ ≤ ‖Lmat B‖ * ‖p‖ := by
    rw [← Lmat_apply]
    exact ((Lmat B).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _))
  have hs : ‖Real.sin θ • (A *ᵥ p.1)‖ ≤ ‖A *ᵥ p.1‖ := by
    rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using abs_sin_le_one θ)
  have hc : ‖Real.cos θ • (B *ᵥ p.2)‖ ≤ ‖B *ᵥ p.2‖ := by
    rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using abs_cos_le_one θ)
  have := norm_add_le (Real.sin θ • (A *ᵥ p.1)) (Real.cos θ • (B *ᵥ p.2))
  nlinarith [norm_nonneg (Lmat A), norm_nonneg (Lmat B), norm_nonneg p]

lemma PolyGrowth.comp_interpZ {F : Em → ℝ} (hF : PolyGrowth F) (A B : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (θ : ℝ) : PolyGrowth (fun p : Pr => F (interpZ A B θ p)) :=
  hF.comp (norm_interpZ_le A B θ)

lemma hasDerivAt_interpZ (A B : Matrix (Fin m) (Fin (n + 1)) ℝ) (θ : ℝ) (p : Pr) :
    HasDerivAt (fun θ => interpZ A B θ p)
      (Real.cos θ • (A *ᵥ p.1) - Real.sin θ • (B *ᵥ p.2)) θ := by
  unfold interpZ
  have := ((Real.hasDerivAt_sin θ).smul_const (A *ᵥ p.1)).add
    ((Real.hasDerivAt_cos θ).smul_const (B *ᵥ p.2))
  convert this using 1
  rw [neg_smul, sub_eq_add_neg]

lemma interpZ_fst (A B : Matrix (Fin m) (Fin (n + 1)) ℝ) (θ : ℝ) (x y : Ed) (t : ℝ) (i : Fin (n + 1)) :
    interpZ A B θ (x + t • Pi.single i 1, y) =
      interpZ A B θ (x, y) + t • (Real.sin θ • (A *ᵥ Pi.single i 1)) := by
  simp only [interpZ, mulVec_add, mulVec_smul]; module

lemma interpZ_snd (A B : Matrix (Fin m) (Fin (n + 1)) ℝ) (θ : ℝ) (x y : Ed) (t : ℝ) (i : Fin (n + 1)) :
    interpZ A B θ (x, y + t • Pi.single i 1) =
      interpZ A B θ (x, y) + t • (Real.cos θ • (B *ᵥ Pi.single i 1)) := by
  simp only [interpZ, mulVec_add, mulVec_smul]; module

lemma integral_comp_snd {D : ℕ} (g : (Fin D → ℝ) → ℝ) :
    ∫ p, g p.2 ∂(gaussProd D) = ∫ x, g x ∂(gaussPi D) := by
  simp [gaussProd, integral_fun_snd]

/-- The contracted Hessian `Σ_{a,b} (AAᵀ − BBᵀ)_{ab} ∂_a∂_b F(z)`. -/
noncomputable def hessC (A B : Matrix (Fin m) (Fin (n + 1)) ℝ) (F : Em → ℝ) (z : Em) : ℝ :=
  ∑ a, ∑ b, ((A * Aᵀ) a b - (B * Bᵀ) a b) * pd (pd F a) b z

section Interp

variable {F : Em → ℝ} (hF : ContDiff ℝ 2 F) (h0 : PolyGrowth F)
  (h1 : ∀ a, PolyGrowth (pd F a)) (h2 : ∀ a b, PolyGrowth (pd (pd F a) b))
  (A B : Matrix (Fin m) (Fin (n + 1)) ℝ)

include hF h0 h1 h2 in
/-- **The Gaussian interpolation identity**:
`d/dθ E F(Z_θ) = sin θ cos θ · E Σ_{a,b} (AAᵀ − BBᵀ)_{ab} ∂_a∂_b F(Z_θ)`. -/
theorem hasDerivAt_interp (θ : ℝ) :
    HasDerivAt (fun θ => ∫ p, F (interpZ A B θ p) ∂(gaussProd (n + 1)))
      (Real.sin θ * Real.cos θ * ∫ p, hessC A B F (interpZ A B θ p) ∂(gaussProd (n + 1))) θ := by
  sorry

#check @hasDerivAt_interp
end Interp
end FrozenCGMT.Gauss
