/-
Paper II, `lem:skewdec` (exact skew decomposition) and `cor:intra`.

A probability measure `ν` with finite support is given by weights `w : S → ℝ` (`Σ w = 1`) on points
`(L s, R s)`. With `L̄ = Σ w_s L_s`, `δL_s = L_s − L̄` (and likewise for `R`):

* `skew_gram_decomp`: `skew((L̄+ℓ¹)ᵀ(L̄+ℓ²)) = skew(L̄ᵀℓ²) − skew(L̄ᵀℓ¹) + skew(ℓ¹ᵀℓ²)` (Step 1).
* **`skewdec`** (the identity): `⟨Π_skew⟩_{ν⊗ν} = (2/√(np)) tr Cov_ν(A_L, A_R) + (1/(2np)) Σ_{ab}(⟨C_aa, C_bb⟩ − ⟨C_ab, C_ba⟩)`,
  with `A_L = skew(L̄ᵀL)/√n`, `A_R = skew(R̄ᵀR)/√p` and `(C_ab)_ij = Cov_ν(L_ia, R_jb)`. No shell constraint is needed.
* **`skewdec_bound`** (Step 3): `(n/2)|⟨Π_skew⟩| ≤ √(n/p) (Var A_L Var A_R)^{1/2} + (k+1)/(4p) λ_L tr Σ_R`, where `λ_L`
  bounds the covariance `Σ_L` of `vec L` (`vᵀΣ_L v ≤ λ_L ‖v‖²`, e.g. `λ_L = ‖Σ_L‖`). Multiplying by `βm` gives the
  paper's display.
* **`cor_intra`**: the hypotheses of `cor:intra` give `(βnm/2)|⟨Π_skew⟩| ≤ c√α + c²k(k+1)/(4β_*)`.
-/
import FrozenCGMT.Static.Shell

open Matrix Finset Real

set_option linter.unusedSectionVars false

noncomputable section

namespace FrozenCGMT.Static

section Lin

variable {k : Type*} [Fintype k]

lemma skewPart_add (A B : Matrix k k ℝ) : skewPart (A + B) = skewPart A + skewPart B := by
  ext a b; simp only [skewPart, transpose_add, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    transpose_apply, smul_eq_mul]; ring

lemma skewPart_sub (A B : Matrix k k ℝ) : skewPart (A - B) = skewPart A - skewPart B := by
  ext a b; simp only [skewPart, transpose_sub, Matrix.smul_apply, Matrix.sub_apply, transpose_apply,
    smul_eq_mul]; ring

/-- A weighted sum of an additive, homogeneous functional vanishes on a weighted-mean-zero family. -/
lemma wsum_zero {S M : Type*} [Fintype S] [AddCommGroup M] [Module ℝ M] (w : S → ℝ) (f : M → ℝ)
    (hadd : ∀ X Y, f (X + Y) = f X + f Y) (hsmul : ∀ (c : ℝ) X, f (c • X) = c * f X) (X : S → M)
    (hX : ∑ s, w s • X s = 0) : ∑ s, w s * f (X s) = 0 := by
  let Φ : M →ₗ[ℝ] ℝ := { toFun := f, map_add' := hadd, map_smul' := hsmul }
  have : ∑ s, w s * f (X s) = Φ (∑ s, w s • X s) := by
    rw [map_sum]; exact sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul]; rfl
  rw [this, hX, map_zero]

/-- Module-valued version of `wsum_zero`. -/
lemma wsum_zero_mod {S M N : Type*} [Fintype S] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (w : S → ℝ) (f : M → N) (hadd : ∀ X Y, f (X + Y) = f X + f Y) (hsmul : ∀ (c : ℝ) X, f (c • X) = c • f X)
    (X : S → M) (hX : ∑ s, w s • X s = 0) : ∑ s, w s • f (X s) = 0 := by
  let Φ : M →ₗ[ℝ] N := { toFun := f, map_add' := hadd, map_smul' := hsmul }
  have : ∑ s, w s • f (X s) = Φ (∑ s, w s • X s) := by
    rw [map_sum]; exact sum_congr rfl fun s _ => by rw [map_smul]; rfl
  rw [this, hX, map_zero]

lemma sum4_comm {S T I J : Type*} [Fintype S] [Fintype T] [Fintype I] [Fintype J] (f : S → T → I → J → ℝ) :
    ∑ s, ∑ t, ∑ i, ∑ j, f s t i j = ∑ i, ∑ j, ∑ s, ∑ t, f s t i j := by
  calc ∑ s, ∑ t, ∑ i, ∑ j, f s t i j = ∑ s, ∑ i, ∑ t, ∑ j, f s t i j :=
        sum_congr rfl fun s _ => sum_comm
    _ = ∑ i, ∑ s, ∑ t, ∑ j, f s t i j := sum_comm
    _ = ∑ i, ∑ s, ∑ j, ∑ t, f s t i j := sum_congr rfl fun i _ => sum_congr rfl fun s _ => sum_comm
    _ = ∑ i, ∑ j, ∑ s, ∑ t, f s t i j := sum_congr rfl fun i _ => sum_comm

end Lin

variable {S ι κ k : Type*} [Fintype S] [Fintype ι] [Fintype κ] [Fintype k]

/-- **`lem:skewdec`, Step 1**: `skew((L̄+ℓ¹)ᵀ(L̄+ℓ²)) = skew(L̄ᵀℓ²) − skew(L̄ᵀℓ¹) + skew(ℓ¹ᵀℓ²)`. -/
theorem skew_gram_decomp {m : Type*} [Fintype m] (Lb l1 l2 : Matrix m k ℝ) :
    skewPart ((Lb + l1)ᵀ * (Lb + l2) : Matrix k k ℝ) =
      skewPart (Lbᵀ * l2 : Matrix k k ℝ) - skewPart (Lbᵀ * l1 : Matrix k k ℝ) + skewPart (l1ᵀ * l2 : Matrix k k ℝ) := by
  have h : ((Lb + l1)ᵀ * (Lb + l2) : Matrix k k ℝ) = Lbᵀ * Lb + Lbᵀ * l2 + (Lbᵀ * l1)ᵀ + l1ᵀ * l2 := by
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, transpose_mul, transpose_transpose]
    abel
  have hs : (Lbᵀ * Lb : Matrix k k ℝ)ᵀ = Lbᵀ * Lb := by rw [transpose_mul, transpose_transpose]
  rw [h, skewPart_add, skewPart_add, skewPart_add, skewPart_eq_zero_of_symm hs, skewPart_transpose]
  abel

/-- The weighted mean `Σ_s w_s X_s`. -/
def wmean {m : Type*} (w : S → ℝ) (X : S → Matrix m k ℝ) : Matrix m k ℝ := ∑ s, w s • X s

lemma wmean_centred {m : Type*} {w : S → ℝ} (hw : ∑ s, w s = 1) (X : S → Matrix m k ℝ) :
    ∑ s, w s • (X s - wmean w X) = 0 := by
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, hw, one_smul, wmean, sub_self]

/-- The rotational statistic `A(L) = skew(L̄ᵀL)/√c`. -/
def Arot {m : Type*} [Fintype m] (c : ℝ) (Lb L : Matrix m k ℝ) : Matrix k k ℝ :=
  (√c)⁻¹ • skewPart (Lbᵀ * L : Matrix k k ℝ)

/-- `tr Cov_ν(A_L, A_R) = ⟨⟨A_L − ⟨A_L⟩, A_R − ⟨A_R⟩⟩_F⟩_ν`. -/
def trCov (w : S → ℝ) (A B : S → Matrix k k ℝ) : ℝ :=
  ∑ s, w s * frob (A s - wmean w A) (B s - wmean w B)

/-- The cross-covariance blocks `(C_ab)_ij = Cov_ν(L_ia, R_jb) = Σ_s w_s δL_s,ia δR_s,jb`. -/
def Ccov (w : S → ℝ) (L : S → Matrix ι k ℝ) (R : S → Matrix κ k ℝ) (a b : k) : Matrix ι κ ℝ :=
  Matrix.of fun i j => ∑ s, w s * ((L s - wmean w L) i a * (R s - wmean w R) j b)

/-- `⟨skew U, skew V⟩_F = ½ Σ_{ab}(U_ab V_ab − U_ab V_ba)`. -/
lemma frob_skew_skew (U V : Matrix k k ℝ) :
    frob (skewPart U) (skewPart V) = (1 / 2) * ∑ a, ∑ b, (U a b * V a b - U a b * V b a) := by
  have h1 : frob (skewPart U) (skewPart V) = frob U (skewPart V) := by
    conv_rhs => rw [← symPart_add_skewPart U]
    rw [frob_add_left, frob_skew_of_symm (symPart_transpose U), zero_add]
  rw [h1]
  simp only [frob, skewPart, Matrix.smul_apply, Matrix.sub_apply, transpose_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

variable (w : S → ℝ) (L : S → Matrix ι k ℝ) (R : S → Matrix κ k ℝ)

/-- The second-order term: `⟨⟨skew(δL¹ᵀδL²), skew(δR¹ᵀδR²)⟩⟩_{ν⊗ν} = ½ Σ_{ab}(⟨C_aa,C_bb⟩ − ⟨C_ab,C_ba⟩)`. -/
lemma second_order (l : S → Matrix ι k ℝ) (r : S → Matrix κ k ℝ) :
    ∑ s, ∑ t, w s * w t * frob (skewPart ((l s)ᵀ * l t)) (skewPart ((r s)ᵀ * r t)) =
      (1 / 2) * ∑ a, ∑ b,
        (frob (Matrix.of fun i j => ∑ s, w s * (l s i a * r s j a))
              (Matrix.of fun i j => ∑ s, w s * (l s i b * r s j b)) -
         frob (Matrix.of fun i j => ∑ s, w s * (l s i a * r s j b))
              (Matrix.of fun i j => ∑ s, w s * (l s i b * r s j a))) := by
  set G : S → S → k → k → ι → κ → ℝ := fun s t a b i j =>
    (1 / 2) * (w s * w t * (l s i a * l t i b * (r s j a * r t j b))
      - w s * w t * (l s i a * l t i b * (r s j b * r t j a))) with hG
  have hA : ∀ s t, w s * w t * frob (skewPart ((l s)ᵀ * l t)) (skewPart ((r s)ᵀ * r t)) =
      ∑ a, ∑ b, ∑ i, ∑ j, G s t a b i j := fun s t => by
    rw [frob_skew_skew, mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [gram_entry]
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib, mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by simp only [hG]; ring
  have hC : ∀ a b, (1 / 2) * (frob (Matrix.of fun i j => ∑ s, w s * (l s i a * r s j a))
              (Matrix.of fun i j => ∑ s, w s * (l s i b * r s j b)) -
         frob (Matrix.of fun i j => ∑ s, w s * (l s i a * r s j b))
              (Matrix.of fun i j => ∑ s, w s * (l s i b * r s j a))) =
      ∑ i, ∑ j, ∑ s, ∑ t, G s t a b i j := fun a b => by
    simp only [frob, Matrix.of_apply]
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun t _ => by simp only [hG]; ring
  calc ∑ s, ∑ t, w s * w t * frob (skewPart ((l s)ᵀ * l t)) (skewPart ((r s)ᵀ * r t))
      = ∑ s, ∑ t, ∑ a, ∑ b, ∑ i, ∑ j, G s t a b i j := sum_congr rfl fun s _ => sum_congr rfl fun t _ => hA s t
    _ = ∑ a, ∑ b, ∑ s, ∑ t, ∑ i, ∑ j, G s t a b i j := sum4_comm (fun s t a b => ∑ i, ∑ j, G s t a b i j)
    _ = ∑ a, ∑ b, ∑ i, ∑ j, ∑ s, ∑ t, G s t a b i j :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum4_comm (fun s t i j => G s t a b i j)
    _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by rw [mul_sum]; exact sum_congr rfl fun b _ => (hC a b).symm

variable {w L R}

/-- Weighted double sum of `f s t` where only `t` matters. -/
lemma dsum_right (hw : ∑ s, w s = 1) (f : S → ℝ) : ∑ s, ∑ t, w s * w t * f t = ∑ t, w t * f t := by
  simp only [mul_assoc, ← mul_sum, ← sum_mul, hw, one_mul]

lemma dsum_left (hw : ∑ s, w s = 1) (f : S → ℝ) : ∑ s, ∑ t, w s * w t * f s = ∑ s, w s * f s := by
  refine sum_congr rfl fun s _ => ?_
  simp only [mul_comm (w s), mul_assoc, ← mul_sum, ← sum_mul, hw, one_mul]

/-- `Σ_s Σ_t w_s w_t g s t = Σ_s w_s Σ_t w_t g s t`. -/
lemma dsum_out (g : S → S → ℝ) : ∑ s, ∑ t, w s * w t * g s t = ∑ s, w s * ∑ t, w t * g s t := by
  simp only [mul_sum, mul_assoc]

/-- `Σ_s Σ_t w_s w_t g s t = Σ_t w_t Σ_s w_s g s t`. -/
lemma dsum_out' (g : S → S → ℝ) : ∑ s, ∑ t, w s * w t * g s t = ∑ t, w t * ∑ s, w s * g s t := by
  rw [sum_comm]; simp only [mul_sum]
  exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by ring

/-- `A(L̄ + δL) = skew(L̄ᵀδL)/√c`. -/
lemma Arot_add {m : Type*} [Fintype m] (c : ℝ) (Mb lm : Matrix m k ℝ) :
    Arot c Mb (Mb + lm) = (√c)⁻¹ • skewPart (Mbᵀ * lm : Matrix k k ℝ) := by
  have hs : (Mbᵀ * Mb : Matrix k k ℝ)ᵀ = Mbᵀ * Mb := by rw [transpose_mul, transpose_transpose]
  rw [Arot, Matrix.mul_add, skewPart_add, skewPart_eq_zero_of_symm hs, zero_add]

/-- **`lem:skewdec`** (the identity). -/
theorem skewdec (hw : ∑ s, w s = 1) {n p : ℝ} (hn : 0 < n) (hp : 0 < p) :
    ∑ s, ∑ t, w s * w t * piSkew n p (L s) (L t) (R s) (R t) =
      2 / √(n * p) * trCov w (fun s => Arot n (wmean w L) (L s)) (fun s => Arot p (wmean w R) (R s)) +
        1 / (2 * n * p) * ∑ a, ∑ b, (frob (Ccov w L R a a) (Ccov w L R b b) - frob (Ccov w L R a b) (Ccov w L R b a)) := by
  set Lb := wmean w L
  set Rb := wmean w R
  set l : S → Matrix ι k ℝ := fun s => L s - Lb with hl_def
  set r : S → Matrix κ k ℝ := fun s => R s - Rb with hr_def
  have hl : ∑ s, w s • l s = 0 := wmean_centred hw L
  have hr : ∑ s, w s • r s = 0 := wmean_centred hw R
  have hLs : ∀ s, L s = Lb + l s := fun s => by simp [l]
  have hRs : ∀ s, R s = Rb + r s := fun s => by simp [r]
  set aL : S → Matrix k k ℝ := fun s => skewPart (Lbᵀ * l s : Matrix k k ℝ)
  set aR : S → Matrix k k ℝ := fun s => skewPart (Rbᵀ * r s : Matrix k k ℝ)
  set uL : S → S → Matrix k k ℝ := fun s t => skewPart ((l s)ᵀ * l t : Matrix k k ℝ)
  set uR : S → S → Matrix k k ℝ := fun s t => skewPart ((r s)ᵀ * r t : Matrix k k ℝ)
  -- Step 1
  have hpi : ∀ s t, piSkew n p (L s) (L t) (R s) (R t) =
      (n * p)⁻¹ * frob (aL t - aL s + uL s t) (aR t - aR s + uR s t) := fun s t => by
    rw [piSkew, cg, cg, skewPart_smul, skewPart_smul, frob_smul_left, frob_smul_right, hLs s, hLs t, hRs s,
      hRs t, skew_gram_decomp, skew_gram_decomp, mul_inv]
    ring
  -- the vanishing first-order cross terms
  have zL : ∀ B : Matrix k k ℝ, ∑ s, w s * frob (aL s) B = 0 := fun B =>
    wsum_zero w (fun X => frob (skewPart (Lbᵀ * X : Matrix k k ℝ)) B)
      (fun X Y => by simp only [Matrix.mul_add, skewPart_add, frob_add_left])
      (fun c X => by simp only [Matrix.mul_smul, skewPart_smul, frob_smul_left]) l hl
  have zR : ∀ B : Matrix k k ℝ, ∑ s, w s * frob B (aR s) = 0 := fun B =>
    wsum_zero w (fun X => frob B (skewPart (Rbᵀ * X : Matrix k k ℝ)))
      (fun X Y => by simp only [Matrix.mul_add, skewPart_add, frob_add_right])
      (fun c X => by simp only [Matrix.mul_smul, skewPart_smul, frob_smul_right]) r hr
  have zuL1 : ∀ (B : Matrix k k ℝ) t, ∑ s, w s * frob (uL s t) B = 0 := fun B t =>
    wsum_zero w (fun X => frob (skewPart (Xᵀ * l t : Matrix k k ℝ)) B)
      (fun X Y => by simp only [transpose_add, Matrix.add_mul, skewPart_add, frob_add_left])
      (fun c X => by simp only [transpose_smul, Matrix.smul_mul, skewPart_smul, frob_smul_left]) l hl
  have zuL2 : ∀ (B : Matrix k k ℝ) s, ∑ t, w t * frob (uL s t) B = 0 := fun B s =>
    wsum_zero w (fun X => frob (skewPart ((l s)ᵀ * X : Matrix k k ℝ)) B)
      (fun X Y => by simp only [Matrix.mul_add, skewPart_add, frob_add_left])
      (fun c X => by simp only [Matrix.mul_smul, skewPart_smul, frob_smul_left]) l hl
  have zuR1 : ∀ (B : Matrix k k ℝ) t, ∑ s, w s * frob B (uR s t) = 0 := fun B t =>
    wsum_zero w (fun X => frob B (skewPart (Xᵀ * r t : Matrix k k ℝ)))
      (fun X Y => by simp only [transpose_add, Matrix.add_mul, skewPart_add, frob_add_right])
      (fun c X => by simp only [transpose_smul, Matrix.smul_mul, skewPart_smul, frob_smul_right]) r hr
  have zuR2 : ∀ (B : Matrix k k ℝ) s, ∑ t, w t * frob B (uR s t) = 0 := fun B s =>
    wsum_zero w (fun X => frob B (skewPart ((r s)ᵀ * X : Matrix k k ℝ)))
      (fun X Y => by simp only [Matrix.mul_add, skewPart_add, frob_add_right])
      (fun c X => by simp only [Matrix.mul_smul, skewPart_smul, frob_smul_right]) r hr
  -- the nine terms
  set K := ∑ t, w t * frob (aL t) (aR t)
  have T1 : ∑ s, ∑ t, w s * w t * frob (aL t) (aR t) = K := dsum_right hw _
  have T5 : ∑ s, ∑ t, w s * w t * frob (aL s) (aR s) = K := dsum_left hw _
  have T2 : ∑ s, ∑ t, w s * w t * frob (aL t) (aR s) = 0 := by
    rw [dsum_out]; simp only [zL, mul_zero, sum_const_zero]
  have T4 : ∑ s, ∑ t, w s * w t * frob (aL s) (aR t) = 0 := by
    rw [dsum_out]; simp only [zR, mul_zero, sum_const_zero]
  have T3 : ∑ s, ∑ t, w s * w t * frob (aL t) (uR s t) = 0 := by
    rw [dsum_out']; simp only [zuR1, mul_zero, sum_const_zero]
  have T6 : ∑ s, ∑ t, w s * w t * frob (aL s) (uR s t) = 0 := by
    rw [dsum_out]; simp only [zuR2, mul_zero, sum_const_zero]
  have T7 : ∑ s, ∑ t, w s * w t * frob (uL s t) (aR t) = 0 := by
    rw [dsum_out']; simp only [zuL1, mul_zero, sum_const_zero]
  have T8 : ∑ s, ∑ t, w s * w t * frob (uL s t) (aR s) = 0 := by
    rw [dsum_out]; simp only [zuL2, mul_zero, sum_const_zero]
  have T9 := second_order w l r
  -- assemble the left side
  have hlhs : ∑ s, ∑ t, w s * w t * piSkew n p (L s) (L t) (R s) (R t) =
      (n * p)⁻¹ * (2 * K + ∑ s, ∑ t, w s * w t * frob (uL s t) (uR s t)) := by
    have e : ∀ s t, w s * w t * piSkew n p (L s) (L t) (R s) (R t) =
        (n * p)⁻¹ * (w s * w t * frob (aL t) (aR t) - w s * w t * frob (aL t) (aR s)
          + w s * w t * frob (aL t) (uR s t) - w s * w t * frob (aL s) (aR t)
          + w s * w t * frob (aL s) (aR s) - w s * w t * frob (aL s) (uR s t)
          + w s * w t * frob (uL s t) (aR t) - w s * w t * frob (uL s t) (aR s)
          + w s * w t * frob (uL s t) (uR s t)) := fun s t => by
      rw [hpi]
      simp only [frob_add_left, frob_sub_left, frob_add_right, frob_sub_right]
      ring
    simp only [e, ← mul_sum, sum_add_distrib, sum_sub_distrib, T1, T2, T3, T4, T5, T6, T7, T8]
    ring
  -- the right side
  have hAL : (fun s => Arot n Lb (L s)) = fun s => (√n)⁻¹ • aL s := funext fun s => by rw [hLs s, Arot_add]
  have hAR : (fun s => Arot p Rb (R s)) = fun s => (√p)⁻¹ • aR s := funext fun s => by rw [hRs s, Arot_add]
  have hmL : wmean w (fun s => (√n)⁻¹ • aL s) = 0 := by
    have := wsum_zero_mod w (fun X => skewPart (Lbᵀ * X : Matrix k k ℝ))
      (fun X Y => by simp only [Matrix.mul_add, skewPart_add])
      (fun c X => by simp only [Matrix.mul_smul, skewPart_smul]) l hl
    simp only [wmean, smul_comm (w _) (√n)⁻¹, ← smul_sum, aL, this, smul_zero]
  have hmR : wmean w (fun s => (√p)⁻¹ • aR s) = 0 := by
    have := wsum_zero_mod w (fun X => skewPart (Rbᵀ * X : Matrix k k ℝ))
      (fun X Y => by simp only [Matrix.mul_add, skewPart_add])
      (fun c X => by simp only [Matrix.mul_smul, skewPart_smul]) r hr
    simp only [wmean, smul_comm (w _) (√p)⁻¹, ← smul_sum, aR, this, smul_zero]
  have htr : trCov w (fun s => Arot n Lb (L s)) (fun s => Arot p Rb (R s)) = (√n * √p)⁻¹ * K := by
    rw [hAL, hAR, trCov, hmL, hmR]
    simp only [sub_zero, frob_smul_left, frob_smul_right, mul_sum, K, mul_inv]
    exact sum_congr rfl fun s _ => by ring
  have hC : ∀ a b, Ccov w L R a b = Matrix.of fun i j => ∑ s, w s * (l s i a * r s j b) := fun a b => rfl
  rw [hlhs, htr, T9, sqrt_mul hn.le]
  simp only [hC]
  have hsn : √n * √n = n := mul_self_sqrt hn.le
  have hsp : √p * √p = p := mul_self_sqrt hp.le
  have hn0 : √n ≠ 0 := (sqrt_pos.2 hn).ne'
  have hp0 : √p ≠ 0 := (sqrt_pos.2 hp).ne'
  have hq : n * p = (√n * √p) * (√n * √p) := by rw [mul_mul_mul_comm, hsn, hsp]
  rw [show 1 / (2 * n * p) = 1 / (2 * (n * p)) by ring, hq]
  field_simp

/-- Weighted Cauchy–Schwarz: `|Σ_s w_s ⟨X_s, Y_s⟩_F| ≤ (Σ w ‖X‖²)^{1/2} (Σ w ‖Y‖²)^{1/2}` for `w ≥ 0`. -/
lemma wcs {m l : Type*} [Fintype m] [Fintype l] (hw0 : ∀ s, 0 ≤ w s) (X Y : S → Matrix m l ℝ) :
    |∑ s, w s * frob (X s) (Y s)| ≤ √(∑ s, w s * frob (X s) (X s)) * √(∑ s, w s * frob (Y s) (Y s)) := by
  set f : S → ℝ := fun s => √(w s) * √(frob (X s) (X s))
  set g : S → ℝ := fun s => √(w s) * √(frob (Y s) (Y s))
  have h1 : |∑ s, w s * frob (X s) (Y s)| ≤ ∑ s, f s * g s := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw0 s)]
    calc w s * |frob (X s) (Y s)| ≤ w s * (√(frob (X s) (X s)) * √(frob (Y s) (Y s))) :=
          mul_le_mul_of_nonneg_left (abs_frob_le _ _) (hw0 s)
      _ = f s * g s := by
          simp only [f, g]
          rw [show √(w s) * √(frob (X s) (X s)) * (√(w s) * √(frob (Y s) (Y s))) =
            (√(w s) * √(w s)) * (√(frob (X s) (X s)) * √(frob (Y s) (Y s))) by ring, mul_self_sqrt (hw0 s)]
  have hf : ∑ s, f s ^ 2 = ∑ s, w s * frob (X s) (X s) := sum_congr rfl fun s _ => by
    simp only [f, mul_pow, sq_sqrt (hw0 s), sq_sqrt (frob_self_nonneg _)]
  have hg : ∑ s, g s ^ 2 = ∑ s, w s * frob (Y s) (Y s) := sum_congr rfl fun s _ => by
    simp only [g, mul_pow, sq_sqrt (hw0 s), sq_sqrt (frob_self_nonneg _)]
  have h2 := sum_mul_sq_le_sq_mul_sq univ f g
  rw [hf, hg] at h2
  refine h1.trans ?_
  rw [← sqrt_mul (sum_nonneg fun s _ => mul_nonneg (hw0 s) (frob_self_nonneg _))]
  exact le_trans (le_abs_self _) (abs_le_sqrt h2)

/-- `|Σ_{ab}(⟨C_aa, C_bb⟩ − ⟨C_ab, C_ba⟩)| ≤ (k+1) Σ_{ab} ‖C_ab‖_F²`. -/
lemma cross_le {m l : Type*} [Fintype m] [Fintype l] (C : k → k → Matrix m l ℝ) :
    |∑ a, ∑ b, (frob (C a a) (C b b) - frob (C a b) (C b a))| ≤
      (Fintype.card k + 1) * ∑ a, ∑ b, frob (C a b) (C a b) := by
  set F : k → k → ℝ := fun a b => frob (C a b) (C a b)
  have hF0 : ∀ a b, 0 ≤ F a b := fun a b => frob_self_nonneg _
  have hdiag : ∑ a, F a a ≤ ∑ a, ∑ b, F a b :=
    sum_le_sum fun a _ => single_le_sum (fun b _ => hF0 a b) (mem_univ a)
  -- first part
  have h1 : |∑ a, ∑ b, frob (C a a) (C b b)| ≤ Fintype.card k * ∑ a, F a a := by
    calc |∑ a, ∑ b, frob (C a a) (C b b)| ≤ ∑ a, ∑ b, √(F a a) * √(F b b) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ =>
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => abs_frob_le _ _))
      _ = (∑ a, 1 * √(F a a)) ^ 2 := by simp only [one_mul, sq, sum_mul_sum]
      _ ≤ (∑ _a : k, (1 : ℝ) ^ 2) * ∑ a, √(F a a) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
      _ = Fintype.card k * ∑ a, F a a := by
          simp only [one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_sqrt (hF0 _ _)]
  -- second part
  have h2 : |∑ a, ∑ b, frob (C a b) (C b a)| ≤ ∑ a, ∑ b, F a b := by
    have hsw : ∑ a, ∑ b, F b a = ∑ a, ∑ b, F a b := sum_comm
    calc |∑ a, ∑ b, frob (C a b) (C b a)| ≤ ∑ a, ∑ b, ((1 / 2) * F a b + (1 / 2) * F b a) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ =>
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => by
              refine (abs_frob_le _ _).trans ?_
              nlinarith [sq_nonneg (√(F a b) - √(F b a)), sq_sqrt (hF0 a b), sq_sqrt (hF0 b a)]))
      _ = ∑ a, ∑ b, F a b := by simp only [sum_add_distrib, ← mul_sum, hsw]; ring
  simp only [sum_sub_distrib]
  refine (abs_sub _ _).trans ?_
  have hk : (0 : ℝ) ≤ Fintype.card k := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hdiag hk]

/-- Flattened form of `‖C‖_F² ≤ ‖Σ_L‖ tr Σ_R`: for `C(e,f) = Σ_s w_s ℓ_s(e) ρ_s(f)`,
`Σ_{e,f} C(e,f)² ≤ λ Σ_s w_s ‖ρ_s‖²` if `Σ_s w_s ⟨v, ℓ_s⟩² ≤ λ‖v‖²` for all `v`. -/
lemma flat_C_le {E F : Type*} [Fintype E] [Fintype F] (hw0 : ∀ s, 0 ≤ w s) (ℓ : S → E → ℝ) (ρ : S → F → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (h : ∀ v : E → ℝ, ∑ s, w s * (∑ e, v e * ℓ s e) ^ 2 ≤ lam * ∑ e, v e ^ 2) :
    ∑ e, ∑ f, (∑ s, w s * (ℓ s e * ρ s f)) ^ 2 ≤ lam * ∑ s, w s * ∑ f, ρ s f ^ 2 := by
  set C : E → F → ℝ := fun e f => ∑ s, w s * (ℓ s e * ρ s f)
  set Φ := ∑ e, ∑ f, C e f ^ 2
  set M : S → F → ℝ := fun s f => ∑ e, C e f * ℓ s e
  set T := ∑ s, w s * ∑ f, ρ s f ^ 2
  have hΦ0 : 0 ≤ Φ := sum_nonneg fun e _ => sum_nonneg fun f _ => sq_nonneg _
  have hT0 : 0 ≤ T := sum_nonneg fun s _ => mul_nonneg (hw0 s) (sum_nonneg fun f _ => sq_nonneg _)
  -- `Φ = Σ_{s,f} (√w ρ)(√w M)`
  have hΦ : Φ = ∑ x : S × F, (√(w x.1) * ρ x.1 x.2) * (√(w x.1) * M x.1 x.2) := by
    rw [Fintype.sum_prod_type]
    have e1 : ∀ s f, (√(w s) * ρ s f) * (√(w s) * M s f) = ∑ e, w s * ρ s f * C e f * ℓ s e := fun s f => by
      rw [show (√(w s) * ρ s f) * (√(w s) * M s f) = (√(w s) * √(w s)) * ρ s f * M s f by ring,
        mul_self_sqrt (hw0 s), mul_sum]
      exact sum_congr rfl fun e _ => by ring
    simp only [e1]
    have e2 : Φ = ∑ e, ∑ f, ∑ s, w s * ρ s f * C e f * ℓ s e := by
      refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
      rw [sq]
      conv_lhs => enter [2]; simp only [C]
      rw [mul_sum]
      exact sum_congr rfl fun s _ => by ring
    rw [e2]
    calc ∑ e, ∑ f, ∑ s, w s * ρ s f * C e f * ℓ s e = ∑ e, ∑ s, ∑ f, w s * ρ s f * C e f * ℓ s e :=
          sum_congr rfl fun e _ => sum_comm
      _ = ∑ s, ∑ e, ∑ f, w s * ρ s f * C e f * ℓ s e := sum_comm
      _ = ∑ s, ∑ f, ∑ e, w s * ρ s f * C e f * ℓ s e := sum_congr rfl fun s _ => sum_comm
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun x : S × F => √(w x.1) * ρ x.1 x.2)
    (fun x => √(w x.1) * M x.1 x.2)
  have ha : ∑ x : S × F, (√(w x.1) * ρ x.1 x.2) ^ 2 = T := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun s _ => by
      rw [mul_sum]; exact sum_congr rfl fun f _ => by rw [mul_pow, sq_sqrt (hw0 s)]
  have hb : ∑ x : S × F, (√(w x.1) * M x.1 x.2) ^ 2 ≤ lam * Φ := by
    rw [Fintype.sum_prod_type, sum_comm]
    have : ∀ f, ∑ s, (√(w s) * M s f) ^ 2 ≤ lam * ∑ e, C e f ^ 2 := fun f => by
      have := h (fun e => C e f)
      refine le_of_eq_of_le (sum_congr rfl fun s _ => ?_) this
      rw [mul_pow, sq_sqrt (hw0 s)]
    calc _ ≤ ∑ f, lam * ∑ e, C e f ^ 2 := sum_le_sum fun f _ => this f
      _ = lam * Φ := by rw [← mul_sum, sum_comm]
  rw [← hΦ, ha] at hcs
  have key : Φ ^ 2 ≤ (lam * T) * Φ := by nlinarith [mul_le_mul_of_nonneg_left hb hT0]
  rcases hΦ0.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_right (by nlinarith) hpos
  · rw [← hzero]; positivity

/-- `Σ_{ab} ‖C_ab‖_F² ≤ λ_L tr Σ_R`, where `λ_L` bounds `Σ_L`: `Σ_s w_s ⟨v, δL_s⟩_F² ≤ λ_L ‖v‖_F²`. -/
lemma C_le (hw0 : ∀ s, 0 ≤ w s) (l : S → Matrix ι k ℝ) (r : S → Matrix κ k ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hSig : ∀ v : Matrix ι k ℝ, ∑ s, w s * frob v (l s) ^ 2 ≤ lam * frob v v) :
    ∑ a, ∑ b, frob (Matrix.of fun i j => ∑ s, w s * (l s i a * r s j b))
        (Matrix.of fun i j => ∑ s, w s * (l s i a * r s j b)) ≤ lam * ∑ s, w s * frob (r s) (r s) := by
  have hflat := flat_C_le hw0 (fun s (e : ι × k) => l s e.1 e.2) (fun s (f : κ × k) => r s f.1 f.2) hlam
    (fun v => by
      have := hSig (Matrix.of fun i a => v (i, a))
      simp only [frob_eq_sum_prod, Matrix.of_apply, ← sq] at this
      simpa only [Prod.mk.eta] using this)
  simp only [frob_eq_sum_prod, ← sq, Matrix.of_apply, Fintype.sum_prod_type] at hflat ⊢
  refine le_of_eq_of_le ?_ hflat
  calc ∑ a, ∑ b, ∑ i, ∑ j, (∑ s, w s * (l s i a * r s j b)) ^ 2
      = ∑ i, ∑ j, ∑ a, ∑ b, (∑ s, w s * (l s i a * r s j b)) ^ 2 := sum4_comm _
    _ = ∑ i, ∑ a, ∑ j, ∑ b, (∑ s, w s * (l s i a * r s j b)) ^ 2 :=
        sum_congr rfl fun i _ => sum_comm

/-- **`lem:skewdec`, the bound**: `(n/2)|⟨Π_skew⟩| ≤ √(n/p) (Var A_L Var A_R)^{1/2} + (k+1)/(4p) λ_L tr Σ_R`, with
`Var A = tr Cov(A, A)`, `λ_L` a bound on `Σ_L` and `tr Σ_R = Σ_s w_s ‖δR_s‖_F²`. -/
theorem skewdec_bound (hw : ∑ s, w s = 1) (hw0 : ∀ s, 0 ≤ w s) {n p : ℝ} (hn : 0 < n) (hp : 0 < p) {lam : ℝ}
    (hlam : 0 ≤ lam) (hSig : ∀ v : Matrix ι k ℝ, ∑ s, w s * frob v (L s - wmean w L) ^ 2 ≤ lam * frob v v) :
    n / 2 * |∑ s, ∑ t, w s * w t * piSkew n p (L s) (L t) (R s) (R t)| ≤
      √(n / p) * √(trCov w (fun s => Arot n (wmean w L) (L s)) (fun s => Arot n (wmean w L) (L s)) *
          trCov w (fun s => Arot p (wmean w R) (R s)) (fun s => Arot p (wmean w R) (R s))) +
        (Fintype.card k + 1) / (4 * p) * lam * ∑ s, w s * frob (R s - wmean w R) (R s - wmean w R) := by
  set AL := fun s => Arot n (wmean w L) (L s)
  set AR := fun s => Arot p (wmean w R) (R s)
  set Xs := ∑ a, ∑ b, (frob (Ccov w L R a a) (Ccov w L R b b) - frob (Ccov w L R a b) (Ccov w L R b a))
  have h1 : |trCov w AL AR| ≤ √(trCov w AL AL * trCov w AR AR) := by
    have hnn : ∀ A : S → Matrix k k ℝ, 0 ≤ trCov w A A := fun A =>
      sum_nonneg fun s _ => mul_nonneg (hw0 s) (frob_self_nonneg _)
    rw [sqrt_mul (hnn AL)]
    exact wcs hw0 _ _
  have h2 : |Xs| ≤ (Fintype.card k + 1) * (lam * ∑ s, w s * frob (R s - wmean w R) (R s - wmean w R)) :=
    (cross_le (Ccov w L R)).trans (mul_le_mul_of_nonneg_left
      (C_le hw0 (fun s => L s - wmean w L) (fun s => R s - wmean w R) hlam hSig) (by positivity))
  rw [skewdec hw hn hp]
  have hc1 : n / 2 * (2 / √(n * p)) = √(n / p) := by
    rw [sqrt_mul hn.le, sqrt_div hn.le]
    have hsn : √n * √n = n := mul_self_sqrt hn.le
    have h0 : √n ≠ 0 := (sqrt_pos.2 hn).ne'
    have h0' : √p ≠ 0 := (sqrt_pos.2 hp).ne'
    field_simp
    linarith
  calc n / 2 * |2 / √(n * p) * trCov w AL AR + 1 / (2 * n * p) * Xs|
      ≤ n / 2 * (2 / √(n * p) * |trCov w AL AR| + 1 / (2 * n * p) * |Xs|) := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (le_of_eq ?_)) (by positivity)
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / √(n * p)),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * n * p))]
    _ = √(n / p) * |trCov w AL AR| + 1 / (4 * p) * |Xs| := by
        rw [mul_add, ← mul_assoc, hc1]; congr 1; field_simp; ring
    _ ≤ √(n / p) * √(trCov w AL AL * trCov w AR AR) +
          1 / (4 * p) * ((Fintype.card k + 1) * (lam * ∑ s, w s * frob (R s - wmean w R) (R s - wmean w R))) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by ring

/-- **`cor:intra`** (pointwise): under `Var A_L, Var A_R ≤ c/(βm)`, `λ_L ≤ c/β_*`, `tr Σ_R ≤ ckp/(βm)`,
`(βnm/2)|⟨Π_skew⟩| ≤ c√α + c²k(k+1)/(4β_*)` with `α = n/p`. Integrating over `t` and the disorder gives the paper's
display (the bound is uniform). -/
theorem cor_intra (hw : ∑ s, w s = 1) (hw0 : ∀ s, 0 ≤ w s) {n p β m c βs : ℝ} (hn : 0 < n) (hp : 0 < p)
    (hβ : 0 < β) (hm : 0 < m) (hc : 0 ≤ c) (hβs : 0 < βs)
    (hVL : trCov w (fun s => Arot n (wmean w L) (L s)) (fun s => Arot n (wmean w L) (L s)) ≤ c / (β * m))
    (hVR : trCov w (fun s => Arot p (wmean w R) (R s)) (fun s => Arot p (wmean w R) (R s)) ≤ c / (β * m))
    (hSig : ∀ v : Matrix ι k ℝ, ∑ s, w s * frob v (L s - wmean w L) ^ 2 ≤ c / βs * frob v v)
    (hSR : ∑ s, w s * frob (R s - wmean w R) (R s - wmean w R) ≤ c * Fintype.card k * p / (β * m)) :
    β * n * m / 2 * |∑ s, ∑ t, w s * w t * piSkew n p (L s) (L t) (R s) (R t)| ≤
      c * √(n / p) + c ^ 2 * Fintype.card k * (Fintype.card k + 1) / (4 * βs) := by
  have hbm : 0 < β * m := mul_pos hβ hm
  have hB := skewdec_bound (R := R) hw hw0 hn hp (by positivity) hSig
  have hnn : ∀ A : S → Matrix k k ℝ, 0 ≤ trCov w A A := fun A =>
    sum_nonneg fun s _ => mul_nonneg (hw0 s) (frob_self_nonneg _)
  have hV : √(trCov w (fun s => Arot n (wmean w L) (L s)) (fun s => Arot n (wmean w L) (L s)) *
      trCov w (fun s => Arot p (wmean w R) (R s)) (fun s => Arot p (wmean w R) (R s))) ≤ c / (β * m) := by
    calc _ ≤ √((c / (β * m)) * (c / (β * m))) :=
          sqrt_le_sqrt (mul_le_mul hVL hVR (hnn _) (by positivity))
      _ = c / (β * m) := sqrt_mul_self (by positivity)
  have hT0 : 0 ≤ ∑ s, w s * frob (R s - wmean w R) (R s - wmean w R) :=
    sum_nonneg fun s _ => mul_nonneg (hw0 s) (frob_self_nonneg _)
  have hk : (0 : ℝ) ≤ Fintype.card k := Nat.cast_nonneg _
  calc β * n * m / 2 * |∑ s, ∑ t, w s * w t * piSkew n p (L s) (L t) (R s) (R t)|
      = (β * m) * (n / 2 * |∑ s, ∑ t, w s * w t * piSkew n p (L s) (L t) (R s) (R t)|) := by ring
    _ ≤ (β * m) * (√(n / p) * (c / (β * m)) +
          (Fintype.card k + 1) / (4 * p) * (c / βs) * (c * Fintype.card k * p / (β * m))) := by
        refine mul_le_mul_of_nonneg_left (hB.trans (add_le_add ?_ ?_)) hbm.le
        · exact mul_le_mul_of_nonneg_left hV (sqrt_nonneg _)
        · exact mul_le_mul_of_nonneg_left hSR (by positivity)
    _ = _ := by field_simp

end FrozenCGMT.Static

end
