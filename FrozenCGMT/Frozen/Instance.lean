/-
**Instantiation**: the paper's couplings satisfy the hypotheses of `Frozen.Model`.

`x = (L, R)` lives in `EuclideanSpace ℝ ((Fin n × Fin k) ⊕ (Fin p × Fin k))`, with `x (inl (i,a)) = L_ia` and
`x (inr (j,a)) = R_ja`. `E_ij x = e_{L_i} ⊗ ρ_j + e_{R_j} ⊗ ℓ_i` (`eq:Z`). (A2): for a sign vector `σ` (`σ_a = 1` iff
column `a` of `L` is a min variable), `J` multiplies `L`-column `a` by `σ_a` and `R`-column `a` by `-σ_a`.
We prove `E_ij` is symmetric, `⟪J E_ij w, w⟫ = 0`, `J² = I`, `‖J z‖ = ‖z‖`, and
`Σ_ij X_ij ½⟪E_ij x, x⟫ = tr(LᵀXR)`.
-/
import FrozenCGMT.Frozen.V

open RealInnerProductSpace

namespace FrozenCGMT.Frozen.Inst

variable {n p k : ℕ}

/-- Index set of `x = (L, R)`. -/
abbrev Ix (n p k : ℕ) := (Fin n × Fin k) ⊕ (Fin p × Fin k)

/-- The variable space. -/
abbrev Sp (n p k : ℕ) := EuclideanSpace ℝ (Ix n p k)

/-- `E_ij` as a function. -/
def Efun (i : Fin n) (j : Fin p) (w : Ix n p k → ℝ) : Ix n p k → ℝ
  | .inl (i', a) => if i' = i then w (.inr (j, a)) else 0
  | .inr (j', a) => if j' = j then w (.inl (i, a)) else 0

/-- `E_ij` as a continuous linear map. -/
noncomputable def Emap (i : Fin n) (j : Fin p) : Sp n p k →L[ℝ] Sp n p k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 (Efun i j (fun t => w t))
      map_add' := fun v w => by
        ext t; rcases t with ⟨i', a⟩ | ⟨j', a⟩ <;> simp [Efun] <;> split_ifs <;> simp
      map_smul' := fun c w => by
        ext t; rcases t with ⟨i', a⟩ | ⟨j', a⟩ <;> simp [Efun] <;> split_ifs <;> simp }

lemma Emap_apply_inl (i : Fin n) (j : Fin p) (w : Sp n p k) (i' : Fin n) (a : Fin k) :
    Emap i j w (.inl (i', a)) = if i' = i then w (.inr (j, a)) else 0 := rfl

lemma Emap_apply_inr (i : Fin n) (j : Fin p) (w : Sp n p k) (j' : Fin p) (a : Fin k) :
    Emap i j w (.inr (j', a)) = if j' = j then w (.inl (i, a)) else 0 := rfl

lemma inner_eq_sum (v w : Sp n p k) :
    ⟪v, w⟫ = (∑ i, ∑ a, v (.inl (i, a)) * w (.inl (i, a))) +
      ∑ j, ∑ a, v (.inr (j, a)) * w (.inr (j, a)) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, conj_trivial]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- `⟪E_ij v, w⟫ = Σ_a (ρ_j(v)·ℓ_i(w) + ℓ_i(v)·ρ_j(w))`. -/
lemma inner_Emap (i : Fin n) (j : Fin p) (v w : Sp n p k) :
    ⟪Emap i j v, w⟫ = ∑ a, (v (.inr (j, a)) * w (.inl (i, a)) + v (.inl (i, a)) * w (.inr (j, a))) := by
  rw [inner_eq_sum]
  simp only [Emap_apply_inl, Emap_apply_inr, ite_mul, zero_mul]
  rw [Finset.sum_comm (f := fun i' a => if i' = i then _ else _),
    Finset.sum_comm (f := fun j' a => if j' = j then _ else _)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_add_distrib]

/-- `E_ij` is symmetric. -/
lemma Emap_symm (i : Fin n) (j : Fin p) (v w : Sp n p k) :
    ⟪Emap i j v, w⟫ = ⟪v, Emap i j w⟫ := by
  rw [real_inner_comm (Emap i j w) v, inner_Emap, inner_Emap]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `J = diag(σ on L-columns, -σ on R-columns)`. -/
def Jfun (σ : Fin k → ℝ) (w : Ix n p k → ℝ) : Ix n p k → ℝ
  | .inl (i, a) => σ a * w (.inl (i, a))
  | .inr (j, a) => -σ a * w (.inr (j, a))

noncomputable def Jmap (σ : Fin k → ℝ) : Sp n p k →L[ℝ] Sp n p k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 (Jfun σ (fun t => w t))
      map_add' := fun v w => by ext t; rcases t with ⟨i, a⟩ | ⟨j, a⟩ <;> simp [Jfun] <;> ring
      map_smul' := fun c w => by ext t; rcases t with ⟨i, a⟩ | ⟨j, a⟩ <;> simp [Jfun] <;> ring }

lemma Jmap_apply_inl (σ : Fin k → ℝ) (w : Sp n p k) (i : Fin n) (a : Fin k) :
    Jmap σ w (.inl (i, a)) = σ a * w (.inl (i, a)) := rfl

lemma Jmap_apply_inr (σ : Fin k → ℝ) (w : Sp n p k) (j : Fin p) (a : Fin k) :
    Jmap σ w (.inr (j, a)) = -σ a * w (.inr (j, a)) := rfl

section Signs

variable {σ : Fin k → ℝ} (hσ : ∀ a, σ a = 1 ∨ σ a = -1)
include hσ

lemma sq_σ (a : Fin k) : σ a * σ a = 1 := by rcases hσ a with h | h <;> rw [h] <;> norm_num

/-- `J² = I`. -/
lemma Jmap_invol (z : Sp n p k) : Jmap σ (Jmap σ z) = z := by
  ext t; rcases t with ⟨i, a⟩ | ⟨j, a⟩
  · rw [Jmap_apply_inl, Jmap_apply_inl, ← mul_assoc, sq_σ hσ, one_mul]
  · rw [Jmap_apply_inr, Jmap_apply_inr, ← mul_assoc, neg_mul_neg, sq_σ hσ, one_mul]

/-- `J` is an isometry. -/
lemma Jmap_norm (z : Sp n p k) : ‖Jmap σ z‖ = ‖z‖ := by
  have h : ⟪Jmap σ z, Jmap σ z⟫ = ⟪z, z⟫ := by
    rw [inner_eq_sum, inner_eq_sum]
    simp only [Jmap_apply_inl, Jmap_apply_inr]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun a _ => ?_
    · linear_combination (z (.inl (_, a)) * z (.inl (_, a))) * sq_σ hσ a
    · linear_combination (z (.inr (_, a)) * z (.inr (_, a))) * sq_σ hσ a
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

omit hσ in
/-- **(A2)**: `𝒳` couples only min with max variables, `⟪J E_ij w, w⟫ = 0`. -/
lemma inner_J_Emap (i : Fin n) (j : Fin p) (w : Sp n p k) : ⟪Jmap σ (Emap i j w), w⟫ = 0 := by
  rw [inner_eq_sum]
  simp only [Jmap_apply_inl, Jmap_apply_inr, Emap_apply_inl, Emap_apply_inr, mul_ite, mul_zero,
    ite_mul, zero_mul]
  rw [Finset.sum_comm (f := fun i' a => if i' = i then _ else _),
    Finset.sum_comm (f := fun j' a => if j' = j then _ else _)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun a _ => by ring

omit hσ in
/-- **`eq:Z`**: `Σ_ij X_ij ½⟪E_ij x, x⟫ = Σ_ija L_ia X_ij R_ja = tr(LᵀXR)`. -/
lemma Z_eq (X : Matrix (Fin n) (Fin p) ℝ) (x : Sp n p k) :
    ∑ i, ∑ j, X i j * (⟪Emap i j x, x⟫ / 2) =
      ∑ i, ∑ j, ∑ a, x (.inl (i, a)) * X i j * x (.inr (j, a)) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inner_Emap, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring


end Signs

/-! ### The concrete frozen model

Gaussian coordinates are indexed by `Fin (N+1) ≃ (Fin n × Fin p) ⊕ Fin q`: `inl (i,j)` is `√p X_ij`
(so `X_ij ~ N(0,1/p)` and `M_c = p^{-1/2} E_ij`), and `inr r` is the `r`-th coordinate of a standard
Gaussian `ζ` with `ψ = Σ_r ζ_r w_r` (any centred Gaussian `ψ` independent of `X`). -/

section Concrete

variable {N q : ℕ} (e : Fin (N + 1) ≃ (Fin n × Fin p) ⊕ Fin q) (w : Fin q → Sp n p k)

/-- `M_c`. -/
noncomputable def Mc (c : Fin (N + 1)) : Sp n p k →L[ℝ] Sp n p k :=
  match e c with
  | .inl (i, j) => (Real.sqrt p)⁻¹ • Emap i j
  | .inr _ => 0

/-- `n_c`. -/
noncomputable def nc (c : Fin (N + 1)) : Sp n p k :=
  match e c with
  | .inl _ => 0
  | .inr r => w r

lemma Mc_inl {c : Fin (N + 1)} {i j} (h : e c = .inl (i, j)) :
    Mc (k := k) e c = (Real.sqrt p)⁻¹ • Emap i j := by simp [Mc, h]
lemma Mc_inr {c : Fin (N + 1)} {r} (h : e c = .inr r) : Mc (k := k) e c = 0 := by simp [Mc, h]
lemma nc_inl {c : Fin (N + 1)} {i j} (h : e c = .inl (i, j)) : nc e w c = 0 := by simp [nc, h]
lemma nc_inr {c : Fin (N + 1)} {r} (h : e c = .inr r) : nc e w c = w r := by simp [nc, h]

/-- Data of the paper's model: `f`, `𝒮₀`, `μ`, the signs `σ` of (A2), and the hypotheses of `rem:ibp-hyp`. -/
structure Data (n p k q : ℕ) where
  σ : Fin k → ℝ
  hσ : ∀ a, σ a = 1 ∨ σ a = -1
  μ : ℝ
  hμ : 0 < μ
  S0 : Sp n p k →L[ℝ] Sp n p k
  gf : Sp n p k → Sp n p k
  hgf : ContDiff ℝ 3 gf
  hJS : ∀ v, 0 ≤ ⟪Jmap σ (S0 v), v⟫
  hJf : ∀ z v, μ * ‖v‖ ^ 2 ≤ ⟪Jmap σ (fderiv ℝ gf z v), v⟫
  symS : ∀ u v, ⟪S0 u, v⟫ = ⟪u, S0 v⟫
  symf : ∀ z u v, ⟪fderiv ℝ gf z u, v⟫ = ⟪u, fderiv ℝ gf z v⟫
  g3 : Gauss.PolyGrowth (fun z => ‖fderiv ℝ (fderiv ℝ gf) z‖)

variable (D : Data n p k q)

/-- **Instantiation**: the paper's problem is a `Frozen.Model`. -/
noncomputable def model : Model (Sp n p k) N := BD.toModel {
  μ := D.μ
  hμ := D.hμ
  J := Jmap D.σ
  M := Mc e
  nv := nc e w
  S0 := D.S0
  gf := D.gf
  hgf := D.hgf
  hJ z := (Jmap_norm D.hσ z).le
  hJJ := Jmap_invol D.hσ
  hJM c v := by
    rcases h : e c with ⟨i, j⟩ | r
    · rw [Mc_inl e h, ContinuousLinearMap.smul_apply, map_smul, real_inner_smul_left, inner_J_Emap,
        mul_zero]
    · rw [Mc_inr e h]; simp
  hJS := D.hJS
  hJf := D.hJf
  symM c u v := by
    rcases h : e c with ⟨i, j⟩ | r
    · rw [Mc_inl e h, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
        real_inner_smul_left, real_inner_smul_right, Emap_symm]
    · rw [Mc_inr e h]; simp
  symS := D.symS
  symf := D.symf
  split c := by
    rcases h : e c with ⟨i, j⟩ | r
    · exact Or.inr (nc_inl e w h)
    · exact Or.inl (Mc_inr e h)
  g3 := D.g3 }

/-- The Gaussian matrix `X_ij = p^{-1/2} g_{e⁻¹(i,j)}` and the source `ψ = Σ_r g_{e⁻¹ r} w_r`. -/
noncomputable def Xmat (g : Fin (N + 1) → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  fun i j => (Real.sqrt p)⁻¹ * g (e.symm (.inl (i, j)))

noncomputable def psi (g : Fin (N + 1) → ℝ) : Sp n p k := ∑ r, g (e.symm (.inr r)) • w r

/-- **The frozen objective is the paper's**: at `θ = (√s, √(1-s), g)`,
`Ω_θ(x) = √s tr(LᵀXR) + √(1-s) ⟪ψ, x⟫ + f(x) + (1-s) ½⟪𝒮₀x, x⟫`. -/
theorem Ω_eq (f : Sp n p k → ℝ) (θ : Par N) (x : Sp n p k) :
    (model e w D).Ω f θ x =
      θ.1 * (∑ i, ∑ j, ∑ a, x (.inl (i, a)) * Xmat e θ.2.2 i j * x (.inr (j, a))) +
        θ.2.1 * ⟪psi e w θ.2.2, x⟫ + f x + θ.2.1 ^ 2 * (⟪D.S0 x, x⟫ / 2) := by
  have h1 : ∑ c, (θ.1 * θ.2.2 c) * (⟪Mc (k := k) e c x, x⟫ / 2) =
      θ.1 * (∑ i, ∑ j, ∑ a, x (.inl (i, a)) * Xmat e θ.2.2 i j * x (.inr (j, a))) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Mc_inl e (Equiv.apply_symm_apply e _), Mc_inr e (Equiv.apply_symm_apply e _),
      ContinuousLinearMap.zero_apply, inner_zero_left, zero_div, mul_zero, Finset.sum_const_zero,
      add_zero, ContinuousLinearMap.smul_apply, real_inner_smul_left]
    rw [← Z_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Xmat]; ring
  have h2 : ∑ c, (θ.2.1 * θ.2.2 c) * ⟪nc e w c, x⟫ = θ.2.1 * ⟪psi e w θ.2.2, x⟫ := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, psi, sum_inner, Finset.mul_sum]
    simp only [nc_inl e w (Equiv.apply_symm_apply e _), nc_inr e w (Equiv.apply_symm_apply e _),
      inner_zero_left, mul_zero, Finset.sum_const_zero, zero_add, real_inner_smul_left]
    refine Finset.sum_congr rfl fun r _ => by ring
  simp only [Core.Ω, model, BD.toModel]
  rw [h1, h2]

end Concrete

end FrozenCGMT.Frozen.Inst
