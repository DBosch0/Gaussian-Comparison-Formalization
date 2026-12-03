/-
Block-definite problems (Paper I, `thm:blockdef`): the case `κ = μ⁻¹` of `Frozen/Core`.

Abstract setting: a finite-dimensional inner-product space `E` (the variable `x = (L, R)`), and a standard Gaussian
vector `g ∈ ℝ^{N+1}`; see `Frozen/Core`.
Paper I is the case where the coordinates `c = (i,j)` carry `M_c = p^{-1/2} E_ij`, `n_c = 0` (the matrix `X`),
and the remaining coordinates carry `M_c = 0`, `n_c = 𝒢(Q)^{1/2} e_c` (the field `ψ`).
`J = diag(I_min, -I_max)` encodes the min/max split.

* `BD`: the hypotheses. `BD.toModel`: the saddle point exists, is `C³`, and `‖H⁻¹‖ ≤ μ⁻¹`.
* `Model`: a `Core` together with these hypotheses.
-/
import FrozenCGMT.Frozen.Core

open RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Frozen

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The data and hypotheses of a block-definite frozen path. -/
structure BD (N : ℕ) extends Data E N where
  μ : ℝ
  hμ : 0 < μ
  J : E →L[ℝ] E
  hJ : ∀ z, ‖J z‖ ≤ ‖z‖
  hJJ : ∀ z, J (J z) = z
  /-- (A2): `𝒳` only couples min and max blocks. -/
  hJM : ∀ c w, ⟪J (M c w), w⟫ = 0
  /-- `S ∈ 𝒫`: the Onsager term is `⪰ 0` on min blocks and `⪯ 0` on max blocks. -/
  hJS : ∀ w, 0 ≤ ⟪J (S0 w), w⟫
  /-- (A3): `∇²f` is block-definite with constant `μ`. -/
  hJf : ∀ z w, μ * ‖w‖ ^ 2 ≤ ⟪J (fderiv ℝ gf z w), w⟫

/-- A block-definite frozen path, with its saddle point. -/
structure Model (N : ℕ) extends Core E N where
  μ : ℝ
  hμ : 0 < μ
  J : E →L[ℝ] E
  hJ : ∀ z, ‖J z‖ ≤ ‖z‖
  hJJ : ∀ z, J (J z) = z
  hJM : ∀ c w, ⟪J (M c w), w⟫ = 0
  hJS : ∀ w, 0 ≤ ⟪J (S0 w), w⟫
  hJf : ∀ z w, μ * ‖w‖ ^ 2 ≤ ⟪J (fderiv ℝ gf z w), w⟫

variable {E} {N : ℕ}

namespace BD

variable (m : BD E N)

/-- Block-definiteness of the Hessian along the whole path (`thm:blockdef`). -/
lemma Hop_pos (θ : Par N) (x w : E) : m.μ * ‖w‖ ^ 2 ≤ ⟪m.J (m.Hop θ x w), w⟫ := by
  rw [Data.Hop_apply, map_add, map_add, map_sum, inner_add_left, inner_add_left, sum_inner]
  simp only [map_smul, inner_smul_left, m.hJM, mul_zero, Finset.sum_const_zero, zero_add,
    RCLike.conj_to_real]
  have := m.hJf x w
  have := m.hJS w
  nlinarith [sq_nonneg θ.2.1]

/-- `‖H w‖ ≥ μ‖w‖`. -/
lemma Hop_norm_ge (θ : Par N) (x w : E) : m.μ * ‖w‖ ≤ ‖m.Hop θ x w‖ := by
  have h1 := m.Hop_pos θ x w
  have h2 := real_inner_le_norm (m.J (m.Hop θ x w)) w
  have h3 := m.hJ (m.Hop θ x w)
  rcases (norm_nonneg w).lt_or_eq with hw | hw
  · have : m.μ * ‖w‖ * ‖w‖ ≤ ‖m.Hop θ x w‖ * ‖w‖ := by nlinarith [norm_nonneg w]
    exact le_of_mul_le_mul_right this hw
  · rw [← hw]; simp

/-- If `H y = z` then `‖y‖ ≤ ‖z‖/μ`. -/
lemma norm_le_of_Hop (θ : Par N) (x : E) {y z : E} (h : m.Hop θ x y = z) : ‖y‖ ≤ ‖z‖ / m.μ := by
  rw [le_div_iff₀ m.hμ, mul_comm, ← h]; exact m.Hop_norm_ge θ x y

lemma Hop_injective (θ : Par N) (x : E) : Function.Injective (m.Hop θ x) := fun v w h => by
  have := m.norm_le_of_Hop θ x (y := v - w) (z := 0) (by rw [map_sub, h, sub_self])
  rw [norm_zero, zero_div] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

lemma Hop_invertible (θ : Par N) (x : E) : (m.Hop θ x).IsInvertible :=
  isInvertible_of_injective (m.Hop_injective θ x)

/-- The sign-corrected gradient whose zero is the saddle point. -/
noncomputable def Gmap (q : Par N × E) : E := m.J (m.gradΩ q.1 q.2)

lemma contDiff_Gmap : ContDiff ℝ 3 m.Gmap := m.J.contDiff.comp m.contDiff_gradΩ

lemma pdx_Gmap (θ : Par N) (x : E) : pdx m.Gmap θ x = m.J ∘L m.Hop θ x := by
  have h1 := hasFDerivAt_slice (m.contDiff_Gmap.differentiable (by norm_num)) θ x
  have h2 : HasFDerivAt (fun z => m.Gmap (θ, z)) (m.J ∘L m.Hop θ x) x :=
    m.J.hasFDerivAt.comp x (m.hasFDerivAt_gradΩ θ x)
  exact h1.unique h2

lemma Gmap_pos (θ : Par N) (x w : E) : m.μ * ‖w‖ ^ 2 ≤ ⟪pdx m.Gmap θ x w, w⟫ := by
  rw [pdx_Gmap]; exact m.Hop_pos θ x w

/-- The saddle point `x(θ)`. -/
noncomputable def X (θ : Par N) : E :=
  Classical.choose (saddle_existsUnique m.hμ (m.contDiff_Gmap.differentiable (by norm_num))
    m.Gmap_pos θ).exists

lemma X_spec (θ : Par N) : m.gradΩ θ (m.X θ) = 0 ∧ ‖m.X θ‖ ≤ ‖m.Gmap (θ, 0)‖ / m.μ := by
  have := Classical.choose_spec (saddle_existsUnique m.hμ
    (m.contDiff_Gmap.differentiable (by norm_num)) m.Gmap_pos θ).exists
  refine ⟨?_, this.2⟩
  have h : m.J (m.gradΩ θ (m.X θ)) = 0 := this.1
  rw [← m.hJJ (m.gradΩ θ (m.X θ)), h, map_zero]

lemma Gmap_X (θ : Par N) : m.Gmap (θ, m.X θ) = 0 := by
  simp [Gmap, (m.X_spec θ).1]

/-- **`thm:blockdef`, `lem:deriv`**: the saddle point is `C³` in `θ = (a, b, g)`. -/
lemma contDiff_X : ContDiff ℝ 3 m.X :=
  (saddle_contDiff m.hμ m.contDiff_Gmap (by norm_num) m.Gmap_pos m.Gmap_X).1

lemma differentiable_X : Differentiable ℝ m.X := m.contDiff_X.differentiable (by norm_num)

/-- `‖x(θ)‖` grows at most quadratically in `θ = (a, b, g)`. -/
lemma pgX : Gauss.PolyGrowth (fun θ : Par N => ‖m.X θ‖) := by
  refine ⟨((∑ c, ‖m.nv c‖) + ‖m.gf 0‖) / m.μ, 2, fun θ => ?_⟩
  rw [abs_norm, div_mul_eq_mul_div]
  refine (m.X_spec θ).2.trans (div_le_div_of_nonneg_right ((m.hJ _).trans ?_) m.hμ.le)
  have e : m.gradΩ θ 0 = (∑ c, (θ.2.1 * θ.2.2 c) • m.nv c) + m.gf 0 := by simp [Data.gradΩ]
  rw [e]
  have hθ := norm_nonneg θ
  have hb : |θ.2.1| ≤ ‖θ‖ := (norm_fst_le θ.2).trans (norm_snd_le θ)
  have hg : ‖θ.2.2‖ ≤ ‖θ‖ := (norm_snd_le θ.2).trans (norm_snd_le θ)
  have h1 : ‖∑ c, (θ.2.1 * θ.2.2 c) • m.nv c‖ ≤ (1 + ‖θ‖) ^ 2 * ∑ c, ‖m.nv c‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [norm_smul, norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hc := (norm_le_pi_norm θ.2.2 c).trans hg
    nlinarith [mul_le_mul hb hc (norm_nonneg _) hθ]
  have h2 : 1 ≤ (1 + ‖θ‖) ^ 2 := one_le_pow₀ (by linarith)
  have h3 := norm_add_le (∑ c, (θ.2.1 * θ.2.2 c) • m.nv c) (m.gf 0)
  nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (m.gf 0))]

/-- **`thm:blockdef`**: a block-definite path is a `Core` with the bound `κ = μ⁻¹`. -/
noncomputable def toModel : Model E N where
  toData := m.toData
  X := m.X
  contDiff_X := m.contDiff_X
  gradΩ_X θ := (m.X_spec θ).1
  pgX := m.pgX
  κb _ := m.μ⁻¹
  κb_nonneg _ := inv_nonneg.2 m.hμ.le
  κb_cont := continuous_const
  pgκ := Gauss.polyGrowth_const _
  norm_le_Hop θ y := by rw [← div_eq_inv_mul]; exact m.norm_le_of_Hop θ _ rfl
  μ := m.μ
  hμ := m.hμ
  J := m.J
  hJ := m.hJ
  hJJ := m.hJJ
  hJM := m.hJM
  hJS := m.hJS
  hJf := m.hJf

end BD

namespace Model

variable (m : Model E N)

/-- The block-definite hypotheses of a model. -/
def toBD : BD E N := { m with }

lemma Hop_pos (θ : Par N) (x w : E) : m.μ * ‖w‖ ^ 2 ≤ ⟪m.J (m.Hop θ x w), w⟫ := m.toBD.Hop_pos θ x w

lemma Hop_norm_ge (θ : Par N) (x w : E) : m.μ * ‖w‖ ≤ ‖m.Hop θ x w‖ := m.toBD.Hop_norm_ge θ x w

/-- If `H y = z` then `‖y‖ ≤ ‖z‖/μ`. -/
lemma norm_le_of_Hop (θ : Par N) (x : E) {y z : E} (h : m.Hop θ x y = z) : ‖y‖ ≤ ‖z‖ / m.μ :=
  m.toBD.norm_le_of_Hop θ x h

lemma Hop_injective (θ : Par N) (x : E) : Function.Injective (m.Hop θ x) := m.toBD.Hop_injective θ x

lemma Hop_invertible (θ : Par N) (x : E) : (m.Hop θ x).IsInvertible := m.toBD.Hop_invertible θ x

lemma Hop_Hinv (θ : Par N) (x y : E) : m.Hop θ x (m.Hinv θ x y) = y := by
  have := ((m.Hop_invertible θ x).inverse_apply_eq (x := m.Hinv θ x y) (y := y)).1 rfl
  exact this.symm

lemma Hinv_eq_of (θ : Par N) (x : E) {y z : E} (h : m.Hop θ x y = z) : m.Hinv θ x z = y :=
  (m.Hop_invertible θ x).inverse_apply_eq.2 h.symm

lemma Hinv_sym (θ : Par N) (x v w : E) : ⟪m.Hinv θ x v, w⟫ = ⟪v, m.Hinv θ x w⟫ := by
  conv_lhs => rw [← m.Hop_Hinv θ x w]
  conv_rhs => rw [← m.Hop_Hinv θ x v]
  rw [m.Hop_sym]

/-- The sign-corrected gradient whose zero is the saddle point. -/
noncomputable def Gmap (q : Par N × E) : E := m.J (m.gradΩ q.1 q.2)

lemma contDiff_Gmap : ContDiff ℝ 3 m.Gmap := m.toBD.contDiff_Gmap

lemma Gmap_pos (θ : Par N) (x w : E) : m.μ * ‖w‖ ^ 2 ≤ ⟪pdx m.Gmap θ x w, w⟫ := m.toBD.Gmap_pos θ x w

lemma Gmap_X (θ : Par N) : m.Gmap (θ, m.X θ) = 0 := by simp [Gmap, m.gradΩ_X θ]

lemma X_spec (θ : Par N) : m.gradΩ θ (m.X θ) = 0 ∧ ‖m.X θ‖ ≤ ‖m.Gmap (θ, 0)‖ / m.μ := by
  refine ⟨m.gradΩ_X θ, ?_⟩
  have := strongMono_dist_le m.hμ (strongMono_slice (m.contDiff_Gmap.differentiable (by norm_num))
    m.Gmap_pos θ) (m.Gmap_X θ) 0
  rwa [sub_zero] at this

end Model

end FrozenCGMT.Frozen
