/-
The frozen path without block-definiteness (Paper I, `def:frozen`, `lem:deriv`; `thm:nonconvex`, Steps 1 and 4).

* `Data`: the coefficients. With `θ = (a, b, g)`, `a = √s`, `b = √(1-s)`,
  `∇Ω_θ(x) = a 𝒳(g) x + b ψ(g) + ∇f(x) + b² 𝒮₀ x`, with `𝒳(g) = Σ_c g_c M_c` and `ψ(g) = Σ_c g_c n_c`.
* `Core`: a `C³` family `X θ` of stationary points of polynomial growth, at which
  `‖y‖ ≤ κ(θ)‖H y‖` with `κ` continuous of polynomial growth. So `‖H⁻¹‖ ≤ κ(θ)`, a *random* bound.

The identities `prop:O1`, `prop:O2`, `prop:V`, their integrated forms and the Poincaré inequalities are proved for
`Core`. The block-definite problems (`Frozen/Model`) are the case `κ = μ⁻¹`; causal (MSR) problems have
`κ` polynomial in `‖X‖`.
-/
import FrozenCGMT.SaddleSmooth
import FrozenCGMT.Gaussian.Correlated

open RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Frozen

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Parameters `θ = (a, b, g)`. -/
abbrev Par (N : ℕ) := ℝ × ℝ × (Fin (N + 1) → ℝ)

/-- The coefficients of the frozen path. -/
structure Data (N : ℕ) where
  M : Fin (N + 1) → E →L[ℝ] E
  nv : Fin (N + 1) → E
  S0 : E →L[ℝ] E
  /-- `∇f` -/
  gf : E → E
  hgf : ContDiff ℝ 3 gf
  symM : ∀ c v w, ⟪M c v, w⟫ = ⟪v, M c w⟫
  symS : ∀ v w, ⟪S0 v, w⟫ = ⟪v, S0 w⟫
  symf : ∀ z v w, ⟪fderiv ℝ gf z v, w⟫ = ⟪v, fderiv ℝ gf z w⟫
  /-- `X` and `ψ` are independent: each Gaussian coordinate feeds only one of them. -/
  split : ∀ c, M c = 0 ∨ nv c = 0
  /-- Growth of `∇³f` (bounded in the paper; polynomial growth suffices here). -/
  g3 : Gauss.PolyGrowth (fun z => ‖fderiv ℝ (fderiv ℝ gf) z‖)

variable {E} {N : ℕ}

namespace Data

variable (m : Data E N)

/-- `∇Ω_θ(x)`. -/
noncomputable def gradΩ (θ : Par N) (x : E) : E :=
  (∑ c, (θ.1 * θ.2.2 c) • m.M c x) + (∑ c, (θ.2.1 * θ.2.2 c) • m.nv c) + m.gf x + θ.2.1 ^ 2 • m.S0 x

/-- The Hessian `H = a𝒳 + ∇²f(x) + b²𝒮₀`. -/
noncomputable def Hop (θ : Par N) (x : E) : E →L[ℝ] E :=
  (∑ c, (θ.1 * θ.2.2 c) • m.M c) + fderiv ℝ m.gf x + θ.2.1 ^ 2 • m.S0

lemma hgf1 : Differentiable ℝ m.gf := m.hgf.differentiable (by norm_num)

lemma Hop_apply (θ : Par N) (x w : E) :
    m.Hop θ x w = (∑ c, (θ.1 * θ.2.2 c) • m.M c w) + fderiv ℝ m.gf x w + θ.2.1 ^ 2 • m.S0 w := by
  simp [Hop]

lemma hasFDerivAt_gradΩ (θ : Par N) (x : E) : HasFDerivAt (m.gradΩ θ) (m.Hop θ x) x := by
  have h1 : HasFDerivAt (fun x => ∑ c, (θ.1 * θ.2.2 c) • m.M c x)
      (∑ c, (θ.1 * θ.2.2 c) • m.M c) x := by
    have := HasFDerivAt.fun_sum (u := Finset.univ) (A := fun c x => (θ.1 * θ.2.2 c) • m.M c x)
      (A' := fun c => (θ.1 * θ.2.2 c) • m.M c) (x := x)
      fun c _ => ((m.M c).hasFDerivAt (x := x)).const_smul (θ.1 * θ.2.2 c : ℝ)
    exact this
  have h2 : HasFDerivAt (fun x => θ.2.1 ^ 2 • m.S0 x) (θ.2.1 ^ 2 • m.S0) x :=
    (m.S0.hasFDerivAt (x := x)).const_smul (θ.2.1 ^ 2 : ℝ)
  have := ((h1.add_const (∑ c, (θ.2.1 * θ.2.2 c) • m.nv c)).add (m.hgf1 x).hasFDerivAt).add h2
  exact this

lemma contDiff_gradΩ : ContDiff ℝ 3 (fun q : Par N × E => m.gradΩ q.1 q.2) := by
  unfold gradΩ
  have h1 : ContDiff ℝ 3 (fun q : Par N × E => m.gf q.2) := m.hgf.comp contDiff_snd
  have hc : ∀ c, ContDiff ℝ 3 (fun q : Par N × E => q.1.2.2 c) := fun c =>
    by fun_prop
  refine ((ContDiff.sum fun c _ => ?_).add (ContDiff.sum fun c _ => ?_) |>.add h1).add ?_
  · exact (contDiff_fst.fst.mul (hc c)).smul ((m.M c).contDiff.comp contDiff_snd)
  · exact (contDiff_fst.snd.fst.mul (hc c)).smul contDiff_const
  · exact (contDiff_fst.snd.fst.pow 2).smul (m.S0.contDiff.comp contDiff_snd)

lemma Hop_sym (θ : Par N) (x v w : E) : ⟪m.Hop θ x v, w⟫ = ⟪v, m.Hop θ x w⟫ := by
  simp only [Hop_apply, inner_add_left, inner_add_right, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, m.symM, m.symS, m.symf, RCLike.conj_to_real]

/-- `∂_θ ∇Ω_θ(x) · v`. -/
noncomputable def dPar (θ : Par N) (x : E) (v : Par N) : E :=
  (∑ c, (v.1 * θ.2.2 c + θ.1 * v.2.2 c) • m.M c x) +
    (∑ c, (v.2.1 * θ.2.2 c + θ.2.1 * v.2.2 c) • m.nv c) + (2 * θ.2.1 * v.2.1) • m.S0 x

/-- `∂_θ H · v` along a curve with `ẋ = w`. -/
noncomputable def dHop (θ : Par N) (x : E) (v : Par N) (w : E) : E →L[ℝ] E :=
  (∑ c, (v.1 * θ.2.2 c + θ.1 * v.2.2 c) • m.M c) + fderiv ℝ (fderiv ℝ m.gf) x w +
    (2 * θ.2.1 * v.2.1) • m.S0

section Curves

variable {γ : ℝ → Par N} {γ' : Par N} {t₀ : ℝ}

lemma comps (hγ : HasDerivAt γ γ' t₀) :
    HasDerivAt (fun t => (γ t).1) γ'.1 t₀ ∧ HasDerivAt (fun t => (γ t).2.1) γ'.2.1 t₀ ∧
      ∀ c, HasDerivAt (fun t => (γ t).2.2 c) (γ'.2.2 c) t₀ := by
  refine ⟨?_, ?_, fun c => ?_⟩
  · exact (hasFDerivAt_fst).comp_hasDerivAt t₀ hγ
  · exact ((hasFDerivAt_fst).comp_hasDerivAt t₀ ((hasFDerivAt_snd).comp_hasDerivAt t₀ hγ))
  · have h2 := (hasFDerivAt_snd).comp_hasDerivAt t₀ ((hasFDerivAt_snd).comp_hasDerivAt t₀ hγ)
    exact (hasFDerivAt_apply c _).comp_hasDerivAt t₀ h2

/-- Derivative of `∇Ω` along a curve `(γ(t), y(t))`. -/
lemma hasDerivAt_gradΩ_curve (hγ : HasDerivAt γ γ' t₀) {y : ℝ → E} {y' : E}
    (hy : HasDerivAt y y' t₀) :
    HasDerivAt (fun t => m.gradΩ (γ t) (y t))
      (m.dPar (γ t₀) (y t₀) γ' + m.Hop (γ t₀) (y t₀) y') t₀ := by
  obtain ⟨ha, hb, hg⟩ := comps hγ
  unfold gradΩ
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun c _ =>
    ((ha.mul (hg c)).smul (((m.M c).hasFDerivAt).comp_hasDerivAt t₀ hy))
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun c _ =>
    ((hb.mul (hg c)).smul_const (m.nv c))
  have h3 := (m.hgf1 (y t₀)).hasFDerivAt.comp_hasDerivAt t₀ hy
  have h4 := (hb.pow 2).smul ((m.S0.hasFDerivAt).comp_hasDerivAt t₀ hy)
  convert ((h1.add h2).add h3).add h4 using 1
  · funext t; simp only [Pi.add_apply, Pi.smul_apply', Pi.mul_apply,
      Function.comp_apply, Pi.pow_apply, mul_smul]
  · simp only [dPar, Hop_apply, Function.comp_def]
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_add_distrib]
    norm_num
    abel

/-- Derivative of `H` along a curve `(γ(t), y(t))`. -/
lemma hasDerivAt_Hop_curve (hγ : HasDerivAt γ γ' t₀) {y : ℝ → E} {y' : E}
    (hy : HasDerivAt y y' t₀) :
    HasDerivAt (fun t => m.Hop (γ t) (y t)) (m.dHop (γ t₀) (y t₀) γ' y') t₀ := by
  obtain ⟨ha, hb, hg⟩ := comps hγ
  unfold Hop dHop
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun c _ => ((ha.mul (hg c)).smul_const (m.M c))
  have hd2 : Differentiable ℝ (fderiv ℝ m.gf) :=
    (m.hgf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have h3 := (hd2 (y t₀)).hasFDerivAt.comp_hasDerivAt t₀ hy
  have h4 := (hb.pow 2).smul_const m.S0
  convert (h1.add h3).add h4 using 1
  · rfl
  · norm_num

end Curves

end Data

variable (E) in
/-- A frozen path with a smooth family of stationary points and an invertible Hessian there. -/
structure Core (N : ℕ) extends Data E N where
  /-- The stationary point `x(θ)`. -/
  X : Par N → E
  contDiff_X : ContDiff ℝ 3 X
  gradΩ_X : ∀ θ, toData.gradΩ θ (X θ) = 0
  pgX : Gauss.PolyGrowth (fun θ => ‖X θ‖)
  /-- The bound on `‖H⁻¹‖` at the stationary point. -/
  κb : Par N → ℝ
  κb_nonneg : ∀ θ, 0 ≤ κb θ
  κb_cont : Continuous κb
  pgκ : Gauss.PolyGrowth κb
  norm_le_Hop : ∀ θ y, ‖y‖ ≤ κb θ * ‖toData.Hop θ (X θ) y‖

namespace Core

variable (m : Core E N)

lemma differentiable_X : Differentiable ℝ m.X := m.contDiff_X.differentiable (by norm_num)

/-- If `H y = z` then `‖y‖ ≤ κ‖z‖`. -/
lemma norm_le_κ (θ : Par N) {y z : E} (h : m.Hop θ (m.X θ) y = z) : ‖y‖ ≤ m.κb θ * ‖z‖ := by
  rw [← h]; exact m.norm_le_Hop θ y

lemma HopX_injective (θ : Par N) : Function.Injective (m.Hop θ (m.X θ)) := fun v w h => by
  have := m.norm_le_κ θ (y := v - w) (z := 0) (by rw [map_sub, h, sub_self])
  rw [norm_zero, mul_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

lemma HopX_invertible (θ : Par N) : (m.Hop θ (m.X θ)).IsInvertible :=
  isInvertible_of_injective (m.HopX_injective θ)

/-- `H⁻¹`. -/
noncomputable def Hinv (θ : Par N) (x : E) : E →L[ℝ] E := (m.Hop θ x).inverse

lemma Hop_HinvX (θ : Par N) (y : E) : m.Hop θ (m.X θ) (m.Hinv θ (m.X θ) y) = y := by
  have := ((m.HopX_invertible θ).inverse_apply_eq (x := m.Hinv θ (m.X θ) y) (y := y)).1 rfl
  exact this.symm

lemma HinvX_eq_of (θ : Par N) {y z : E} (h : m.Hop θ (m.X θ) y = z) : m.Hinv θ (m.X θ) z = y :=
  (m.HopX_invertible θ).inverse_apply_eq.2 h.symm

lemma HinvX_sym (θ : Par N) (v w : E) : ⟪m.Hinv θ (m.X θ) v, w⟫ = ⟪v, m.Hinv θ (m.X θ) w⟫ := by
  conv_lhs => rw [← m.Hop_HinvX θ w]
  conv_rhs => rw [← m.Hop_HinvX θ v]
  rw [m.Hop_sym]

section Curves

variable {γ : ℝ → Par N} {γ' : Par N} {t₀ : ℝ}

/-- **`lem:deriv`**: along any curve, `H ẋ = -∂_θ∇Ω · γ'`. -/
lemma Hop_DX (hγ : HasDerivAt γ γ' t₀) :
    m.Hop (γ t₀) (m.X (γ t₀)) (fderiv ℝ m.X (γ t₀) γ') = -m.dPar (γ t₀) (m.X (γ t₀)) γ' := by
  have hy := (m.differentiable_X (γ t₀)).hasFDerivAt.comp_hasDerivAt t₀ hγ
  have h := m.hasDerivAt_gradΩ_curve hγ hy
  have h0 : (fun t => m.gradΩ (γ t) ((m.X ∘ γ) t)) = fun _ => 0 := by
    funext t; exact m.gradΩ_X (γ t)
  rw [h0] at h
  have := h.unique (hasDerivAt_const t₀ (0 : E))
  simp only [Function.comp_apply] at this
  exact eq_neg_of_add_eq_zero_right this

end Curves

/-- `H` at the saddle point, as a function of `θ`. -/
noncomputable def HX (θ : Par N) : E →L[ℝ] E := m.Hop θ (m.X θ)

lemma contDiff_HX : ContDiff ℝ 2 m.HX := by
  unfold HX Data.Hop
  have hc : ∀ c, ContDiff ℝ 2 (fun θ : Par N => θ.2.2 c) := fun c => by fun_prop
  refine ((ContDiff.sum fun c _ => ((contDiff_fst.mul (hc c)).smul contDiff_const)).add
    ((m.hgf.fderiv_right (m := 2) (by norm_num)).comp (m.contDiff_X.of_le (by norm_num)))).add
    ((contDiff_snd.fst.pow 2).smul contDiff_const)

end Core

/-- An observable `Φ` with gradient `gΦ` (`prop:O1`: `Φ ∈ C²` of polynomial growth). -/
structure Obs (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  Φ : E → ℝ
  gΦ : E → E
  hΦ : ∀ z, HasFDerivAt Φ (innerSL ℝ (gΦ z)) z
  hgΦ : ContDiff ℝ 1 gΦ
  p0 : Gauss.PolyGrowth Φ
  p1 : Gauss.PolyGrowth (fun z => ‖gΦ z‖)
  p2 : Gauss.PolyGrowth (fun z => ‖fderiv ℝ gΦ z‖)

namespace Core

variable (m : Core E N) (o : Obs E)

/-- `u(θ) = H⁻¹ ∇Φ(x(θ))`. -/
noncomputable def U (θ : Par N) : E := m.Hinv θ (m.X θ) (o.gΦ (m.X θ))

lemma U_spec (θ : Par N) : m.HX θ (m.U o θ) = o.gΦ (m.X θ) := m.Hop_HinvX θ _

lemma contDiff_U : ContDiff ℝ 1 (m.U o) := by
  have h : ContDiff ℝ 1 (fun θ => (m.HX θ).inverse) := contDiff_iff_contDiffAt.2 fun θ =>
    (m.HopX_invertible θ).contDiffAt_map_inverse.comp θ
      (m.contDiff_HX.of_le (by norm_num)).contDiffAt
  exact h.clm_apply (o.hgΦ.comp (m.contDiff_X.of_le (by norm_num)))

lemma differentiable_U : Differentiable ℝ (m.U o) := (m.contDiff_U o).differentiable (by norm_num)

/-- Differentiating `H u = ∇Φ(x)` along a curve: `(∂H) u + H u̇ = ∇²Φ ẋ`. -/
lemma Hop_DU {γ : ℝ → Par N} {γ' : Par N} {t₀ : ℝ} (hγ : HasDerivAt γ γ' t₀) :
    m.dHop (γ t₀) (m.X (γ t₀)) γ' (fderiv ℝ m.X (γ t₀) γ') (m.U o (γ t₀)) +
      m.HX (γ t₀) (fderiv ℝ (m.U o) (γ t₀) γ') =
      fderiv ℝ o.gΦ (m.X (γ t₀)) (fderiv ℝ m.X (γ t₀) γ') := by
  have hx := (m.differentiable_X (γ t₀)).hasFDerivAt.comp_hasDerivAt t₀ hγ
  have hu := ((m.differentiable_U o) (γ t₀)).hasFDerivAt.comp_hasDerivAt t₀ hγ
  have hH := m.hasDerivAt_Hop_curve hγ hx
  have h1 := hH.clm_apply hu
  have h2 := ((o.hgΦ.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t₀ hx
  have h0 : (fun t => m.Hop (γ t) ((m.X ∘ γ) t) ((m.U o ∘ γ) t)) = fun t => o.gΦ ((m.X ∘ γ) t) := by
    funext t; exact m.U_spec o (γ t)
  rw [h0] at h1
  have := h1.unique h2
  simpa [HX, Function.comp_apply] using this

end Core

end FrozenCGMT.Frozen
