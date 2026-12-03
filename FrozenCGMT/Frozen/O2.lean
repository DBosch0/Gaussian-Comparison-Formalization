/-
**`prop:O2`**, the response identity, for the frozen path of `Frozen/Model`.

`Ψ(θ) = tr(Π H(θ)⁻¹)` with `H(θ) = ∇²Ω_θ(x(θ))`. Along the frozen path the `s`-derivative of `H` splits as
`Σ_c κ_c g_c ∂_{g_c}H - (𝒮₀ - ∇³f[H⁻¹𝒮₀x])`, with `κ_c = 1/(2s)` on `X`-coordinates and
`κ_c = -1/(2(1-s))` on `ψ`-coordinates. Gaussian integration by parts in each `g_c` then gives
`d/ds E Ψ = Σ_c κ_c E ∂²_{g_c}Ψ + E[tr(N𝒮₀) - tr(N∇³f[H⁻¹𝒮₀x])]`, `N = H⁻¹ΠH⁻¹`, and
`∂²_{g_c}Ψ = 2tr(N Ḣ_c H⁻¹ Ḣ_c) - tr(N(∇⁴f[ẋ_c,ẋ_c] + ∇³f[ẍ_c]))`.
-/
import FrozenCGMT.Frozen.Regs

open RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Frozen.Core

open Data

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (m : Core E N)

/-! ### The trace as a continuous linear functional -/

/-- `tr : (E →L E) →L ℝ`. -/
noncomputable def trLin : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
  (LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM (R := ℝ) (M := E) (N₃ := E) ℝ)

/-- `tr : (E →L E) →L ℝ`. -/
noncomputable def trL : (E →L[ℝ] E) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (trLin (E := E))

lemma trL_apply (A : E →L[ℝ] E) : trL A = LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) := rfl

lemma trL_comm (A B : E →L[ℝ] E) : trL (A ∘L B) = trL (B ∘L A) := by
  simp only [trL_apply, ContinuousLinearMap.coe_comp]
  exact LinearMap.trace_comp_comm' _ _

/-- `T := ‖tr‖`, the norm of the trace functional. -/
noncomputable def Tn : ℝ := ‖(trL : (E →L[ℝ] E) →L[ℝ] ℝ)‖

lemma Tn_nonneg : 0 ≤ Tn (E := E) := ContinuousLinearMap.opNorm_nonneg _

lemma abs_trL_le (A : E →L[ℝ] E) : |trL A| ≤ Tn (E := E) * ‖A‖ := by
  rw [← Real.norm_eq_abs]; exact (trL (E := E)).le_opNorm A

/-! ### The inverse Hessian along the path -/

/-- `H(θ)⁻¹`. -/
noncomputable def HiX (θ : Par N) : E →L[ℝ] E := (m.HX θ).inverse

lemma HiX_eq (θ : Par N) : m.HiX θ = m.Hinv θ (m.X θ) := rfl

lemma HX_comp_HiX (θ : Par N) : m.HX θ ∘L m.HiX θ = .id ℝ E :=
  ContinuousLinearMap.IsInvertible.self_comp_inverse (m.HopX_invertible θ)

lemma HiX_comp_HX (θ : Par N) : m.HiX θ ∘L m.HX θ = .id ℝ E :=
  ContinuousLinearMap.IsInvertible.inverse_comp_self (m.HopX_invertible θ)

lemma contDiff_HiX : ContDiff ℝ 2 m.HiX := by
  rw [contDiff_iff_contDiffAt]
  intro θ
  exact (m.HopX_invertible θ).contDiffAt_map_inverse.comp θ m.contDiff_HX.contDiffAt

lemma norm_HiX_le_κ (θ : Par N) : ‖m.HiX θ‖ ≤ m.κb θ :=
  ContinuousLinearMap.opNorm_le_bound _ (m.κb_nonneg θ) fun z => m.norm_le_κ θ (m.Hop_HinvX θ z)

/-- `d(H⁻¹) = -H⁻¹ (dH) H⁻¹` along a curve. -/
lemma hasDerivAt_HiX_curve {γ : ℝ → Par N} {t₀ : ℝ} {H' : E →L[ℝ] E}
    (hγ : DifferentiableAt ℝ γ t₀) (hH : HasDerivAt (fun t => m.HX (γ t)) H' t₀) :
    HasDerivAt (fun t => m.HiX (γ t))
      (-(m.HiX (γ t₀) ∘L H' ∘L m.HiX (γ t₀))) t₀ := by
  have hd : DifferentiableAt ℝ (fun t => m.HiX (γ t)) t₀ :=
    ((m.contDiff_HiX.differentiable (by norm_num)) _).comp t₀ hγ
  have h1 := hH.clm_comp hd.hasDerivAt
  have h2 : HasDerivAt (fun t => m.HX (γ t) ∘L m.HiX (γ t)) 0 t₀ := by
    have : (fun t => m.HX (γ t) ∘L m.HiX (γ t)) = fun _ => ContinuousLinearMap.id ℝ E :=
      funext fun t => m.HX_comp_HiX (γ t)
    rw [this]; exact hasDerivAt_const _ _
  have h3 := h1.unique h2
  convert hd.hasDerivAt using 1
  have : m.HiX (γ t₀) ∘L (H' ∘L m.HiX (γ t₀) + m.HX (γ t₀) ∘L deriv (fun t => m.HiX (γ t)) t₀) = 0 := by
    rw [h3]; simp
  rw [ContinuousLinearMap.comp_add] at this
  simp only [← ContinuousLinearMap.comp_assoc, m.HiX_comp_HX, ContinuousLinearMap.id_comp] at this
  rw [neg_eq_iff_add_eq_zero, ← ContinuousLinearMap.comp_assoc]
  exact this

/-- `dH` along a curve: `dHop θ x γ' (Dx γ')`. -/
lemma hasDerivAt_HX_curve {γ : ℝ → Par N} {γ' : Par N} {t₀ : ℝ} (hγ : HasDerivAt γ γ' t₀) :
    HasDerivAt (fun t => m.HX (γ t))
      (m.dHop (γ t₀) (m.X (γ t₀)) γ' (fderiv ℝ m.X (γ t₀) γ')) t₀ := by
  have hx := (m.differentiable_X _).hasFDerivAt.comp_hasDerivAt t₀ hγ
  exact m.hasDerivAt_Hop_curve hγ hx

/-! ### The observable and its `g_c`-derivatives -/

variable (P : E →L[ℝ] E)

/-- `Ψ(θ) = tr(P H⁻¹)` (`P` is the paper's `Π`). -/
noncomputable def Ψ (θ : Par N) : ℝ := trL (P ∘L m.HiX θ)

/-- `N = H⁻¹ Π H⁻¹`. -/
noncomputable def Nop (θ : Par N) : E →L[ℝ] E := m.HiX θ ∘L P ∘L m.HiX θ

/-- `-d Ψ = tr(N dH)` along a curve. -/
lemma hasDerivAt_Ψ_curve {γ : ℝ → Par N} {t₀ : ℝ} {H' : E →L[ℝ] E}
    (hγ : DifferentiableAt ℝ γ t₀) (hH : HasDerivAt (fun t => m.HX (γ t)) H' t₀) :
    HasDerivAt (fun t => m.Ψ P (γ t)) (-trL (m.Nop P (γ t₀) ∘L H')) t₀ := by
  have h := (m.hasDerivAt_HiX_curve hγ hH)
  have h2 := (trL (E := E)).hasFDerivAt.comp_hasDerivAt t₀
    ((hasDerivAt_const t₀ P).clm_comp h)
  convert h2 using 1
  · rfl
  simp only [ContinuousLinearMap.zero_comp, zero_add, ContinuousLinearMap.comp_neg, map_neg]
  congr 1
  rw [Nop, ← ContinuousLinearMap.comp_assoc, trL_comm]
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc, trL_comm]
  simp only [ContinuousLinearMap.comp_assoc]

/-- `∇³f(x)` and `∇⁴f(x)`. -/
noncomputable def D3 (x : E) : E →L[ℝ] E →L[ℝ] E := fderiv ℝ (fderiv ℝ m.gf) x
noncomputable def D4 (x : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E := fderiv ℝ m.D3 x

/-- `Ḣ_c = ∂_{g_c} H = a M_c + ∇³f[ẋ_c]`. -/
noncomputable def Hd (θ : Par N) (c : Fin (N + 1)) : E →L[ℝ] E :=
  m.dHop θ (m.X θ) (ec c) (m.xd θ c)

lemma Hd_eq (θ : Par N) (c : Fin (N + 1)) :
    m.Hd θ c = θ.1 • m.M c + fderiv ℝ (fderiv ℝ m.gf) (m.X θ) (m.xd θ c) := m.dHop_ec _ _ _ _

/-- `ẍ_c = ∂²_{g_c} x`. -/
noncomputable def xdd (θ : Par N) (c : Fin (N + 1)) : E :=
  fderiv ℝ (fun θ => m.xd θ c) θ (ec c)

/-- `∂_{g_c} Ψ = -tr(N Ḣ_c)`. -/
noncomputable def Ψd (θ : Par N) (c : Fin (N + 1)) : ℝ := -trL (m.Nop P θ ∘L m.Hd θ c)

/-- `∂²_{g_c} Ψ = 2 tr(N Ḣ_c H⁻¹ Ḣ_c) - tr(N (∇⁴f[ẋ_c, ẋ_c] + ∇³f[ẍ_c]))`. -/
noncomputable def Ψdd (θ : Par N) (c : Fin (N + 1)) : ℝ :=
  2 * trL (m.Nop P θ ∘L m.Hd θ c ∘L m.HiX θ ∘L m.Hd θ c) -
    trL (m.Nop P θ ∘L (m.D4 (m.X θ) (m.xd θ c) (m.xd θ c) + m.D3 (m.X θ) (m.xdd θ c)))

lemma hasDerivAt_line_HX (θ : Par N) (c : Fin (N + 1)) :
    HasDerivAt (fun t : ℝ => m.HX (θ + t • ec c)) (m.Hd θ c) 0 := by
  have := m.hasDerivAt_HX_curve (hasDerivAt_line' θ (ec c))
  simpa [Hd, xd] using this

lemma hasDerivAt_line_Ψ (θ : Par N) (c : Fin (N + 1)) :
    HasDerivAt (fun t : ℝ => m.Ψ P (θ + t • ec c)) (m.Ψd P θ c) 0 := by
  have := m.hasDerivAt_Ψ_curve P (hasDerivAt_line' θ (ec c)).differentiableAt
    (m.hasDerivAt_line_HX θ c)
  simpa [Ψd] using this

lemma contDiff_xd (c : Fin (N + 1)) : ContDiff ℝ 2 (fun θ => m.xd θ c) :=
  (m.contDiff_X.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const

lemma hasDerivAt_line_xd (θ : Par N) (c : Fin (N + 1)) :
    HasDerivAt (fun t : ℝ => m.xd (θ + t • ec c) c) (m.xdd θ c) 0 := by
  have h := (((m.contDiff_xd c).differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (hasDerivAt_line' θ (ec c))
  simp only [zero_smul, add_zero] at h
  exact h

/-- `H ẍ_c = -(a M_c ẋ_c + Ḣ_c ẋ_c)`. -/
lemma HX_xdd (θ : Par N) (c : Fin (N + 1)) :
    m.HX θ (m.xdd θ c) = -(θ.1 • m.M c (m.xd θ c) + m.Hd θ c (m.xd θ c)) := by
  have h1 := (m.hasDerivAt_line_HX θ c).clm_apply (m.hasDerivAt_line_xd θ c)
  have hx := (m.differentiable_X _).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_line' θ (ec c))
  have h2 : HasDerivAt (fun t : ℝ => m.HX (θ + t • ec c) (m.xd (θ + t • ec c) c))
      (-(θ.1 • m.M c (m.xd θ c))) 0 := by
    have e : (fun t : ℝ => m.HX (θ + t • ec c) (m.xd (θ + t • ec c) c)) =
        fun t => -((θ.1 • m.M c (m.X (θ + t • ec c))) + θ.2.1 • m.nv c) := by
      funext t
      have := m.Hop_xd (θ + t • ec c) c
      simp only [ec, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.snd_add,
        Prod.smul_snd] at this
      exact this
    rw [e]
    simp only [zero_smul, add_zero] at hx
    exact ((((m.M c).hasFDerivAt.comp_hasDerivAt (0:ℝ) hx).const_smul θ.1).add_const
      (θ.2.1 • m.nv c)).neg
  have := h1.unique h2
  simp only [zero_smul, add_zero] at this
  calc m.HX θ (m.xdd θ c) = (m.Hd θ c (m.xd θ c) + m.HX θ (m.xdd θ c)) - m.Hd θ c (m.xd θ c) := by
        abel
    _ = _ := by rw [this]; abel

lemma differentiable_D3 : Differentiable ℝ m.D3 :=
  (m.hgf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
    |>.differentiable (by norm_num)

lemma fst_line (θ : Par N) (c : Fin (N + 1)) (t : ℝ) : (θ + t • ec c).1 = θ.1 := by simp [ec]

lemma hasDerivAt_line_Hd (θ : Par N) (c : Fin (N + 1)) :
    HasDerivAt (fun t : ℝ => m.Hd (θ + t • ec c) c)
      (m.D4 (m.X θ) (m.xd θ c) (m.xd θ c) + m.D3 (m.X θ) (m.xdd θ c)) 0 := by
  have hx : HasDerivAt (fun t : ℝ => m.X (θ + t • ec c)) (m.xd θ c) 0 := by
    have := (m.differentiable_X _).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_line' θ (ec c))
    simp only [zero_smul, add_zero] at this
    exact this
  have hD : HasDerivAt (fun t : ℝ => m.D3 (m.X (θ + t • ec c))) (m.D4 (m.X θ) (m.xd θ c)) 0 := by
    have h1 : HasFDerivAt (𝕜 := ℝ) (F := E →L[ℝ] E →L[ℝ] E) m.D3 (m.D4 (m.X θ)) (m.X θ) :=
      (m.differentiable_D3 (m.X θ)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt_of_eq (l := m.D3) (0:ℝ) h1 hx (by simp)
  have h3 : HasDerivAt (fun t : ℝ => m.D3 (m.X (θ + t • ec c)) (m.xd (θ + t • ec c) c))
      (m.D4 (m.X θ) (m.xd θ c) (m.xd (θ + (0:ℝ) • ec c) c) + m.D3 (m.X (θ + (0:ℝ) • ec c)) (m.xdd θ c)) 0 :=
    hD.clm_apply (m.hasDerivAt_line_xd θ c)
  simp only [zero_smul, add_zero] at h3
  have e : (fun t : ℝ => m.Hd (θ + t • ec c) c) = fun t =>
      θ.1 • m.M c + m.D3 (m.X (θ + t • ec c)) (m.xd (θ + t • ec c) c) := by
    funext t; rw [Hd_eq, fst_line]; rfl
  rw [e]
  exact ((hasDerivAt_const (0:ℝ) (θ.1 • m.M c)).add h3).congr_deriv (zero_add _)

lemma hasDerivAt_line_HiX (θ : Par N) (c : Fin (N + 1)) :
    HasDerivAt (fun t : ℝ => m.HiX (θ + t • ec c)) (-(m.HiX θ ∘L m.Hd θ c ∘L m.HiX θ)) 0 := by
  have := m.hasDerivAt_HiX_curve (hasDerivAt_line' θ (ec c)).differentiableAt
    (m.hasDerivAt_line_HX θ c)
  simpa using this

/-- **The second `g_c`-derivative of `Ψ`.** -/
lemma hasDerivAt_line_Ψd (θ : Par N) (c : Fin (N + 1)) :
    HasDerivAt (fun t : ℝ => m.Ψd P (θ + t • ec c) c) (m.Ψdd P θ c) 0 := by
  have hHi := m.hasDerivAt_line_HiX θ c
  have hN := hHi.clm_comp ((hasDerivAt_const (0:ℝ) P).clm_comp hHi)
  have h := (trL (E := E)).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hN.clm_comp (m.hasDerivAt_line_Hd θ c))
  have h' := h.neg
  convert h' using 1
  · rfl
  simp only [zero_smul, add_zero, ContinuousLinearMap.zero_comp, zero_add,
    ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.add_comp, map_add, map_neg, Ψdd, Nop]
  set Hi := m.HiX θ
  set D := m.Hd θ c
  simp only [ContinuousLinearMap.comp_assoc]
  have c1 : trL (Hi ∘L D ∘L Hi ∘L P ∘L Hi ∘L D) = trL (Hi ∘L P ∘L Hi ∘L D ∘L Hi ∘L D) := by
    rw [show Hi ∘L D ∘L Hi ∘L P ∘L Hi ∘L D = (Hi ∘L D) ∘L (Hi ∘L P ∘L Hi ∘L D) by
      simp only [ContinuousLinearMap.comp_assoc], trL_comm]
    simp only [ContinuousLinearMap.comp_assoc]
  rw [c1]; ring

/-! ### The `s`-derivative along the frozen path -/

open Classical in
/-- `κ_c = 1/(2s)` on `X`-coordinates and `-1/(2(1-s))` on `ψ`-coordinates. -/
noncomputable def κ (s : ℝ) (c : Fin (N + 1)) : ℝ :=
  if m.M c = 0 then -(1 / (2 * (1 - s))) else 1 / (2 * s)

lemma DX_eq (θ v : Par N) : fderiv ℝ m.X θ v = -m.HiX θ (m.dPar θ (m.X θ) v) := by
  rw [← map_neg, HiX_eq, m.HinvX_eq_of θ (m.Hop_DX_dir θ v)]

/-- **The structural decomposition**: along the frozen path,
`∂_s H = Σ_c κ_c g_c ∂_{g_c}H - (𝒮₀ - ∇³f[H⁻¹𝒮₀x])`. -/
lemma dHX_vS_eq {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (g : Fin (N + 1) → ℝ) :
    m.dHop (thS s g) (m.X (thS s g)) (vS s) (fderiv ℝ m.X (thS s g) (vS s)) =
      (∑ c, (m.κ s c * g c) • m.Hd (thS s g) c) -
        (m.S0 - m.D3 (m.X (thS s g)) (m.HiX (thS s g) (m.S0 (m.X (thS s g))))) := by
  set θ := thS s g with hθ
  set x := m.X θ
  set Hi := m.HiX θ
  have ea : θ.1 = Real.sqrt s := rfl
  have eb : θ.2.1 = Real.sqrt (1 - s) := rfl
  have eg : θ.2.2 = g := rfl
  have ha : 0 < Real.sqrt s := Real.sqrt_pos.2 h0
  have hb : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.2 (by linarith)
  have hs : Real.sqrt s ^ 2 = s := Real.sq_sqrt h0.le
  have hs' : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have e2 : 2 * Real.sqrt (1 - s) * -(1 / (2 * Real.sqrt (1 - s))) = -1 := by field_simp
  rw [DX_eq, dPar_vS]
  simp only [dHop, vS, ea, eb, eg, e2]
  have hD3 : m.D3 x = fderiv ℝ (fderiv ℝ m.gf) x := rfl
  rw [← hD3]
  simp only [map_add, map_neg, map_sum, map_smul, Pi.zero_apply, mul_zero, add_zero, neg_smul,
    one_smul, neg_add]
  have key : ∀ c, (1 / (2 * Real.sqrt s) * g c) • m.M c +
      (-((1 / (2 * Real.sqrt s) * g c) • m.D3 x (Hi (m.M c x))) +
        -((-(1 / (2 * Real.sqrt (1 - s))) * g c) • m.D3 x (Hi (m.nv c)))) =
      (m.κ s c * g c) • m.Hd θ c := fun c => by
    rw [Hd_eq, ea, m.xd_eq θ c, ea, eb, ← HiX_eq]
    simp only [map_neg, map_add, map_smul, smul_add, smul_neg, smul_smul]
    have hD : fderiv ℝ (fderiv ℝ m.gf) (m.X θ) = m.D3 x := rfl
    rw [hD]
    set a := Real.sqrt s
    set b := Real.sqrt (1 - s)
    by_cases hM : m.M c = 0
    · simp only [κ, hM, ite_true, zero_apply, map_zero, smul_zero,
        zero_add, neg_zero]
      rw [← neg_smul]
      congr 1
      rw [← hs']; field_simp
      rw [← neg_smul]; congr 1; ring
    · have hn : m.nv c = 0 := (m.split c).resolve_left hM
      simp only [κ, hM, ite_false, hn, map_zero, smul_zero, neg_zero, add_zero]
      have k : 1 / (2 * s) * g c * a = 1 / (2 * a) * g c := by rw [← hs]; field_simp
      rw [k]
  rw [← Finset.sum_congr rfl fun c _ => key c]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

/-! ### Polynomial bounds on `Par N` -/

lemma par_bounds (θ : Par N) : |θ.1| ≤ ‖θ‖ ∧ |θ.2.1| ≤ ‖θ‖ ∧ ∀ c, |θ.2.2 c| ≤ ‖θ‖ := by
  have h1 : ‖θ.1‖ ≤ ‖θ‖ := norm_fst_le θ
  have h2 : ‖θ.2‖ ≤ ‖θ‖ := norm_snd_le θ
  have h3 : ‖θ.2.1‖ ≤ ‖θ.2‖ := norm_fst_le θ.2
  have h4 : ‖θ.2.2‖ ≤ ‖θ.2‖ := norm_snd_le θ.2
  refine ⟨h1, h3.trans h2, fun c => ?_⟩
  have := norm_le_pi_norm θ.2.2 c
  rw [Real.norm_eq_abs] at this
  linarith

lemma abs_bilin_le (θ v : Par N) (c : Fin (N + 1)) :
    |v.1 * θ.2.2 c + θ.1 * v.2.2 c| ≤ 2 * ‖v‖ * ‖θ‖ ∧
      |v.2.1 * θ.2.2 c + θ.2.1 * v.2.2 c| ≤ 2 * ‖v‖ * ‖θ‖ := by
  obtain ⟨a1, a2, a3⟩ := par_bounds θ
  obtain ⟨b1, b2, b3⟩ := par_bounds v
  have := norm_nonneg θ; have := norm_nonneg v
  constructor <;> refine (abs_add_le _ _).trans ?_ <;> rw [abs_mul, abs_mul]
  · nlinarith [mul_le_mul b1 (a3 c) (abs_nonneg _) (norm_nonneg _),
      mul_le_mul a1 (b3 c) (abs_nonneg _) (norm_nonneg _)]
  · nlinarith [mul_le_mul b2 (a3 c) (abs_nonneg _) (norm_nonneg _),
      mul_le_mul a2 (b3 c) (abs_nonneg _) (norm_nonneg _)]

lemma norm_sum_smul_le' {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Fin (N + 1) → ℝ) (w : Fin (N + 1) → F) {K : ℝ} (hk : ∀ c, |k c| ≤ K) :
    ‖∑ c, k c • w c‖ ≤ K * ∑ c, ‖w c‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hk c) (norm_nonneg _)

lemma norm_dPar_le (θ : Par N) (x : E) (v : Par N) :
    ‖m.dPar θ x v‖ ≤ ‖v‖ * (2 * ‖θ‖ * (m.KM * ‖x‖ + m.Kn + ‖m.S0‖ * ‖x‖)) := by
  unfold dPar
  have h1 := norm_sum_smul_le' _ (fun c => m.M c x) fun c => (abs_bilin_le θ v c).1
  have h1' : ∑ c, ‖m.M c x‖ ≤ m.KM * ‖x‖ := by
    rw [KM, Finset.sum_mul]; exact Finset.sum_le_sum fun c _ => (m.M c).le_opNorm x
  have h2 := norm_sum_smul_le' _ m.nv fun c => (abs_bilin_le θ v c).2
  have h3 : ‖(2 * θ.2.1 * v.2.1) • m.S0 x‖ ≤ 2 * ‖v‖ * ‖θ‖ * (‖m.S0‖ * ‖x‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    obtain ⟨-, a2, -⟩ := par_bounds θ
    obtain ⟨-, b2, -⟩ := par_bounds v
    have k1 := mul_le_mul a2 b2 (abs_nonneg _) (norm_nonneg _)
    have k2 := m.S0.le_opNorm x
    have := mul_le_mul (by linarith : 2 * (|θ.2.1| * |v.2.1|) ≤ 2 * (‖θ‖ * ‖v‖)) k2
      (norm_nonneg _) (by positivity)
    nlinarith
  have e := norm_add_le (∑ c, (v.1 * θ.2.2 c + θ.1 * v.2.2 c) • m.M c x)
    (∑ c, (v.2.1 * θ.2.2 c + θ.2.1 * v.2.2 c) • m.nv c)
  have e' := norm_add_le ((∑ c, (v.1 * θ.2.2 c + θ.1 * v.2.2 c) • m.M c x) +
    ∑ c, (v.2.1 * θ.2.2 c + θ.2.1 * v.2.2 c) • m.nv c) ((2 * θ.2.1 * v.2.1) • m.S0 x)
  have hvθ : 0 ≤ 2 * ‖v‖ * ‖θ‖ := by positivity
  have := mul_le_mul_of_nonneg_left h1' hvθ
  simp only [Kn] at *
  nlinarith

lemma norm_dHop_le (θ : Par N) (x : E) (v : Par N) (w : E) :
    ‖m.dHop θ x v w‖ ≤ ‖v‖ * (2 * ‖θ‖ * (m.KM + ‖m.S0‖)) + ‖m.D3 x‖ * ‖w‖ := by
  unfold dHop
  have h1 := norm_sum_smul_le' _ m.M fun c => (abs_bilin_le θ v c).1
  have h3 : ‖(2 * θ.2.1 * v.2.1) • m.S0‖ ≤ 2 * ‖v‖ * ‖θ‖ * ‖m.S0‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    obtain ⟨-, a2, -⟩ := par_bounds θ
    obtain ⟨-, b2, -⟩ := par_bounds v
    have := mul_le_mul a2 b2 (abs_nonneg _) (norm_nonneg _)
    have := norm_nonneg m.S0
    nlinarith [abs_nonneg θ.2.1, abs_nonneg v.2.1]
  have h2 : ‖fderiv ℝ (fderiv ℝ m.gf) x w‖ ≤ ‖m.D3 x‖ * ‖w‖ := (m.D3 x).le_opNorm w
  have e := norm_add_le (∑ c, (v.1 * θ.2.2 c + θ.1 * v.2.2 c) • m.M c)
    (fderiv ℝ (fderiv ℝ m.gf) x w)
  have e' := norm_add_le ((∑ c, (v.1 * θ.2.2 c + θ.1 * v.2.2 c) • m.M c) +
    fderiv ℝ (fderiv ℝ m.gf) x w) ((2 * θ.2.1 * v.2.1) • m.S0)
  simp only [KM] at *
  nlinarith

lemma pgP_X : PolyGrowth (fun θ : Par N => ‖m.X θ‖) := m.pgP_comp_X polyGrowth_norm

lemma pgP_norm : PolyGrowth (fun θ : Par N => ‖θ‖) := polyGrowth_norm

lemma pgP_fst : PolyGrowth (fun θ : Par N => |θ.1|) :=
  polyGrowth_of_abs_le_norm fun θ => by rw [abs_abs]; exact (par_bounds θ).1

lemma pgP_snd : PolyGrowth (fun θ : Par N => |θ.2.1|) :=
  polyGrowth_of_abs_le_norm fun θ => by rw [abs_abs]; exact (par_bounds θ).2.1

lemma pgP_D3 : PolyGrowth (fun θ : Par N => ‖m.D3 (m.X θ)‖) := m.pgP_comp_X m.g3

lemma pgP_xd (c : Fin (N + 1)) : PolyGrowth (fun θ : Par N => ‖m.xd θ c‖) :=
  ((((pgP_fst (N := N)).mul m.pgP_X).const_mul ‖m.M c‖).add ((pgP_snd (N := N)).const_mul ‖m.nv c‖)
    |> m.pgκ.mul).of_le fun θ => by
      rw [abs_norm]
      refine (m.norm_xd_le θ c).trans (le_of_eq ?_)
      ring

lemma norm_Hd_le (θ : Par N) (c : Fin (N + 1)) :
    ‖m.Hd θ c‖ ≤ |θ.1| * ‖m.M c‖ + ‖m.D3 (m.X θ)‖ * ‖m.xd θ c‖ := by
  rw [Hd_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact add_le_add le_rfl ((m.D3 (m.X θ)).le_opNorm _)

lemma pgP_Hd (c : Fin (N + 1)) : PolyGrowth (fun θ : Par N => ‖m.Hd θ c‖) :=
  (((pgP_fst (N := N)).const_mul ‖m.M c‖).add (m.pgP_D3.mul (m.pgP_xd c))).of_le fun θ => by
    rw [abs_norm]; refine (m.norm_Hd_le θ c).trans (le_of_eq ?_); ring

lemma norm_xdd_le (θ : Par N) (c : Fin (N + 1)) :
    ‖m.xdd θ c‖ ≤ m.κb θ * (|θ.1| * ‖m.M c‖ * ‖m.xd θ c‖ + ‖m.Hd θ c‖ * ‖m.xd θ c‖) := by
  refine (m.norm_le_κ θ (m.HX_xdd θ c)).trans (mul_le_mul_of_nonneg_left ?_ (m.κb_nonneg θ))
  rw [norm_neg]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((m.Hd θ c).le_opNorm _))
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  gcongr; exact (m.M c).le_opNorm _

lemma pgP_xdd (c : Fin (N + 1)) : PolyGrowth (fun θ : Par N => ‖m.xdd θ c‖) :=
  (m.pgκ.mul ((((pgP_fst (N := N)).const_mul ‖m.M c‖).mul (m.pgP_xd c)).add
    ((m.pgP_Hd c).mul (m.pgP_xd c)))).of_le fun θ => by
      rw [abs_norm]; refine (m.norm_xdd_le θ c).trans (le_of_eq ?_); ring

/-- The bound `‖N‖ ≤ cN`. -/
noncomputable def cN (θ : Par N) : ℝ := m.κb θ * ‖P‖ * m.κb θ

lemma norm_Nop_le (θ : Par N) : ‖m.Nop P θ‖ ≤ m.cN P θ := by
  unfold Nop cN
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 := m.norm_HiX_le_κ θ
  have h2 := (ContinuousLinearMap.opNorm_comp_le P (m.HiX θ)).trans
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg P))
  calc _ ≤ m.κb θ * (‖P‖ * m.κb θ) := mul_le_mul h1 h2 (norm_nonneg _) (m.κb_nonneg θ)
    _ = _ := by ring

lemma cN_nonneg (θ : Par N) : 0 ≤ m.cN P θ := by
  have := m.κb_nonneg θ; unfold cN; positivity

lemma pgP_cN : PolyGrowth (m.cN P) := (m.pgκ.mul (polyGrowth_const ‖P‖)).mul m.pgκ

lemma abs_trL_N_le (θ : Par N) (A : E →L[ℝ] E) :
    |trL (m.Nop P θ ∘L A)| ≤ Tn (E := E) * (m.cN P θ * ‖A‖) := by
  refine (abs_trL_le _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ Tn_nonneg
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (m.norm_Nop_le P θ) (norm_nonneg _))

lemma pgP_Ψd (c : Fin (N + 1)) : PolyGrowth (fun θ : Par N => m.Ψd P θ c) :=
  (((m.pgP_cN P).mul (m.pgP_Hd c)).const_mul (Tn (E := E))).of_le fun θ => by
    rw [Ψd, abs_neg]
    exact m.abs_trL_N_le P θ _

variable (g4 : PolyGrowth (fun z : E => ‖m.D4 z‖))
include g4

lemma pgP_Ψdd (c : Fin (N + 1)) : PolyGrowth (fun θ : Par N => m.Ψdd P θ c) := by
  have hD4 : PolyGrowth (fun θ : Par N => ‖m.D4 (m.X θ)‖) := m.pgP_comp_X g4
  refine (((((m.pgP_cN P).mul m.pgκ).mul ((m.pgP_Hd c).mul (m.pgP_Hd c))).const_mul (2 * Tn (E := E))).add
    (((m.pgP_cN P).mul (((hD4.mul (m.pgP_xd c)).mul (m.pgP_xd c)).add
      (m.pgP_D3.mul (m.pgP_xdd c)))).const_mul (Tn (E := E)))).of_le fun θ => ?_
  have hT : 0 ≤ Tn (E := E) := Tn_nonneg
  have hc := m.cN_nonneg P θ
  have hμi := m.κb_nonneg θ
  unfold Ψdd
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_two]
    have := m.abs_trL_N_le P θ (m.Hd θ c ∘L m.HiX θ ∘L m.Hd θ c)
    have e : ‖m.Hd θ c ∘L m.HiX θ ∘L m.Hd θ c‖ ≤ ‖m.Hd θ c‖ * (m.κb θ * ‖m.Hd θ c‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (m.norm_HiX_le_κ θ) (norm_nonneg _))) (norm_nonneg _))
    have := mul_le_mul_of_nonneg_left e (mul_nonneg hT hc)
    calc 2 * |trL (m.Nop P θ ∘L m.Hd θ c ∘L m.HiX θ ∘L m.Hd θ c)| ≤
        2 * (Tn (E := E) * (m.cN P θ * ‖m.Hd θ c ∘L m.HiX θ ∘L m.Hd θ c‖)) := by gcongr
      _ ≤ _ := by nlinarith [norm_nonneg (m.Hd θ c ∘L m.HiX θ ∘L m.Hd θ c)]
  · have k : ‖m.D4 (m.X θ) (m.xd θ c) (m.xd θ c) + m.D3 (m.X θ) (m.xdd θ c)‖ ≤
        ‖m.D4 (m.X θ)‖ * ‖m.xd θ c‖ * ‖m.xd θ c‖ + ‖m.D3 (m.X θ)‖ * ‖m.xdd θ c‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ((m.D3 (m.X θ)).le_opNorm _))
      exact ((m.D4 (m.X θ) (m.xd θ c)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((m.D4 (m.X θ)).le_opNorm _) (norm_nonneg _))
    calc _ ≤ Tn (E := E) * (m.cN P θ * ‖m.D4 (m.X θ) (m.xd θ c) (m.xd θ c) +
          m.D3 (m.X θ) (m.xdd θ c)‖) := m.abs_trL_N_le P θ _
      _ ≤ Tn (E := E) * (m.cN P θ * (‖m.D4 (m.X θ)‖ * ‖m.xd θ c‖ * ‖m.xd θ c‖ +
          ‖m.D3 (m.X θ)‖ * ‖m.xdd θ c‖)) := by gcongr
      _ = _ := by ring

omit g4

/-! ### Regularity -/

lemma contDiff_D3 : ContDiff ℝ 1 m.D3 :=
  (m.hgf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)

lemma contDiff_D3X : ContDiff ℝ 1 (fun θ : Par N => m.D3 (m.X θ)) :=
  m.contDiff_D3.comp (m.contDiff_X.of_le (by norm_num))

lemma contDiff_Hd (c : Fin (N + 1)) : ContDiff ℝ 1 (fun θ : Par N => m.Hd θ c) := by
  have e : (fun θ : Par N => m.Hd θ c) = fun θ => θ.1 • m.M c + m.D3 (m.X θ) (m.xd θ c) :=
    funext fun θ => m.Hd_eq θ c
  rw [e]
  exact (contDiff_fst.smul contDiff_const).add
    (m.contDiff_D3X.clm_apply ((m.contDiff_xd c).of_le (by norm_num)))

lemma contDiff_Nop : ContDiff ℝ 2 (m.Nop P) :=
  m.contDiff_HiX.clm_comp (contDiff_const.clm_comp m.contDiff_HiX)

lemma contDiff_Ψd (c : Fin (N + 1)) : ContDiff ℝ 1 (fun θ : Par N => m.Ψd P θ c) :=
  ((trL (E := E)).contDiff.comp (((m.contDiff_Nop P).of_le (by norm_num)).clm_comp
    (m.contDiff_Hd c))).neg

lemma continuous_Ψ : Continuous (m.Ψ P) :=
  (trL (E := E)).continuous.comp (continuous_const.clm_comp m.contDiff_HiX.continuous)

lemma continuous_xdd (c : Fin (N + 1)) : Continuous (fun θ : Par N => m.xdd θ c) :=
  ((m.contDiff_xd c).continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma continuous_D4X : Continuous (fun θ : Par N => m.D4 (m.X θ)) :=
  (m.contDiff_D3.continuous_fderiv (by norm_num)).comp m.contDiff_X.continuous

lemma continuous_Ψdd (c : Fin (N + 1)) : Continuous (fun θ : Par N => m.Ψdd P θ c) := by
  have hN := (m.contDiff_Nop P).continuous
  have hH := (m.contDiff_Hd c).continuous
  have hHi := m.contDiff_HiX.continuous
  have hxd := (m.contDiff_xd c).continuous
  have h4 : Continuous (fun θ : Par N => m.D4 (m.X θ) (m.xd θ c) (m.xd θ c)) :=
    (m.continuous_D4X.clm_apply hxd).clm_apply hxd
  have h3 : Continuous (fun θ : Par N => m.D3 (m.X θ) (m.xdd θ c)) :=
    m.contDiff_D3X.continuous.clm_apply (m.continuous_xdd c)
  unfold Ψdd
  exact (continuous_const.mul ((trL (E := E)).continuous.comp
    (hN.clm_comp (hH.clm_comp (hHi.clm_comp hH))))).sub
    ((trL (E := E)).continuous.comp (hN.clm_comp (h4.add h3)))

/-! ### Integration by parts in `g_c` -/

lemma pd_Ψd (a b : ℝ) (c : Fin (N + 1)) (g : Fin (N + 1) → ℝ) :
    pd (fun g => m.Ψd P (th a b g) c) c g = m.Ψdd P (th a b g) c := by
  refine pd_eq_of_hasDerivAt ((((m.contDiff_Ψd P c).comp ((contDiff_th (N := N) a b).of_le
    (by norm_num))).differentiable (by norm_num)) g) c ?_
  have := m.hasDerivAt_line_Ψd P (th a b g) c
  simp only [← th_line] at this
  exact this

include g4 in
/-- **The integration by parts in `g_c`**: `E[g_c ∂_{g_c}Ψ] = E[∂²_{g_c}Ψ]`. -/
lemma ibp_Ψd (a b : ℝ) (c : Fin (N + 1)) :
    ∫ g, g c * m.Ψd P (th a b g) c ∂(gaussPi (N + 1)) =
      ∫ g, m.Ψdd P (th a b g) c ∂(gaussPi (N + 1)) := by
  have hpd : pd ((fun θ => m.Ψd P θ c) ∘ th a b) c = fun g => m.Ψdd P (th a b g) c :=
    funext (m.pd_Ψd P a b c)
  have := gaussian_ibp c ((m.contDiff_Ψd P c).comp ((contDiff_th (N := N) a b).of_le (by norm_num)))
    ((m.pgP_Ψd P c).comp (norm_th_le a b))
    (by rw [hpd]; exact (m.pgP_Ψdd P g4 c).comp (norm_th_le a b))
  rw [hpd] at this
  exact this

/-! ### The `s`-derivative of `Ψ` -/

/-- The pointwise `s`-derivative `-tr(N ∂_sH)`. -/
noncomputable def DsΨ (s : ℝ) (g : Fin (N + 1) → ℝ) : ℝ :=
  -trL (m.Nop P (thS s g) ∘L m.dHop (thS s g) (m.X (thS s g)) (vS s)
    (fderiv ℝ m.X (thS s g) (vS s)))

lemma hasDerivAt_Ψ_s {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (g : Fin (N + 1) → ℝ) :
    HasDerivAt (fun s => m.Ψ P (thS s g)) (m.DsΨ P s g) s :=
  m.hasDerivAt_Ψ_curve P (hasDerivAt_thS h0 h1 g).differentiableAt
    (m.hasDerivAt_HX_curve (hasDerivAt_thS h0 h1 g))

/-- The `𝒮₀` term `tr(N𝒮₀) - tr(N∇³f[H⁻¹𝒮₀x])` (`= tr(N𝒮₀) - vᵀ𝒮₀x` in the paper). -/
noncomputable def Sterm (θ : Par N) : ℝ :=
  trL (m.Nop P θ ∘L m.S0) - trL (m.Nop P θ ∘L m.D3 (m.X θ) (m.HiX θ (m.S0 (m.X θ))))

/-- `∂_s Ψ = Σ_c κ_c g_c ∂_{g_c}Ψ + tr(N𝒮₀) - tr(N∇³f[H⁻¹𝒮₀x])`. -/
lemma DsΨ_eq {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (g : Fin (N + 1) → ℝ) :
    m.DsΨ P s g = (∑ c, m.κ s c * (g c * m.Ψd P (thS s g) c)) + m.Sterm P (thS s g) := by
  rw [DsΨ, m.dHX_vS_eq h0 h1 g]
  simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.comp_smul, map_sub, map_sum, map_smul, smul_eq_mul, Ψd, Sterm]
  rw [neg_sub, sub_eq_add_neg, add_comm, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

/-! ### Domination of the `s`-derivative -/

/-- The growth function bounding `|∂_sΨ| ≤ ‖θ̇‖ Gb(θ)`. -/
noncomputable def Gb (θ : Par N) : ℝ :=
  Tn (E := E) * m.cN P θ * (2 * ‖θ‖ * (m.KM + ‖m.S0‖) + ‖m.D3 (m.X θ)‖ *
    (m.κb θ * (2 * ‖θ‖ * (m.KM * ‖m.X θ‖ + m.Kn + ‖m.S0‖ * ‖m.X θ‖))))

lemma abs_DsΨ_le (s : ℝ) (g : Fin (N + 1) → ℝ) : |m.DsΨ P s g| ≤ ‖vS (N := N) s‖ * m.Gb P (thS s g) := by
  set θ := thS s g
  set v := vS (N := N) s
  have hw : ‖fderiv ℝ m.X θ v‖ ≤ m.κb θ * (‖v‖ * (2 * ‖θ‖ * (m.KM * ‖m.X θ‖ + m.Kn +
      ‖m.S0‖ * ‖m.X θ‖))) := by
    rw [m.DX_eq, norm_neg]
    exact ((m.HiX θ).le_opNorm _).trans (mul_le_mul (m.norm_HiX_le_κ θ) (m.norm_dPar_le θ _ v)
      (norm_nonneg _) (m.κb_nonneg θ))
  have hA := m.norm_dHop_le θ (m.X θ) v (fderiv ℝ m.X θ v)
  have hT := Tn_nonneg (E := E)
  have hc := m.cN_nonneg P θ
  rw [DsΨ, abs_neg]
  refine (m.abs_trL_N_le P θ _).trans ?_
  have hD := norm_nonneg (m.D3 (m.X θ))
  have := mul_le_mul_of_nonneg_left hw hD
  have hv := norm_nonneg v
  have : ‖m.dHop θ (m.X θ) v (fderiv ℝ m.X θ v)‖ ≤ ‖v‖ * (2 * ‖θ‖ * (m.KM + ‖m.S0‖) +
      ‖m.D3 (m.X θ)‖ * (m.κb θ * (2 * ‖θ‖ * (m.KM * ‖m.X θ‖ + m.Kn + ‖m.S0‖ * ‖m.X θ‖)))) := by
    nlinarith
  calc Tn (E := E) * (m.cN P θ * ‖m.dHop θ (m.X θ) v (fderiv ℝ m.X θ v)‖)
      ≤ Tn (E := E) * (m.cN P θ * (‖v‖ * (2 * ‖θ‖ * (m.KM + ‖m.S0‖) +
      ‖m.D3 (m.X θ)‖ * (m.κb θ * (2 * ‖θ‖ * (m.KM * ‖m.X θ‖ + m.Kn + ‖m.S0‖ * ‖m.X θ‖)))))) := by
        gcongr
    _ = _ := by simp only [Gb]; ring

lemma Gb_nonneg (θ : Par N) : 0 ≤ m.Gb P θ := by
  have := Tn_nonneg (E := E); have := m.cN_nonneg P θ; have := m.KM_nonneg; have := m.Kn_nonneg
  have := m.κb_nonneg θ
  unfold Gb; positivity

lemma pgP_Gb : PolyGrowth (m.Gb P) := by
  have h1 := (pgP_norm (N := N)).const_mul (2 * (m.KM + ‖m.S0‖))
  have h2 := m.pgP_D3.mul (m.pgκ.mul (((pgP_norm (N := N)).mul ((m.pgP_X.const_mul m.KM).add
    (polyGrowth_const m.Kn) |>.add (m.pgP_X.const_mul ‖m.S0‖))).const_mul 2))
  refine (((m.pgP_cN P).mul (h1.add h2)).const_mul (Tn (E := E))).of_le fun θ => ?_
  rw [abs_of_nonneg (m.Gb_nonneg P θ)]
  exact le_of_eq (by simp only [Gb]; ring)

/-! ### The response identity -/

/-- The right-hand side of `prop:O2`:
`Σ_c κ_c ∂²_{g_c} tr(ΠH⁻¹) + tr(N𝒮₀) - tr(N∇³f[H⁻¹𝒮₀x])`. -/
noncomputable def RHS2 (s : ℝ) (θ : Par N) : ℝ :=
  (∑ c, m.κ s c * m.Ψdd P θ c) + m.Sterm P θ

lemma pgP_Sterm : PolyGrowth (m.Sterm P) := by
  refine (((m.pgP_cN P).mul ((polyGrowth_const ‖m.S0‖).add
    (m.pgP_D3.mul ((m.pgκ.mul m.pgP_X).const_mul ‖m.S0‖)))).const_mul (Tn (E := E))).of_le fun θ => ?_
  have hT := Tn_nonneg (E := E)
  have hc := m.cN_nonneg P θ
  unfold Sterm
  refine (abs_sub _ _).trans ?_
  have e1 := m.abs_trL_N_le P θ m.S0
  have e2 := m.abs_trL_N_le P θ (m.D3 (m.X θ) (m.HiX θ (m.S0 (m.X θ))))
  have k : ‖m.D3 (m.X θ) (m.HiX θ (m.S0 (m.X θ)))‖ ≤ ‖m.D3 (m.X θ)‖ * (m.κb θ * ‖m.S0‖ * ‖m.X θ‖) := by
    refine ((m.D3 (m.X θ)).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine ((m.HiX θ).le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (m.norm_HiX_le_κ θ) (m.S0.le_opNorm _) (norm_nonneg _) (m.κb_nonneg θ)
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k hc) hT
  calc _ ≤ Tn (E := E) * (m.cN P θ * ‖m.S0‖) + Tn (E := E) * (m.cN P θ *
        (‖m.D3 (m.X θ)‖ * (m.κb θ * ‖m.S0‖ * ‖m.X θ‖))) := add_le_add e1 (e2.trans this)
    _ = _ := by ring

lemma continuous_Sterm : Continuous (m.Sterm P) := by
  have hN := (m.contDiff_Nop P).continuous
  unfold Sterm
  exact ((trL (E := E)).continuous.comp (hN.clm_comp continuous_const)).sub
    ((trL (E := E)).continuous.comp (hN.clm_comp (m.contDiff_D3X.continuous.clm_apply
      (m.contDiff_HiX.continuous.clm_apply (m.S0.continuous.comp m.contDiff_X.continuous)))))

lemma abs_Ψ_le_κ (θ : Par N) : |m.Ψ P θ| ≤ Tn (E := E) * (‖P‖ * m.κb θ) := by
  unfold Ψ
  refine (abs_trL_le _).trans (mul_le_mul_of_nonneg_left ?_ Tn_nonneg)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (m.norm_HiX_le_κ _) (norm_nonneg _))

lemma pgP_Ψ : PolyGrowth (m.Ψ P) :=
  ((m.pgκ.const_mul ‖P‖).const_mul (Tn (E := E))).of_le fun θ => m.abs_Ψ_le_κ P θ

/-- `s ↦ E tr(ΠH_s⁻¹)` is continuous on `[0,1]` (`lem:regs`). -/
lemma continuousOn_EΨ :
    ContinuousOn (fun s => ∫ g, m.Ψ P (thS s g) ∂(gaussPi (N + 1))) (Set.Icc 0 1) := by
  refine continuousOn_of_dominated (bound := fun g => Tn (E := E) * (‖P‖ * m.Kb g))
    (fun s _ => ((m.continuous_Ψ P).comp (continuous_th _ _)).aestronglyMeasurable)
    (fun s hs => Filter.Eventually.of_forall fun g => ?_) ?_
    (Filter.Eventually.of_forall fun g =>
      ((m.continuous_Ψ P).comp (continuous_thS_g g)).continuousOn)
  · rw [Real.norm_eq_abs]
    refine (m.abs_Ψ_le_κ P _).trans ?_
    have := m.κb_le_Kb (norm_thS_le hs g)
    have := Tn_nonneg (E := E)
    gcongr
  · have := m.continuous_Kb
    exact ((m.pgKb.const_mul _).const_mul _).integrable (by fun_prop)

include g4 in
/-- **`prop:O2`** (response identity). For `s₀ ∈ (0,1)`,
`d/ds E tr(ΠH⁻¹) = E[ Σ_c κ_c ∂²_{g_c} tr(ΠH⁻¹) + tr(N𝒮₀) - tr(N∇³f[H⁻¹𝒮₀x]) ]` at `s₀`, where
`∂²_{g_c} tr(ΠH⁻¹) = 2tr(N Ḣ_c H⁻¹ Ḣ_c) - tr(N(∇⁴f[ẋ_c,ẋ_c] + ∇³f[ẍ_c]))` (`Ψdd`). -/
theorem prop_O2 {s₀ : ℝ} (h0 : 0 < s₀) (h1 : s₀ < 1) :
    HasDerivAt (fun s => ∫ g, m.Ψ P (thS s g) ∂(gaussPi (N + 1)))
      (∫ g, m.RHS2 P s₀ (thS s₀ g) ∂(gaussPi (N + 1))) s₀ := by
  set γ := gaussPi (N + 1)
  set S := Set.Ioo (s₀ / 2) ((1 + s₀) / 2)
  have hS : S ∈ nhds s₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hSpos : ∀ s ∈ S, 0 < s ∧ s < 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set A0 := 1 / (2 * Real.sqrt (s₀ / 2))
  set B0 := 1 / (2 * Real.sqrt ((1 - s₀) / 2))
  have hA0 : 0 ≤ A0 := by positivity
  have hB0 : 0 ≤ B0 := by positivity
  have hA : ∀ s ∈ S, |1 / (2 * Real.sqrt s)| ≤ A0 := fun s hs => by
    have hp : 0 < Real.sqrt (s₀ / 2) := Real.sqrt_pos.2 (by linarith)
    rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr; exact hs.1.le)
  have hB : ∀ s ∈ S, |1 / (2 * Real.sqrt (1 - s))| ≤ B0 := fun s hs => by
    have hp : 0 < Real.sqrt ((1 - s₀) / 2) := Real.sqrt_pos.2 (by linarith)
    rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr; linarith [hs.2])
  have hv : ∀ s ∈ S, ‖vS (N := N) s‖ ≤ A0 + B0 := fun s hs => by
    rw [norm_prod_le_iff, norm_prod_le_iff]
    simp only [vS, Real.norm_eq_abs, abs_neg, norm_zero]
    exact ⟨by linarith [hA s hs], by linarith [hB s hs], by linarith⟩
  have hth : ∀ s ∈ S, ∀ g : Fin (N + 1) → ℝ, ‖thS s g‖ ≤ 1 + ‖g‖ := fun s hs g => by
    have := norm_nonneg g
    rw [norm_prod_le_iff, norm_prod_le_iff]
    simp only [thS, th, Real.norm_eq_abs]
    refine ⟨?_, ?_, by linarith⟩
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      linarith [Real.sqrt_le_one.mpr (by linarith [(hSpos s hs).2] : s ≤ 1)]
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      linarith [Real.sqrt_le_one.mpr (by linarith [(hSpos s hs).1] : 1 - s ≤ 1)]
  obtain ⟨C, k, hC⟩ := m.pgP_Gb P
  have hCn : 0 ≤ C := PolyGrowth.C_nonneg hC
  set bd : (Fin (N + 1) → ℝ) → ℝ := fun g => (A0 + B0) * (C * (2 + ‖g‖) ^ k)
  have hbd : ∀ s ∈ S, ∀ g, ‖m.DsΨ P s g‖ ≤ bd g := fun s hs g => by
    rw [Real.norm_eq_abs]
    refine (m.abs_DsΨ_le P s g).trans ?_
    have h1 : m.Gb P (thS s g) ≤ C * (2 + ‖g‖) ^ k := by
      refine (le_abs_self _).trans ((hC _).trans ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith [hth s hs g]) k) hCn
    have := m.Gb_nonneg P (thS s g)
    exact mul_le_mul (hv s hs) h1 this (by positivity)
  have ibd : Integrable bd γ := by
    have cbd : Continuous bd := by simp only [bd]; fun_prop
    refine PolyGrowth.integrable ?_ cbd.aestronglyMeasurable
    exact ((((polyGrowth_const 2).add polyGrowth_norm).pow k).const_mul C).const_mul _
  have hcth : ∀ s, Continuous (fun g : Fin (N + 1) → ℝ => thS s g) := fun s =>
    continuous_th (Real.sqrt s) (Real.sqrt (1 - s))
  set a := Real.sqrt s₀
  set b := Real.sqrt (1 - s₀)
  -- integrability of the pieces
  have iΨd : ∀ c, Integrable (fun g => g c * m.Ψd P (th a b g) c) γ := fun c =>
    (((m.pgP_Ψd P c).comp (norm_th_le a b)).mul_coord c).integrable
      ((continuous_apply c).mul ((m.contDiff_Ψd P c).continuous.comp
        (continuous_th a b))).aestronglyMeasurable
  have iΨdd : ∀ c, Integrable (fun g => m.Ψdd P (th a b g) c) γ := fun c =>
    ((m.pgP_Ψdd P g4 c).comp (norm_th_le a b)).integrable
      ((m.continuous_Ψdd P c).comp (continuous_th a b)).aestronglyMeasurable
  have iS : Integrable (fun g => m.Sterm P (th a b g)) γ :=
    ((m.pgP_Sterm P).comp (norm_th_le a b)).integrable
      ((m.continuous_Sterm P).comp (continuous_th a b)).aestronglyMeasurable
  have hDs : ∀ g, m.DsΨ P s₀ g = (∑ c, m.κ s₀ c * (g c * m.Ψd P (th a b g) c)) +
      m.Sterm P (th a b g) := fun g => m.DsΨ_eq P h0 h1 g
  have cDs : Continuous (fun g => m.DsΨ P s₀ g) := by
    rw [funext hDs]
    exact (continuous_finsetSum _ fun c _ => continuous_const.mul ((continuous_apply c).mul
      ((m.contDiff_Ψd P c).continuous.comp (continuous_th a b)))).add
      ((m.continuous_Sterm P).comp (continuous_th a b))
  -- `Ψ` is bounded
  have iΨ : Integrable (fun g => m.Ψ P (thS s₀ g)) γ := by
    refine PolyGrowth.integrable ?_ ((m.continuous_Ψ P).comp (hcth s₀)).aestronglyMeasurable
    exact (m.pgP_Ψ P).comp (norm_th_le _ _)
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ) (bound := bd)
    (F := fun s g => m.Ψ P (thS s g)) (F' := fun s g => m.DsΨ P s g) hS
    (Filter.Eventually.of_forall fun s => ((m.continuous_Ψ P).comp (hcth s)).aestronglyMeasurable)
    iΨ cDs.aestronglyMeasurable
    (Filter.Eventually.of_forall fun g s hs => hbd s hs g) ibd
    (Filter.Eventually.of_forall fun g s hs => m.hasDerivAt_Ψ_s P (hSpos s hs).1 (hSpos s hs).2 g)
  refine hdiff.2.congr_deriv ?_
  calc ∫ g, m.DsΨ P s₀ g ∂γ
      = ∫ g, ((∑ c, m.κ s₀ c * (g c * m.Ψd P (th a b g) c)) + m.Sterm P (th a b g)) ∂γ :=
        integral_congr_ae (Filter.Eventually.of_forall hDs)
    _ = ∫ g, ((∑ c, m.κ s₀ c * m.Ψdd P (th a b g) c) + m.Sterm P (th a b g)) ∂γ := by
        have j1 : Integrable (fun g => ∑ c, m.κ s₀ c * (g c * m.Ψd P (th a b g) c)) γ :=
          integrable_finsetSum _ fun c _ => (iΨd c).const_mul _
        have j2 : Integrable (fun g => ∑ c, m.κ s₀ c * m.Ψdd P (th a b g) c) γ :=
          integrable_finsetSum _ fun c _ => (iΨdd c).const_mul _
        rw [integral_add j1 iS, integral_add j2 iS,
          integral_finsetSum (f := fun c g => m.κ s₀ c * (g c * m.Ψd P (th a b g) c)) _
            fun c _ => (iΨd c).const_mul _,
          integral_finsetSum (f := fun c g => m.κ s₀ c * m.Ψdd P (th a b g) c) _
            fun c _ => (iΨdd c).const_mul _]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [integral_const_mul, integral_const_mul, m.ibp_Ψd P g4 a b c]
    _ = ∫ g, m.RHS2 P s₀ (thS s₀ g) ∂γ := rfl

include g4 in
/-- **Integrated `prop:O2`**: if `|E RHS2(s)| ≤ K` on `(0,1)`, then
`|E tr(ΠH⁻¹)(1) - E tr(ΠH⁻¹)(0)| ≤ K`. -/
theorem O2_increment {K : ℝ}
    (hK : ∀ s ∈ Set.Ioo (0:ℝ) 1, |∫ g, m.RHS2 P s (thS s g) ∂(gaussPi (N + 1))| ≤ K) :
    |∫ g, m.Ψ P (thS 1 g) ∂(gaussPi (N + 1)) - ∫ g, m.Ψ P (thS 0 g) ∂(gaussPi (N + 1))| ≤ K := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun s => ∫ g, m.Ψ P (thS s g) ∂(gaussPi (N + 1)))
    (fun s => ∫ g, m.RHS2 P s (thS s g) ∂(gaussPi (N + 1))) zero_lt_one (m.continuousOn_EΨ P)
    (fun s hs => m.prop_O2 P g4 hs.1 hs.2)
  rw [sub_zero, div_one] at hslope
  rw [← hslope]; exact hK c hc

/-! ### The paper's form of the integrand

`w` is defined by `⟪w, z⟫ = tr(N ∇³f[z])` (`w_c = Σ_ab ∂³_abc f N_ab`) and `v = H⁻¹w`. -/

/-- The functional `z ↦ tr(N ∇³f[z])`. -/
noncomputable def ellN (θ : Par N) : E →L[ℝ] ℝ :=
  (trL (E := E)).comp ((ContinuousLinearMap.compL ℝ E E E (m.Nop P θ)).comp (m.D3 (m.X θ)))

/-- `v = H⁻¹ w`. -/
noncomputable def vv (θ : Par N) : E := m.HiX θ ((InnerProductSpace.toDual ℝ E).symm (m.ellN P θ))

lemma trL_D3_Hi (θ : Par N) (y : E) :
    trL (m.Nop P θ ∘L m.D3 (m.X θ) (m.HiX θ y)) = ⟪m.vv P θ, y⟫ := by
  rw [vv, HiX_eq, m.HinvX_sym, ← HiX_eq, InnerProductSpace.toDual_symm_apply]
  rfl

lemma Sterm_eq (θ : Par N) :
    m.Sterm P θ = trL (m.Nop P θ ∘L m.S0) - ⟪m.vv P θ, m.S0 (m.X θ)⟫ := by
  rw [Sterm, trL_D3_Hi]

/-- **`X`-coordinates** (`n_c = 0`, `M_c = p^{-1/2}E_ij`): with `q = H⁻¹M_c x` and `Ẽ = M_c - ∇³f[q]`,
`κ_c ∂²_{g_c}Ψ = tr(NẼH⁻¹Ẽ) - ½tr(N∇⁴f[q,q]) - ⟪v, M_c q⟫ + ½⟪v, ∇³f[q]q⟫`. -/
lemma κΨdd_X {s : ℝ} (h0 : 0 < s) (g : Fin (N + 1) → ℝ) (c : Fin (N + 1)) (hM : m.M c ≠ 0) :
    m.κ s c * m.Ψdd P (thS s g) c =
      trL (m.Nop P (thS s g) ∘L
          (m.M c - m.D3 (m.X (thS s g)) (m.HiX (thS s g) (m.M c (m.X (thS s g))))) ∘L m.HiX (thS s g) ∘L
          (m.M c - m.D3 (m.X (thS s g)) (m.HiX (thS s g) (m.M c (m.X (thS s g)))))) -
        trL (m.Nop P (thS s g) ∘L m.D4 (m.X (thS s g)) (m.HiX (thS s g) (m.M c (m.X (thS s g))))
          (m.HiX (thS s g) (m.M c (m.X (thS s g))))) / 2 -
        ⟪m.vv P (thS s g), m.M c (m.HiX (thS s g) (m.M c (m.X (thS s g))))⟫ +
        ⟪m.vv P (thS s g), m.D3 (m.X (thS s g)) (m.HiX (thS s g) (m.M c (m.X (thS s g))))
          (m.HiX (thS s g) (m.M c (m.X (thS s g))))⟫ / 2 := by
  set θ := thS s g
  set x := m.X θ
  set Hi := m.HiX θ
  set q := Hi (m.M c x)
  set Et := m.M c - m.D3 x q
  have hn : m.nv c = 0 := (m.split c).resolve_left hM
  have ea : θ.1 = Real.sqrt s := rfl
  set a := Real.sqrt s
  have hs : a ^ 2 = s := Real.sq_sqrt h0.le
  have hxd : m.xd θ c = -(a • q) := by
    rw [m.xd_eq, hn, map_zero, smul_zero, add_zero, ea]; rfl
  have hHd : m.Hd θ c = a • Et := by
    rw [Hd_eq, hxd, ea]
    simp only [map_neg, map_smul, Et, smul_sub]
    rw [sub_eq_add_neg]; rfl
  have hxdd : m.xdd θ c = (a ^ 2) • Hi (m.M c q + Et q) := by
    have h := m.HX_xdd θ c
    rw [hHd, hxd, ea] at h
    have := m.HinvX_eq_of θ h
    rw [← this, ← HiX_eq]
    simp only [map_neg, map_smul, map_add, smul_apply, smul_neg, neg_neg, neg_add, smul_add,
      smul_smul, ← pow_two]
    rfl
  have hκ : m.κ s c = 1 / (2 * s) := by simp [κ, hM]
  rw [hκ, Ψdd, hHd, hxd, hxdd]
  simp only [map_neg, map_smul, neg_apply, smul_apply, neg_neg, smul_neg, neg_smul, smul_smul,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_neg,
    map_add, ContinuousLinearMap.comp_add, smul_eq_mul]
  simp only [show m.HiX θ = Hi from rfl, show m.X θ = x from rfl]
  rw [m.trL_D3_Hi P θ (m.M c q), m.trL_D3_Hi P θ (Et q)]
  simp only [Et, sub_apply, inner_sub_right]
  rw [← hs]
  have ha : a ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  field_simp
  ring

/-- **`ψ`-coordinates** (`M_c = 0`): with `r = H⁻¹n_c`,
`κ_c ∂²_{g_c}Ψ = -tr(N∇³f[r]H⁻¹∇³f[r]) + ½tr(N∇⁴f[r,r]) - ½⟪v, ∇³f[r]r⟫`. -/
lemma κΨdd_ψ {s : ℝ} (h1 : s < 1) (g : Fin (N + 1) → ℝ) (c : Fin (N + 1)) (hM : m.M c = 0) :
    m.κ s c * m.Ψdd P (thS s g) c =
      -trL (m.Nop P (thS s g) ∘L m.D3 (m.X (thS s g)) (m.HiX (thS s g) (m.nv c)) ∘L m.HiX (thS s g) ∘L
          m.D3 (m.X (thS s g)) (m.HiX (thS s g) (m.nv c))) +
        trL (m.Nop P (thS s g) ∘L m.D4 (m.X (thS s g)) (m.HiX (thS s g) (m.nv c))
          (m.HiX (thS s g) (m.nv c))) / 2 -
        ⟪m.vv P (thS s g), m.D3 (m.X (thS s g)) (m.HiX (thS s g) (m.nv c))
          (m.HiX (thS s g) (m.nv c))⟫ / 2 := by
  set θ := thS s g
  set x := m.X θ
  set Hi := m.HiX θ
  set r := Hi (m.nv c)
  have eb : θ.2.1 = Real.sqrt (1 - s) := rfl
  set b := Real.sqrt (1 - s)
  have hs : b ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hxd : m.xd θ c = -(b • r) := by
    rw [m.xd_eq, hM, zero_apply, map_zero, smul_zero, zero_add, eb]; rfl
  have hHd : m.Hd θ c = -(b • m.D3 x r) := by
    rw [Hd_eq, hxd, hM, smul_zero, zero_add]
    simp only [map_neg, map_smul]; rfl
  have hxdd : m.xdd θ c = -((b ^ 2) • Hi (m.D3 x r r)) := by
    have h := m.HX_xdd θ c
    rw [hHd, hxd, hM] at h
    have := m.HinvX_eq_of θ h
    rw [← this, ← HiX_eq]
    simp only [map_neg, map_smul, zero_apply, smul_zero, neg_apply, smul_apply,
      smul_neg, neg_neg, smul_smul, ← pow_two, neg_zero, zero_add]
    rfl
  have hκ : m.κ s c = -(1 / (2 * (1 - s))) := by simp [κ, hM]
  rw [hκ, Ψdd, hHd, hxd, hxdd]
  simp only [map_neg, map_smul, neg_apply, smul_apply, neg_neg, smul_neg, smul_smul,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.neg_comp, map_add, ContinuousLinearMap.comp_add, smul_eq_mul]
  simp only [show m.HiX θ = Hi from rfl, show m.X θ = x from rfl]
  rw [m.trL_D3_Hi P θ (m.D3 x r r)]
  rw [← hs]
  have hb : b ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  field_simp
  ring

/-! ### Transposition and the `C₁` form -/

/-- `tr A = tr Aᵀ`: if `⟪Au, w⟫ = ⟪u, Bw⟫` for all `u, w` then `tr A = tr B`. -/
lemma trL_eq_of_adj {A B : E →L[ℝ] E} (h : ∀ u w, ⟪A u, w⟫ = ⟪u, B w⟫) : trL A = trL B := by
  rw [trL_apply, trL_apply, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E),
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, h]

/-- `∇³f[q]` is symmetric. -/
lemma D3_symm (z q u w : E) : ⟪m.D3 z q u, w⟫ = ⟪u, m.D3 z q w⟫ := by
  have hd : HasDerivAt (fun t : ℝ => fderiv ℝ m.gf (z + t • q)) (m.D3 z q) 0 := by
    have h1 : HasFDerivAt (𝕜 := ℝ) (F := E →L[ℝ] E) (fderiv ℝ m.gf) (m.D3 z) z :=
      ((m.hgf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) z).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => z + t • q) q 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const q).const_add z
    exact HasFDerivAt.comp_hasDerivAt_of_eq (l := fderiv ℝ m.gf) (0:ℝ) h1 h2 (by simp)
  have hL := ((hd.clm_apply (hasDerivAt_const (0:ℝ) u)).inner ℝ (hasDerivAt_const (0:ℝ) w))
  have hR := ((hasDerivAt_const (0:ℝ) u).inner ℝ (hd.clm_apply (hasDerivAt_const (0:ℝ) w)))
  have e : (fun t : ℝ => ⟪fderiv ℝ m.gf (z + t • q) u, w⟫) =
      fun t => ⟪u, fderiv ℝ m.gf (z + t • q) w⟫ := funext fun t => m.symf _ u w
  simp only [map_zero, add_zero, inner_zero_right, inner_zero_left, zero_add] at hL hR
  rw [e] at hL
  exact hL.unique hR

variable {P} (hP : ∀ u w, ⟪P u, w⟫ = ⟪u, P w⟫)
include hP

lemma Nop_symm (θ : Par N) (u w : E) : ⟪m.Nop P θ u, w⟫ = ⟪u, m.Nop P θ w⟫ := by
  simp only [Nop, ContinuousLinearMap.comp_apply, HiX_eq]
  rw [m.HinvX_sym, hP, m.HinvX_sym]

/-- `tr(N A H⁻¹ B) = tr(N B H⁻¹ A)` for symmetric `A`, `B`. -/
lemma trL_cross (θ : Par N) {A B : E →L[ℝ] E} (hA : ∀ u w, ⟪A u, w⟫ = ⟪u, A w⟫)
    (hB : ∀ u w, ⟪B u, w⟫ = ⟪u, B w⟫) :
    trL (m.Nop P θ ∘L A ∘L m.HiX θ ∘L B) = trL (m.Nop P θ ∘L B ∘L m.HiX θ ∘L A) := by
  have h1 : trL (m.Nop P θ ∘L A ∘L m.HiX θ ∘L B) = trL (B ∘L m.HiX θ ∘L A ∘L m.Nop P θ) :=
    trL_eq_of_adj fun u w => by
      simp only [ContinuousLinearMap.comp_apply]
      rw [m.Nop_symm hP, hA, HiX_eq, m.HinvX_sym, ← HiX_eq, hB]
  rw [h1, show B ∘L m.HiX θ ∘L A ∘L m.Nop P θ = (B ∘L m.HiX θ ∘L A) ∘L m.Nop P θ by
    simp only [ContinuousLinearMap.comp_assoc], trL_comm]

/-- **`X`-coordinates, the paper's form**: with `q = H⁻¹M_c x`,
`κ_c ∂²_{g_c}Ψ = tr(N M_c H⁻¹ M_c) - 2 tr(∇³f[q] N M_c H⁻¹) + tr(N∇³f[q]H⁻¹∇³f[q])
  - ½tr(N∇⁴f[q,q]) - ⟪v, M_c q⟫ + ½⟪v, ∇³f[q]q⟫`.
Summing over `c ↔ (i,j)` (`M_c = p^{-1/2}E_ij`) gives `tr(N𝒮[H⁻¹]) - 2C₁ + 𝒯(Ξ) - ½∇⁴f[Ξ,N]
  - vᵀ𝒮[H⁻¹]x + ½∇³f[v,Ξ]`. -/
lemma κΨdd_X' {s : ℝ} (h0 : 0 < s) (g : Fin (N + 1) → ℝ) (c : Fin (N + 1)) (hM : m.M c ≠ 0) :
    m.κ s c * m.Ψdd P (thS s g) c =
      trL (m.Nop P (thS s g) ∘L m.M c ∘L m.HiX (thS s g) ∘L m.M c) -
        2 * trL (m.D3 (m.X (thS s g)) (m.HiX (thS s g) (m.M c (m.X (thS s g)))) ∘L m.Nop P (thS s g) ∘L
          m.M c ∘L m.HiX (thS s g)) +
        trL (m.Nop P (thS s g) ∘L m.D3 (m.X (thS s g)) (m.HiX (thS s g) (m.M c (m.X (thS s g)))) ∘L
          m.HiX (thS s g) ∘L m.D3 (m.X (thS s g)) (m.HiX (thS s g) (m.M c (m.X (thS s g))))) -
        trL (m.Nop P (thS s g) ∘L m.D4 (m.X (thS s g)) (m.HiX (thS s g) (m.M c (m.X (thS s g))))
          (m.HiX (thS s g) (m.M c (m.X (thS s g))))) / 2 -
        ⟪m.vv P (thS s g), m.M c (m.HiX (thS s g) (m.M c (m.X (thS s g))))⟫ +
        ⟪m.vv P (thS s g), m.D3 (m.X (thS s g)) (m.HiX (thS s g) (m.M c (m.X (thS s g))))
          (m.HiX (thS s g) (m.M c (m.X (thS s g))))⟫ / 2 := by
  rw [m.κΨdd_X P h0 g c hM]
  set θ := thS s g
  set Hi := m.HiX θ
  set D := m.D3 (m.X θ) (Hi (m.M c (m.X θ)))
  set Nn := m.Nop P θ
  have hD : ∀ u w, ⟪D u, w⟫ = ⟪u, D w⟫ := m.D3_symm _ _
  have hMs : ∀ u w, ⟪m.M c u, w⟫ = ⟪u, m.M c w⟫ := m.symM c
  have hx := m.trL_cross hP θ hMs hD
  have hc : trL (Nn ∘L m.M c ∘L Hi ∘L D) = trL (D ∘L Nn ∘L m.M c ∘L Hi) := by
    rw [show Nn ∘L m.M c ∘L Hi ∘L D = (Nn ∘L m.M c ∘L Hi) ∘L D by
      simp only [ContinuousLinearMap.comp_assoc], trL_comm]
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, map_sub]
  rw [← hx] at *
  rw [hc]
  ring

end FrozenCGMT.Frozen.Core

namespace FrozenCGMT.Frozen.Model

open FrozenCGMT.Frozen.Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (m : Model E N) (P : E →L[ℝ] E)

lemma norm_HiX_le (θ : Par N) : ‖m.HiX θ‖ ≤ m.μ⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 m.hμ.le) fun z => ?_
  rw [← div_eq_inv_mul]
  exact m.norm_le_of_Hop θ (m.X θ) (m.Hop_Hinv θ (m.X θ) z)

lemma abs_Ψ_le (θ : Par N) : |m.Ψ P θ| ≤ Tn (E := E) * (‖P‖ * m.μ⁻¹) := by
  unfold Ψ
  refine (abs_trL_le _).trans (mul_le_mul_of_nonneg_left ?_ Tn_nonneg)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (m.norm_HiX_le _) (norm_nonneg _))

end FrozenCGMT.Frozen.Model
