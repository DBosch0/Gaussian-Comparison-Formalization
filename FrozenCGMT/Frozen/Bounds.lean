/-
Polynomial bounds on the saddle point, the response and their derivatives (`lem:apriori`, deterministic form;
the integrability part of `lem:regs`).
-/
import FrozenCGMT.Frozen.Model

open RealInnerProductSpace FrozenCGMT.Gauss

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Gauss

variable {E : Type*} [SeminormedAddCommGroup E]

lemma PolyGrowth.of_le {f h : E → ℝ} (hh : PolyGrowth h) (hle : ∀ x, |f x| ≤ h x) :
    PolyGrowth f := by
  obtain ⟨C, m, hC⟩ := hh
  exact ⟨C, m, fun x => (hle x).trans ((le_abs_self _).trans (hC x))⟩

lemma PolyGrowth.of_norm_le {f h : E → ℝ} (hh : PolyGrowth h) (hle : ∀ x, |f x| ≤ |h x|) :
    PolyGrowth f := by
  obtain ⟨C, m, hC⟩ := hh
  exact ⟨C, m, fun x => (hle x).trans (hC x)⟩

lemma polyGrowth_of_linear {f : E → ℝ} {K : ℝ} (h : ∀ x, |f x| ≤ K * (1 + ‖x‖)) : PolyGrowth f :=
  ⟨K, 1, fun x => by simpa using h x⟩

end FrozenCGMT.Gauss

namespace FrozenCGMT.Frozen.Core

open Data

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (m : Core E N)

/-- `Σ_c ‖n_c‖`. -/
noncomputable def Kn : ℝ := ∑ c, ‖m.nv c‖
/-- `Σ_c ‖M_c‖`. -/
noncomputable def KM : ℝ := ∑ c, ‖m.M c‖

lemma Kn_nonneg : 0 ≤ m.Kn := Finset.sum_nonneg fun _ _ => norm_nonneg _
lemma KM_nonneg : 0 ≤ m.KM := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma norm_sum_smul_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℝ) (g : Fin (N + 1) → ℝ) (w : Fin (N + 1) → F) :
    ‖∑ c, (k * g c) • w c‖ ≤ |k| * ‖g‖ * ∑ c, ‖w c‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  have := norm_le_pi_norm g c
  rw [Real.norm_eq_abs] at this
  gcongr

lemma norm_U_le_κ (o : Obs E) (θ : Par N) : ‖m.U o θ‖ ≤ m.κb θ * ‖o.gΦ (m.X θ)‖ :=
  m.norm_le_κ θ (m.U_spec o θ)

lemma pgP_comp_X {F : E → ℝ} (hF : PolyGrowth F) : PolyGrowth (fun θ : Par N => F (m.X θ)) := by
  obtain ⟨C, k, h⟩ := m.pgX
  exact hF.comp' (K := C) (k := k) fun θ => by simpa using h θ

/-! ### Envelopes in `g`, uniform for `‖θ‖ ≤ 1 + ‖g‖` -/

/-- `‖x(θ)‖ ≤ Rb g` for `‖θ‖ ≤ 1 + ‖g‖`. -/
noncomputable def Rb (g : Fin (N + 1) → ℝ) : ℝ :=
  m.pgX.choose * (2 + ‖g‖) ^ m.pgX.choose_spec.choose

/-- `κ(θ) ≤ Kb g` for `‖θ‖ ≤ 1 + ‖g‖`. -/
noncomputable def Kb (g : Fin (N + 1) → ℝ) : ℝ :=
  m.pgκ.choose * (2 + ‖g‖) ^ m.pgκ.choose_spec.choose

lemma norm_X_le_Rb {θ : Par N} {g : Fin (N + 1) → ℝ} (h : ‖θ‖ ≤ 1 + ‖g‖) : ‖m.X θ‖ ≤ m.Rb g := by
  have hs := m.pgX.choose_spec.choose_spec
  have := hs θ
  rw [abs_norm] at this
  exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
    (PolyGrowth.C_nonneg hs))

lemma κb_le_Kb {θ : Par N} {g : Fin (N + 1) → ℝ} (h : ‖θ‖ ≤ 1 + ‖g‖) : m.κb θ ≤ m.Kb g := by
  have hs := m.pgκ.choose_spec.choose_spec
  exact ((le_abs_self _).trans (hs θ)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (PolyGrowth.C_nonneg hs))

lemma Rb_nonneg (g : Fin (N + 1) → ℝ) : 0 ≤ m.Rb g :=
  mul_nonneg (PolyGrowth.C_nonneg m.pgX.choose_spec.choose_spec) (by positivity)

lemma Kb_nonneg (g : Fin (N + 1) → ℝ) : 0 ≤ m.Kb g :=
  mul_nonneg (PolyGrowth.C_nonneg m.pgκ.choose_spec.choose_spec) (by positivity)

lemma continuous_Rb : Continuous m.Rb := by unfold Rb; fun_prop
lemma continuous_Kb : Continuous m.Kb := by unfold Kb; fun_prop

lemma pgRb : PolyGrowth m.Rb := (((polyGrowth_const 2).add polyGrowth_norm).pow _).const_mul _
lemma pgKb : PolyGrowth m.Kb := (((polyGrowth_const 2).add polyGrowth_norm).pow _).const_mul _

end FrozenCGMT.Frozen.Core

namespace FrozenCGMT.Frozen.Model

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (m : Model E N)

/-- **`thm:blockdef`, `lem:apriori` (deterministic part)**:
`‖x(θ)‖ ≤ (|b| Σ‖n_c‖ ‖g‖ + ‖∇f(0)‖)/μ`. -/
lemma norm_X_le (θ : Par N) : ‖m.X θ‖ ≤ (|θ.2.1| * ‖θ.2.2‖ * m.Kn + ‖m.gf 0‖) / m.μ := by
  refine (m.X_spec θ).2.trans (div_le_div_of_nonneg_right ?_ m.hμ.le)
  refine (m.hJ _).trans ?_
  have : m.gradΩ θ 0 = (∑ c, (θ.2.1 * θ.2.2 c) • m.nv c) + m.gf 0 := by simp [Data.gradΩ]
  rw [this]
  exact (norm_add_le _ _).trans (by gcongr; exact Core.norm_sum_smul_le _ _ _)

lemma norm_U_le (o : Obs E) (θ : Par N) : ‖m.U o θ‖ ≤ ‖o.gΦ (m.X θ)‖ / m.μ :=
  m.norm_le_of_Hop θ _ (m.U_spec o θ)

end FrozenCGMT.Frozen.Model
