/-
**`lem:regs` (`C¹` on `(0,1)` and integral form of the increments)** for `E Φ(x_s)`, `E V(s)` and
`E tr(Π H_s⁻¹)`.

Each right-hand side (`RHS o`, `RHSV`, and the `s`-free extension `RHS2ext P` agreeing with `RHS2 P s`
on `(0,1)` via `κΨdd_X`/`κΨdd_ψ`) is continuous on `Par N` with polynomial growth. Dominated
convergence therefore gives continuity of the three derivatives on `[0,1]`, whence:
* `contDiffOn_EΦ`, `contDiffOn_EV`, `contDiffOn_EΨ`: the three expectations are `C¹` on `(0,1)`;
* `O1_integral_eq`, `V_integral_eq`, `O2_integral_eq`: their increments on `[0,1]` equal the
  interval integrals of the right-hand sides of `prop:O1`, `prop:V` and `prop:O2`.
-/
import FrozenCGMT.Frozen.O2

open RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Frozen.Core

open Data

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (m : Core E N)

private lemma cont_sum {α β : Type*} [TopologicalSpace α] {s : Finset β} {f : β → α → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma pg_sum {β : Type*} {s : Finset β} {f : β → Par N → ℝ}
    (hf : ∀ i ∈ s, PolyGrowth (f i)) : PolyGrowth (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyGrowth_const (E := Par N) 0
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Continuity on `[0,1]` of expectations of continuous polynomial-growth functions of `θ` -/

lemma continuousOn_E_θ {F : Par N → ℝ} (hc : Continuous F) (hpg : PolyGrowth F) :
    ContinuousOn (fun s => ∫ g, F (thS s g) ∂(gaussPi (N + 1))) (Set.Icc 0 1) := by
  obtain ⟨C, k, hC⟩ := hpg
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg (F 0)).trans (hC 0); simpa using this
  refine continuousOn_of_dominated (bound := fun g => C * (2 + ‖g‖) ^ k)
    (fun s _ => (hc.comp (continuous_th _ _)).aestronglyMeasurable)
    (fun s hs => Filter.Eventually.of_forall fun g => ?_) ?_
    (Filter.Eventually.of_forall fun g => (hc.comp (continuous_thS_g g)).continuousOn)
  · rw [Real.norm_eq_abs]
    have hle : 1 + ‖thS s g‖ ≤ 2 + ‖g‖ := by linarith [norm_thS_le hs g]
    exact (hC (thS s g)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [norm_nonneg (thS s g)]) hle k) hC0)
  · exact ((((polyGrowth_const 2).add polyGrowth_norm).pow k).const_mul C).integrable (by fun_prop)

lemma contDiffOn_of_hasDerivAt_Ioo {F F' : ℝ → ℝ}
    (hF' : ContinuousOn F' (Set.Ioo 0 1))
    (hd : ∀ s ∈ Set.Ioo (0:ℝ) 1, HasDerivAt F (F' s) s) :
    ContDiffOn ℝ 1 F (Set.Ioo 0 1) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, ?_⟩
  refine hF'.congr fun s hs => ?_
  rw [derivWithin_of_isOpen isOpen_Ioo hs, (hd s hs).deriv]

lemma integral_eq_sub_Ioo {F F' : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc 0 1)) (hF' : ContinuousOn F' (Set.Icc 0 1))
    (hd : ∀ s ∈ Set.Ioo (0:ℝ) 1, HasDerivAt F (F' s) s) :
    ∫ s in (0:ℝ)..1, F' s = F 1 - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF
    (fun s hs => hd s hs) (hF'.intervalIntegrable_of_Icc zero_le_one)

/-! ### `lem:regs` for `E Φ(x_s)` (`prop:O1`) -/

private lemma continuous_Tc (o : Obs E) (c : Fin (N + 1)) : Continuous (fun θ => m.Tc o θ c) := by
  have hX := m.contDiff_X.continuous
  have hU := (m.contDiff_U o).continuous
  have hHi := m.contDiff_HiX.continuous
  have hD3 := m.contDiff_D3X.continuous
  have hDgΦ : Continuous (fun θ => fderiv ℝ o.gΦ (m.X θ)) :=
    (o.hgΦ.continuous_fderiv one_ne_zero).comp hX
  have hq : Continuous (fun θ => m.HiX θ (m.M c (m.X θ))) :=
    hHi.clm_apply ((m.M c).continuous.comp hX)
  have hr : Continuous (fun θ => m.HiX θ (m.nv c)) := hHi.clm_apply continuous_const
  have e : (fun θ => m.Tc o θ c) = fun θ =>
      ⟪m.U o θ, m.M c (m.HiX θ (m.M c (m.X θ)))⟫
        - ⟪m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ))) (m.U o θ), m.HiX θ (m.M c (m.X θ))⟫ / 2
        + ⟪fderiv ℝ o.gΦ (m.X θ) (m.HiX θ (m.M c (m.X θ))), m.HiX θ (m.M c (m.X θ))⟫ / 2
        + ⟪m.D3 (m.X θ) (m.HiX θ (m.nv c)) (m.U o θ), m.HiX θ (m.nv c)⟫ / 2
        - ⟪fderiv ℝ o.gΦ (m.X θ) (m.HiX θ (m.nv c)), m.HiX θ (m.nv c)⟫ / 2 := by
    funext θ; rfl
  rw [e]
  exact (((((hU.inner ((m.M c).continuous.comp hq)).sub
    (((hD3.clm_apply hq).clm_apply hU).inner hq |>.div_const 2)).add
    ((hDgΦ.clm_apply hq).inner hq |>.div_const 2)).add
    (((hD3.clm_apply hr).clm_apply hU).inner hr |>.div_const 2)).sub
    ((hDgΦ.clm_apply hr).inner hr |>.div_const 2))

private lemma pgP_U (o : Obs E) : PolyGrowth (fun θ : Par N => ‖m.U o θ‖) :=
  (m.pgκ.mul (m.pgP_comp_X o.p1)).of_le fun θ => by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact ((m.HiX θ).le_opNorm _).trans (mul_le_mul_of_nonneg_right (m.norm_HiX_le_κ θ) (norm_nonneg _))

private lemma pgP_q (c : Fin (N + 1)) : PolyGrowth (fun θ : Par N => ‖m.HiX θ (m.M c (m.X θ))‖) :=
  (m.pgκ.mul (m.pgP_X.const_mul ‖m.M c‖)).of_le fun θ => by
    rw [abs_of_nonneg (norm_nonneg _)]
    refine ((m.HiX θ).le_opNorm _).trans ?_
    exact mul_le_mul (m.norm_HiX_le_κ θ) ((m.M c).le_opNorm _) (norm_nonneg _) (m.κb_nonneg θ)

private lemma pgP_r (c : Fin (N + 1)) : PolyGrowth (fun θ : Par N => ‖m.HiX θ (m.nv c)‖) :=
  (m.pgκ.const_mul ‖m.nv c‖).of_le fun θ => by
    rw [abs_of_nonneg (norm_nonneg _)]
    calc ‖m.HiX θ (m.nv c)‖ ≤ ‖m.HiX θ‖ * ‖m.nv c‖ := (m.HiX θ).le_opNorm _
      _ ≤ m.κb θ * ‖m.nv c‖ := mul_le_mul_of_nonneg_right (m.norm_HiX_le_κ θ) (norm_nonneg _)
      _ = ‖m.nv c‖ * m.κb θ := mul_comm _ _

private lemma pgP_Tc (o : Obs E) (c : Fin (N + 1)) : PolyGrowth (fun θ => m.Tc o θ c) := by
  have hU := m.pgP_U o
  have hq := m.pgP_q c
  have hr := m.pgP_r c
  have hD3 := m.pgP_D3
  have hD2Φ : PolyGrowth (fun θ : Par N => ‖fderiv ℝ o.gΦ (m.X θ)‖) := m.pgP_comp_X o.p2
  refine (((((hU.mul (hq.const_mul ‖m.M c‖)).add
      (((hD3.mul hq).mul hU).mul hq |>.const_mul (1/2))).add
      ((hD2Φ.mul hq).mul hq |>.const_mul (1/2))).add
      (((hD3.mul hr).mul hU).mul hr |>.const_mul (1/2))).add
      ((hD2Φ.mul hr).mul hr |>.const_mul (1/2))).of_le fun θ => ?_
  set q := m.HiX θ (m.M c (m.X θ))
  set r := m.HiX θ (m.nv c)
  have b1 : |⟪m.U o θ, m.M c q⟫| ≤ ‖m.U o θ‖ * (‖m.M c‖ * ‖q‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((m.M c).le_opNorm q) (norm_nonneg _))
  have b2 : |⟪m.D3 (m.X θ) q (m.U o θ), q⟫ / 2| ≤ 1 / 2 * (‖m.D3 (m.X θ)‖ * ‖q‖ * ‖m.U o θ‖ * ‖q‖) := by
    rw [abs_div, abs_two, div_eq_inv_mul, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact ((m.D3 (m.X θ) q).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((m.D3 (m.X θ)).le_opNorm _) (norm_nonneg _))
  have b3 : |⟪fderiv ℝ o.gΦ (m.X θ) q, q⟫ / 2| ≤ 1 / 2 * (‖fderiv ℝ o.gΦ (m.X θ)‖ * ‖q‖ * ‖q‖) := by
    rw [abs_div, abs_two, div_eq_inv_mul, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((fderiv ℝ o.gΦ (m.X θ)).le_opNorm _) (norm_nonneg _))
  have b4 : |⟪m.D3 (m.X θ) r (m.U o θ), r⟫ / 2| ≤ 1 / 2 * (‖m.D3 (m.X θ)‖ * ‖r‖ * ‖m.U o θ‖ * ‖r‖) := by
    rw [abs_div, abs_two, div_eq_inv_mul, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact ((m.D3 (m.X θ) r).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((m.D3 (m.X θ)).le_opNorm _) (norm_nonneg _))
  have b5 : |⟪fderiv ℝ o.gΦ (m.X θ) r, r⟫ / 2| ≤ 1 / 2 * (‖fderiv ℝ o.gΦ (m.X θ)‖ * ‖r‖ * ‖r‖) := by
    rw [abs_div, abs_two, div_eq_inv_mul, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((fderiv ℝ o.gΦ (m.X θ)).le_opNorm _) (norm_nonneg _))
  show |⟪m.U o θ, m.M c q⟫ - ⟪m.D3 (m.X θ) q (m.U o θ), q⟫ / 2 +
      ⟪fderiv ℝ o.gΦ (m.X θ) q, q⟫ / 2 + ⟪m.D3 (m.X θ) r (m.U o θ), r⟫ / 2 -
      ⟪fderiv ℝ o.gΦ (m.X θ) r, r⟫ / 2| ≤ _
  have t1 := abs_sub (⟪m.U o θ, m.M c q⟫ - ⟪m.D3 (m.X θ) q (m.U o θ), q⟫ / 2 +
      ⟪fderiv ℝ o.gΦ (m.X θ) q, q⟫ / 2 + ⟪m.D3 (m.X θ) r (m.U o θ), r⟫ / 2)
      (⟪fderiv ℝ o.gΦ (m.X θ) r, r⟫ / 2)
  have t2 := abs_add_le (⟪m.U o θ, m.M c q⟫ - ⟪m.D3 (m.X θ) q (m.U o θ), q⟫ / 2 +
      ⟪fderiv ℝ o.gΦ (m.X θ) q, q⟫ / 2) (⟪m.D3 (m.X θ) r (m.U o θ), r⟫ / 2)
  have t3 := abs_add_le (⟪m.U o θ, m.M c q⟫ - ⟪m.D3 (m.X θ) q (m.U o θ), q⟫ / 2)
      (⟪fderiv ℝ o.gΦ (m.X θ) q, q⟫ / 2)
  have t4 := abs_sub ⟪m.U o θ, m.M c q⟫ (⟪m.D3 (m.X θ) q (m.U o θ), q⟫ / 2)
  linarith

private lemma continuous_RHS (o : Obs E) : Continuous (m.RHS o) := by
  unfold RHS
  exact (cont_sum fun c _ => m.continuous_Tc o c).add
    ((m.contDiff_U o).continuous.inner (m.S0.continuous.comp m.contDiff_X.continuous))

private lemma pgP_RHS (o : Obs E) : PolyGrowth (m.RHS o) := by
  unfold RHS
  refine (pg_sum fun c _ => m.pgP_Tc o c).add ?_
  exact ((m.pgP_U o).mul (m.pgP_X.const_mul ‖m.S0‖)).of_le fun θ =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (m.S0.le_opNorm _) (norm_nonneg _))

/-- **`lem:regs`**: `s ↦ E Φ(x_s)` is `C¹` on `(0,1)`. -/
theorem contDiffOn_EΦ (o : Obs E) :
    ContDiffOn ℝ 1 (fun s => ∫ g, o.Φ (m.X (thS s g)) ∂(gaussPi (N + 1))) (Set.Ioo 0 1) :=
  contDiffOn_of_hasDerivAt_Ioo
    ((continuousOn_E_θ (m.continuous_RHS o) (m.pgP_RHS o)).mono Set.Ioo_subset_Icc_self)
    (fun _ hs => m.prop_O1 o hs.1 hs.2)

/-- **`lem:regs`**, integral form of `prop:O1`:
`∫₀¹ E[RHS(s)] ds = E Φ(x_1) - E Φ(x_0)`. -/
theorem O1_integral_eq (o : Obs E) :
    ∫ s in (0:ℝ)..1, (∫ g, m.RHS o (thS s g) ∂(gaussPi (N + 1))) =
      (∫ g, o.Φ (m.X (thS 1 g)) ∂(gaussPi (N + 1))) -
        (∫ g, o.Φ (m.X (thS 0 g)) ∂(gaussPi (N + 1))) := by
  have hΦc : Continuous o.Φ := continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt
  obtain ⟨C, k, hC⟩ := o.p0
  have hC0 : 0 ≤ C := by have := (abs_nonneg _).trans (hC 0); simpa using this
  have hcont := m.continuousOn_E (F := fun _ _ x => o.Φ x) (k := k) (hΦc.comp continuous_snd.snd)
    (fun _ _ g x => (hC x).trans (by
      have : 1 ≤ (1 + ‖g‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg g])
      calc C * (1 + ‖x‖) ^ k = C * 1 * (1 + ‖x‖) ^ k := by ring
        _ ≤ C * (1 + ‖g‖) ^ k * (1 + ‖x‖) ^ k := by gcongr))
  exact integral_eq_sub_Ioo hcont (continuousOn_E_θ (m.continuous_RHS o) (m.pgP_RHS o))
    (fun _ hs => m.prop_O1 o hs.1 hs.2)

/-! ### `lem:regs` for `E V(s)` (`prop:V`) -/

private lemma continuous_TV (c : Fin (N + 1)) : Continuous (fun θ => m.TV θ c) := by
  have hX := m.contDiff_X.continuous
  have hHi := m.contDiff_HiX.continuous
  have hMx := (m.M c).continuous.comp hX
  have e : (fun θ => m.TV θ c) = fun θ =>
      -(⟪m.M c (m.X θ), m.HiX θ (m.M c (m.X θ))⟫ / 2) + ⟪m.nv c, m.HiX θ (m.nv c)⟫ / 2 := by
    funext θ; rfl
  rw [e]
  exact ((hMx.inner (hHi.clm_apply hMx)).div_const 2).neg.add
    ((continuous_const.inner (hHi.clm_apply continuous_const)).div_const 2)

private lemma pgP_TV (c : Fin (N + 1)) : PolyGrowth (fun θ => m.TV θ c) := by
  have hq := m.pgP_q c
  have hr := m.pgP_r c
  refine (((m.pgP_X.const_mul ‖m.M c‖).mul hq |>.const_mul (1/2)).add
    ((hr.const_mul ‖m.nv c‖).const_mul (1/2))).of_le fun θ => ?_
  show |-(⟪m.M c (m.X θ), m.HiX θ (m.M c (m.X θ))⟫ / 2) + ⟪m.nv c, m.HiX θ (m.nv c)⟫ / 2| ≤ _
  have b1 : |-(⟪m.M c (m.X θ), m.HiX θ (m.M c (m.X θ))⟫ / 2)| ≤
      1 / 2 * (‖m.M c‖ * ‖m.X θ‖ * ‖m.HiX θ (m.M c (m.X θ))‖) := by
    rw [abs_neg, abs_div, abs_two, div_eq_inv_mul, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((m.M c).le_opNorm _) (norm_nonneg _))
  have b2 : |⟪m.nv c, m.HiX θ (m.nv c)⟫ / 2| ≤ 1 / 2 * (‖m.nv c‖ * ‖m.HiX θ (m.nv c)‖) := by
    rw [abs_div, abs_two, div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
  linarith [abs_add_le (-(⟪m.M c (m.X θ), m.HiX θ (m.M c (m.X θ))⟫ / 2))
    (⟪m.nv c, m.HiX θ (m.nv c)⟫ / 2)]

lemma continuous_RHSV : Continuous m.RHSV := by
  unfold RHSV
  exact (cont_sum fun c _ => m.continuous_TV c).sub
    (((m.S0.continuous.comp m.contDiff_X.continuous).inner m.contDiff_X.continuous).div_const 2)

lemma pgP_RHSV : PolyGrowth m.RHSV := by
  have h1 : PolyGrowth (fun θ => ∑ c, m.TV θ c) := pg_sum fun c _ => m.pgP_TV c
  have h2 : PolyGrowth (fun θ => -(⟪m.S0 (m.X θ), m.X θ⟫ / 2)) :=
    (((m.pgP_X.const_mul ‖m.S0‖).mul m.pgP_X).const_mul (1/2)).of_le fun θ => by
      rw [abs_neg, abs_div, abs_two, div_eq_inv_mul, one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (m.S0.le_opNorm _) (norm_nonneg _))
  have h3 : (fun θ => ∑ c, m.TV θ c + -(⟪m.S0 (m.X θ), m.X θ⟫ / 2)) = m.RHSV := by
    funext θ; simp [RHSV, sub_eq_add_neg]
  rw [← h3]; exact h1.add h2

/-- **`lem:regs`**: `s ↦ E V(s)` is `C¹` on `(0,1)`. -/
theorem contDiffOn_EV {f : E → ℝ} (hf : ∀ z, HasFDerivAt f (innerSL ℝ (m.gf z)) z)
    (pf : PolyGrowth f) :
    ContDiffOn ℝ 1 (fun s => ∫ g, m.Ω f (thS s g) (m.X (thS s g)) ∂(gaussPi (N + 1))) (Set.Ioo 0 1) :=
  contDiffOn_of_hasDerivAt_Ioo
    ((continuousOn_E_θ m.continuous_RHSV m.pgP_RHSV).mono Set.Ioo_subset_Icc_self)
    (fun _ hs => m.prop_V hf pf hs.1 hs.2)

/-- **`lem:regs`**, integral form of `prop:V`:
`∫₀¹ E[RHSV(s)] ds = E V(1) - E V(0)`. -/
theorem V_integral_eq {f : E → ℝ} (hf : ∀ z, HasFDerivAt f (innerSL ℝ (m.gf z)) z)
    (pf : PolyGrowth f) :
    ∫ s in (0:ℝ)..1, (∫ g, m.RHSV (thS s g) ∂(gaussPi (N + 1))) =
      (∫ g, m.Ω f (thS 1 g) (m.X (thS 1 g)) ∂(gaussPi (N + 1))) -
        (∫ g, m.Ω f (thS 0 g) (m.X (thS 0 g)) ∂(gaussPi (N + 1))) :=
  integral_eq_sub_Ioo (m.continuousOn_EV hf pf) (continuousOn_E_θ m.continuous_RHSV m.pgP_RHSV)
    (fun _ hs => m.prop_V hf pf hs.1 hs.2)

/-! ### `lem:regs` for `E tr(Π H_s⁻¹)` (`prop:O2`) -/

open Classical in
/-- `s`-free extension of `κ_c ∂²_{g_c} Ψ` to all `θ ∈ Par N` (agrees with `κ s c * Ψdd P (thS s g) c`
on `(0,1)` by `κΨdd_X` and `κΨdd_ψ`). -/
noncomputable def T2ext (P : E →L[ℝ] E) (θ : Par N) (c : Fin (N + 1)) : ℝ :=
  if m.M c ≠ 0 then
    trL (m.Nop P θ ∘L (m.M c - m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ)))) ∘L m.HiX θ ∘L
        (m.M c - m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ))))) -
      trL (m.Nop P θ ∘L m.D4 (m.X θ) (m.HiX θ (m.M c (m.X θ))) (m.HiX θ (m.M c (m.X θ)))) / 2 -
      ⟪m.vv P θ, m.M c (m.HiX θ (m.M c (m.X θ)))⟫ +
      ⟪m.vv P θ, m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ))) (m.HiX θ (m.M c (m.X θ)))⟫ / 2
  else
    -trL (m.Nop P θ ∘L m.D3 (m.X θ) (m.HiX θ (m.nv c)) ∘L m.HiX θ ∘L
        m.D3 (m.X θ) (m.HiX θ (m.nv c))) +
      trL (m.Nop P θ ∘L m.D4 (m.X θ) (m.HiX θ (m.nv c)) (m.HiX θ (m.nv c))) / 2 -
      ⟪m.vv P θ, m.D3 (m.X θ) (m.HiX θ (m.nv c)) (m.HiX θ (m.nv c))⟫ / 2

/-- `s`-free extension of `RHS2 P s θ` to all `θ ∈ Par N`. -/
noncomputable def RHS2ext (P : E →L[ℝ] E) (θ : Par N) : ℝ :=
  (∑ c, m.T2ext P θ c) + m.Sterm P θ

lemma RHS2_eq_RHS2ext (P : E →L[ℝ] E) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (g : Fin (N + 1) → ℝ) :
    m.RHS2 P s (thS s g) = m.RHS2ext P (thS s g) := by
  unfold RHS2 RHS2ext
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold T2ext
  by_cases hM : m.M c ≠ 0
  · rw [if_pos hM]; exact m.κΨdd_X P h0 g c hM
  · rw [if_neg hM]; exact m.κΨdd_ψ P h1 g c (not_ne_iff.mp hM)

private lemma continuous_vv (P : E →L[ℝ] E) : Continuous (m.vv P) := by
  have hN := (m.contDiff_Nop P).continuous
  have hD3 := m.contDiff_D3X.continuous
  have hHi := m.contDiff_HiX.continuous
  have hellN : Continuous (m.ellN P) := by
    unfold ellN
    exact continuous_const.clm_comp
      (((ContinuousLinearMap.compL ℝ E E E).continuous.comp hN).clm_comp hD3)
  exact hHi.clm_apply ((InnerProductSpace.toDual ℝ E).symm.continuous.comp hellN)

private lemma pgP_vv (P : E →L[ℝ] E) : PolyGrowth (fun θ : Par N => ‖m.vv P θ‖) :=
  ((m.pgκ.mul ((m.pgP_cN P).mul m.pgP_D3)).const_mul (Tn (E := E))).of_le fun θ => by
    rw [abs_of_nonneg (norm_nonneg _)]
    have hell : ‖m.ellN P θ‖ ≤ Tn (E := E) * (m.cN P θ * ‖m.D3 (m.X θ)‖) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by
        have := Tn_nonneg (E := E); have := m.cN_nonneg P θ; positivity) fun z => ?_
      change |trL (m.Nop P θ ∘L m.D3 (m.X θ) z)| ≤ _
      refine (m.abs_trL_N_le P θ (m.D3 (m.X θ) z)).trans ?_
      have := Tn_nonneg (E := E); have := m.cN_nonneg P θ
      have hDz : ‖m.D3 (m.X θ) z‖ ≤ ‖m.D3 (m.X θ)‖ * ‖z‖ := (m.D3 (m.X θ)).le_opNorm z
      calc Tn (E := E) * (m.cN P θ * ‖m.D3 (m.X θ) z‖)
          ≤ Tn (E := E) * (m.cN P θ * (‖m.D3 (m.X θ)‖ * ‖z‖)) := by gcongr
        _ = Tn (E := E) * (m.cN P θ * ‖m.D3 (m.X θ)‖) * ‖z‖ := by ring
    have hdual : ‖(InnerProductSpace.toDual ℝ E).symm (m.ellN P θ)‖ = ‖m.ellN P θ‖ :=
      LinearIsometryEquiv.norm_map _ _
    calc ‖m.vv P θ‖ ≤ ‖m.HiX θ‖ * ‖(InnerProductSpace.toDual ℝ E).symm (m.ellN P θ)‖ :=
          (m.HiX θ).le_opNorm _
      _ = ‖m.HiX θ‖ * ‖m.ellN P θ‖ := by rw [hdual]
      _ ≤ m.κb θ * (Tn (E := E) * (m.cN P θ * ‖m.D3 (m.X θ)‖)) :=
          mul_le_mul (m.norm_HiX_le_κ θ) hell (norm_nonneg _) (m.κb_nonneg θ)
      _ = Tn (E := E) * (m.κb θ * (m.cN P θ * ‖m.D3 (m.X θ)‖)) := by ring

private lemma continuous_T2ext (P : E →L[ℝ] E) (c : Fin (N + 1)) :
    Continuous (fun θ => m.T2ext P θ c) := by
  have hX := m.contDiff_X.continuous
  have hHi := m.contDiff_HiX.continuous
  have hN := (m.contDiff_Nop P).continuous
  have hD3 := m.contDiff_D3X.continuous
  have hD4 : Continuous (fun θ => m.D4 (m.X θ)) :=
    ((m.hgf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
      |>.continuous_fderiv one_ne_zero).comp hX
  have hvv := m.continuous_vv P
  unfold T2ext
  by_cases hM : m.M c ≠ 0
  · simp only [if_pos hM]
    have hq : Continuous (fun θ => m.HiX θ (m.M c (m.X θ))) :=
      hHi.clm_apply ((m.M c).continuous.comp hX)
    have hEt : Continuous (fun θ => m.M c - m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ)))) :=
      continuous_const.sub (hD3.clm_apply hq)
    exact (((((trL (E := E)).continuous.comp (hN.clm_comp (hEt.clm_comp (hHi.clm_comp hEt)))).sub
      (((trL (E := E)).continuous.comp (hN.clm_comp ((hD4.clm_apply hq).clm_apply hq))).div_const 2)).sub
      (hvv.inner ((m.M c).continuous.comp hq))).add
      ((hvv.inner ((hD3.clm_apply hq).clm_apply hq)).div_const 2))
  · simp only [if_neg hM]
    have hr : Continuous (fun θ => m.HiX θ (m.nv c)) := hHi.clm_apply continuous_const
    have hD3r : Continuous (fun θ => m.D3 (m.X θ) (m.HiX θ (m.nv c))) := hD3.clm_apply hr
    exact (((((trL (E := E)).continuous.comp (hN.clm_comp (hD3r.clm_comp (hHi.clm_comp hD3r)))).neg).add
      (((trL (E := E)).continuous.comp (hN.clm_comp ((hD4.clm_apply hr).clm_apply hr))).div_const 2)).sub
      ((hvv.inner (hD3r.clm_apply hr)).div_const 2))

private lemma pgP_T2ext (P : E →L[ℝ] E) (g4 : PolyGrowth (fun z => ‖m.D4 z‖)) (c : Fin (N + 1)) :
    PolyGrowth (fun θ => m.T2ext P θ c) := by
  have hD4 : PolyGrowth (fun θ : Par N => ‖m.D4 (m.X θ)‖) := m.pgP_comp_X g4
  have hvv := m.pgP_vv P
  have hT := Tn_nonneg (E := E)
  unfold T2ext
  by_cases hM : m.M c ≠ 0
  · simp only [if_pos hM]
    have hq := m.pgP_q c
    have hEt : PolyGrowth (fun θ : Par N => ‖m.M c - m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ)))‖) := by
      refine ((polyGrowth_const (E := Par N) ‖m.M c‖).add (m.pgP_D3.mul hq)).of_le fun θ => ?_
      rw [abs_of_nonneg (norm_nonneg _)]
      have h1 : ‖m.M c - m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ)))‖ ≤
          ‖m.M c‖ + ‖m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ)))‖ := norm_sub_le _ _
      have h2 : ‖m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ)))‖ ≤
          ‖m.D3 (m.X θ)‖ * ‖m.HiX θ (m.M c (m.X θ))‖ := (m.D3 (m.X θ)).le_opNorm _
      linarith
    have p1 : PolyGrowth (fun θ : Par N =>
        trL (m.Nop P θ ∘L (m.M c - m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ)))) ∘L m.HiX θ ∘L
          (m.M c - m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ)))))) :=
      (((m.pgP_cN P).mul ((hEt.mul m.pgκ).mul hEt)).const_mul (Tn (E := E))).of_le fun θ => by
        set q := m.HiX θ (m.M c (m.X θ))
        set Et := m.M c - m.D3 (m.X θ) q
        have hcN := m.cN_nonneg P θ
        refine (m.abs_trL_N_le P θ (Et ∘L m.HiX θ ∘L Et)).trans ?_
        have h1 : ‖Et ∘L m.HiX θ ∘L Et‖ ≤ ‖Et‖ * m.κb θ * ‖Et‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
            have h2 : ‖m.HiX θ ∘L Et‖ ≤ m.κb θ * ‖Et‖ :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right (m.norm_HiX_le_κ θ) (norm_nonneg _))
            calc ‖Et‖ * ‖m.HiX θ ∘L Et‖ ≤ ‖Et‖ * (m.κb θ * ‖Et‖) :=
                  mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
              _ = ‖Et‖ * m.κb θ * ‖Et‖ := by ring)
        gcongr
    have p2 : PolyGrowth (fun θ : Par N =>
        -(trL (m.Nop P θ ∘L m.D4 (m.X θ) (m.HiX θ (m.M c (m.X θ))) (m.HiX θ (m.M c (m.X θ)))) / 2)) :=
      ((((m.pgP_cN P).mul ((hD4.mul hq).mul hq)).const_mul (Tn (E := E))).const_mul (1/2)).of_le fun θ => by
        set q := m.HiX θ (m.M c (m.X θ))
        have hcN := m.cN_nonneg P θ
        rw [abs_neg, abs_div, abs_two, div_eq_inv_mul, one_div]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (m.abs_trL_N_le P θ _).trans ?_
        have h1 : ‖m.D4 (m.X θ) q q‖ ≤ ‖m.D4 (m.X θ)‖ * ‖q‖ * ‖q‖ :=
          ((m.D4 (m.X θ) q).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right ((m.D4 (m.X θ)).le_opNorm _) (norm_nonneg _))
        gcongr
    have p3 : PolyGrowth (fun θ : Par N => -⟪m.vv P θ, m.M c (m.HiX θ (m.M c (m.X θ)))⟫) :=
      (hvv.mul (hq.const_mul ‖m.M c‖)).of_le fun θ => by
        rw [abs_neg]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((m.M c).le_opNorm _) (norm_nonneg _))
    have p4 : PolyGrowth (fun θ : Par N =>
        ⟪m.vv P θ, m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ))) (m.HiX θ (m.M c (m.X θ)))⟫ / 2) :=
      ((hvv.mul ((m.pgP_D3.mul hq).mul hq)).const_mul (1/2)).of_le fun θ => by
        set q := m.HiX θ (m.M c (m.X θ))
        rw [abs_div, abs_two, div_eq_inv_mul, one_div]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact ((m.D3 (m.X θ) q).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((m.D3 (m.X θ)).le_opNorm _) (norm_nonneg _))
    have hsum : (fun θ : Par N =>
        trL (m.Nop P θ ∘L (m.M c - m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ)))) ∘L m.HiX θ ∘L
            (m.M c - m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ))))) -
          trL (m.Nop P θ ∘L m.D4 (m.X θ) (m.HiX θ (m.M c (m.X θ))) (m.HiX θ (m.M c (m.X θ)))) / 2 -
          ⟪m.vv P θ, m.M c (m.HiX θ (m.M c (m.X θ)))⟫ +
          ⟪m.vv P θ, m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ))) (m.HiX θ (m.M c (m.X θ)))⟫ / 2) =
        fun θ => (trL (m.Nop P θ ∘L (m.M c - m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ)))) ∘L m.HiX θ ∘L
            (m.M c - m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ))))) +
          -(trL (m.Nop P θ ∘L m.D4 (m.X θ) (m.HiX θ (m.M c (m.X θ))) (m.HiX θ (m.M c (m.X θ)))) / 2)) +
          (-⟪m.vv P θ, m.M c (m.HiX θ (m.M c (m.X θ)))⟫ +
          ⟪m.vv P θ, m.D3 (m.X θ) (m.HiX θ (m.M c (m.X θ))) (m.HiX θ (m.M c (m.X θ)))⟫ / 2) := by
      funext θ; ring
    rw [hsum]
    exact (p1.add p2).add (p3.add p4)
  · simp only [if_neg hM]
    have hr := m.pgP_r c
    have hD3r : PolyGrowth (fun θ : Par N => ‖m.D3 (m.X θ) (m.HiX θ (m.nv c))‖) :=
      (m.pgP_D3.mul hr).of_le fun θ => by
        rw [abs_of_nonneg (norm_nonneg _)]; exact (m.D3 (m.X θ)).le_opNorm _
    have p1 : PolyGrowth (fun θ : Par N =>
        -trL (m.Nop P θ ∘L m.D3 (m.X θ) (m.HiX θ (m.nv c)) ∘L m.HiX θ ∘L
          m.D3 (m.X θ) (m.HiX θ (m.nv c)))) :=
      (((m.pgP_cN P).mul ((hD3r.mul m.pgκ).mul hD3r)).const_mul (Tn (E := E))).of_le fun θ => by
        set r := m.HiX θ (m.nv c)
        set D3r := m.D3 (m.X θ) r
        have hcN := m.cN_nonneg P θ
        rw [abs_neg]
        refine (m.abs_trL_N_le P θ (D3r ∘L m.HiX θ ∘L D3r)).trans ?_
        have h1 : ‖D3r ∘L m.HiX θ ∘L D3r‖ ≤ ‖D3r‖ * m.κb θ * ‖D3r‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
            have h2 : ‖m.HiX θ ∘L D3r‖ ≤ m.κb θ * ‖D3r‖ :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right (m.norm_HiX_le_κ θ) (norm_nonneg _))
            calc ‖D3r‖ * ‖m.HiX θ ∘L D3r‖ ≤ ‖D3r‖ * (m.κb θ * ‖D3r‖) :=
                  mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
              _ = ‖D3r‖ * m.κb θ * ‖D3r‖ := by ring)
        gcongr
    have p2 : PolyGrowth (fun θ : Par N =>
        trL (m.Nop P θ ∘L m.D4 (m.X θ) (m.HiX θ (m.nv c)) (m.HiX θ (m.nv c))) / 2) :=
      ((((m.pgP_cN P).mul ((hD4.mul hr).mul hr)).const_mul (Tn (E := E))).const_mul (1/2)).of_le fun θ => by
        set r := m.HiX θ (m.nv c)
        have hcN := m.cN_nonneg P θ
        rw [abs_div, abs_two, div_eq_inv_mul, one_div]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (m.abs_trL_N_le P θ _).trans ?_
        have h1 : ‖m.D4 (m.X θ) r r‖ ≤ ‖m.D4 (m.X θ)‖ * ‖r‖ * ‖r‖ :=
          ((m.D4 (m.X θ) r).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right ((m.D4 (m.X θ)).le_opNorm _) (norm_nonneg _))
        gcongr
    have p3 : PolyGrowth (fun θ : Par N =>
        -(⟪m.vv P θ, m.D3 (m.X θ) (m.HiX θ (m.nv c)) (m.HiX θ (m.nv c))⟫ / 2)) :=
      ((hvv.mul ((m.pgP_D3.mul hr).mul hr)).const_mul (1/2)).of_le fun θ => by
        set r := m.HiX θ (m.nv c)
        rw [abs_neg, abs_div, abs_two, div_eq_inv_mul, one_div]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact ((m.D3 (m.X θ) r).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((m.D3 (m.X θ)).le_opNorm _) (norm_nonneg _))
    have hsum : (fun θ : Par N =>
        -trL (m.Nop P θ ∘L m.D3 (m.X θ) (m.HiX θ (m.nv c)) ∘L m.HiX θ ∘L
            m.D3 (m.X θ) (m.HiX θ (m.nv c))) +
          trL (m.Nop P θ ∘L m.D4 (m.X θ) (m.HiX θ (m.nv c)) (m.HiX θ (m.nv c))) / 2 -
          ⟪m.vv P θ, m.D3 (m.X θ) (m.HiX θ (m.nv c)) (m.HiX θ (m.nv c))⟫ / 2) =
        fun θ => (-trL (m.Nop P θ ∘L m.D3 (m.X θ) (m.HiX θ (m.nv c)) ∘L m.HiX θ ∘L
            m.D3 (m.X θ) (m.HiX θ (m.nv c))) +
          trL (m.Nop P θ ∘L m.D4 (m.X θ) (m.HiX θ (m.nv c)) (m.HiX θ (m.nv c))) / 2) +
          -(⟪m.vv P θ, m.D3 (m.X θ) (m.HiX θ (m.nv c)) (m.HiX θ (m.nv c))⟫ / 2) := by
      funext θ; ring
    rw [hsum]
    exact (p1.add p2).add p3

private lemma continuous_RHS2ext (P : E →L[ℝ] E) : Continuous (m.RHS2ext P) :=
  (cont_sum fun c _ => m.continuous_T2ext P c).add (m.continuous_Sterm P)

private lemma pgP_RHS2ext (P : E →L[ℝ] E) (g4 : PolyGrowth (fun z => ‖m.D4 z‖)) :
    PolyGrowth (m.RHS2ext P) :=
  (pg_sum fun c _ => m.pgP_T2ext P g4 c).add (m.pgP_Sterm P)

/-- **`lem:regs`**: `s ↦ E tr(Π H_s⁻¹)` is `C¹` on `(0,1)`. -/
theorem contDiffOn_EΨ (P : E →L[ℝ] E) (g4 : PolyGrowth (fun z => ‖m.D4 z‖)) :
    ContDiffOn ℝ 1 (fun s => ∫ g, m.Ψ P (thS s g) ∂(gaussPi (N + 1))) (Set.Ioo 0 1) := by
  have hc := (continuousOn_E_θ (m.continuous_RHS2ext P) (m.pgP_RHS2ext P g4)).mono
    Set.Ioo_subset_Icc_self
  refine contDiffOn_of_hasDerivAt_Ioo hc fun s hs => ?_
  have heq : (∫ g, m.RHS2 P s (thS s g) ∂(gaussPi (N + 1))) =
      ∫ g, m.RHS2ext P (thS s g) ∂(gaussPi (N + 1)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun g => m.RHS2_eq_RHS2ext P hs.1 hs.2 g)
  rw [← heq]
  exact m.prop_O2 P g4 hs.1 hs.2

/-- **`lem:regs`**, integral form of `prop:O2`:
`∫₀¹ E[RHS2(s)] ds = E tr(Π H_1⁻¹) - E tr(Π H_0⁻¹)`. -/
theorem O2_integral_eq (P : E →L[ℝ] E) (g4 : PolyGrowth (fun z => ‖m.D4 z‖)) :
    ∫ s in (0:ℝ)..1, (∫ g, m.RHS2 P s (thS s g) ∂(gaussPi (N + 1))) =
      (∫ g, m.Ψ P (thS 1 g) ∂(gaussPi (N + 1))) -
        (∫ g, m.Ψ P (thS 0 g) ∂(gaussPi (N + 1))) := by
  have hext : ∫ s in (0:ℝ)..1, (∫ g, m.RHS2ext P (thS s g) ∂(gaussPi (N + 1))) =
      (∫ g, m.Ψ P (thS 1 g) ∂(gaussPi (N + 1))) -
        (∫ g, m.Ψ P (thS 0 g) ∂(gaussPi (N + 1))) := by
    refine integral_eq_sub_Ioo (m.continuousOn_EΨ P)
      (continuousOn_E_θ (m.continuous_RHS2ext P) (m.pgP_RHS2ext P g4)) fun s hs => ?_
    have heq : (∫ g, m.RHS2 P s (thS s g) ∂(gaussPi (N + 1))) =
        ∫ g, m.RHS2ext P (thS s g) ∂(gaussPi (N + 1)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun g => m.RHS2_eq_RHS2ext P hs.1 hs.2 g)
    rw [← heq]
    exact m.prop_O2 P g4 hs.1 hs.2
  rw [← hext]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 ∧ s ≠ 1 :=
    (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
  filter_upwards [hne] with s ⟨hs0, hs1⟩ hs
  rw [Set.uIoc_of_le zero_le_one] at hs
  have h0 : 0 < s := hs.1
  have h1 : s < 1 := lt_of_le_of_ne hs.2 hs1
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => m.RHS2_eq_RHS2ext P h0 h1 g)

end FrozenCGMT.Frozen.Core
