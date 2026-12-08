/-
**The causal row problems** (`def:rows` for MSR actions, the first half of the proof of `lem:causal-fp`).

* `SOk Y S`: an Onsager matrix `S` which is symmetric, supported on primal–dual pairs and strictly causal for `Y`.
* `RowFam Ξ Y τ`: a family of causal row functions, indexed by the row input `ξ ∈ Ξ`.
* `sol ξ S z`: the solution of `z + ∇f_ξ(y) + S y = 0`, where `z` is a noise on the dual coordinates. It is the `m`-th
  iterate of the update map. `sol_unique`: it is the only solution with vanishing duals. `resp ξ S z`: the inverse of
  the Hessian there.
* `norm_sol_le`, `norm_resp_le`: bounds. `continuous_sol`, `continuous_resp`: joint continuity in `(ξ, z)`.
* `resp_supp`: **the response is supported on primal–dual pairs, and a primal variable responds only to sources at its
  own or an earlier level.** `resp_symm`: it is symmetric.
* `sol_loc`, `resp_loc`: **up to level `r`, the solution and the response depend only on the noise and on the rows of
  `S` at dual coordinates of level at most `r`.**
-/
import FrozenCGMT.MSR.GD
import FrozenCGMT.Frozen.RowIID

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge

variable {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K]

local notation "EK" => EuclideanSpace ℝ K

/-- Iterates of a jointly continuous map are continuous in the parameter. -/
lemma continuous_iter_of {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Zero G] {T : X → G → G}
    (h : Continuous fun q : X × G => T q.1 q.2) (k : ℕ) : Continuous fun x => (T x)^[k] 0 := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp_rw [Function.iterate_succ_apply']
    exact h.comp (continuous_id.prodMk ih)

/-- The inverse of a continuous family of invertible operators is continuous. -/
lemma continuous_inv_of {X G : Type*} [TopologicalSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {f : X → G →L[ℝ] G} (hf : Continuous f) (h : ∀ x, (f x).IsInvertible) :
    Continuous fun x => (f x).inverse := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨e, he⟩ := h x
  have h1 := NormedRing.inverse_continuousAt (ContinuousLinearEquiv.toUnit e)
  rw [ContinuousLinearMap.ringInverse_eq_inverse] at h1
  have he' : ((ContinuousLinearEquiv.toUnit e : (G →L[ℝ] G)ˣ) : G →L[ℝ] G) = f x := he
  rw [he'] at h1
  exact h1.comp (f := f) hf.continuousAt

/-- If two points agree strictly before level `r`, the derivatives of a causal map there agree up to level `r`. -/
lemma Lay.Caus.deriv_loc {Y : Lay K} {T : EuclideanSpace ℝ K → EuclideanSpace ℝ K} (h : Y.Caus T)
    (hd : Differentiable ℝ T) {r : ℕ} {x x' : EuclideanSpace ℝ K} (hx : ∀ i, Y.lev i < r → x i = x' i)
    (v : EuclideanSpace ℝ K) (i : K) (hi : Y.lev i ≤ r) : fderiv ℝ T x v i = fderiv ℝ T x' v i := by
  have key : ∀ y : EuclideanSpace ℝ K, HasDerivAt (fun t : ℝ => T (y + t • v) i) (fderiv ℝ T y v i) 0 := fun y => by
    have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
    have hd' : HasFDerivAt T (fderiv ℝ T y) (y + (0:ℝ) • v) := by simpa using (hd y).hasFDerivAt
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 (hd'.comp_hasDerivAt 0 hl)
  have e : (fun t : ℝ => T (x + t • v) i) = fun t : ℝ => T (x' + t • v) i := by
    funext t
    exact h r _ _ (fun j hj => by simp [hx j hj]) i hi
  have h1 := key x
  rw [e] at h1
  exact h1.unique (key x')

/-- Admissible Onsager matrices (see the module docstring). -/
structure SOk (Y : Lay K) (S : Matrix K K ℝ) : Prop where
  sym : Sᵀ = S
  ne : ∀ a b, S a b ≠ 0 → Y.prim a = !Y.prim b ∧ (Y.prim a = false → Y.lev b < Y.lev a)

/-- A family of causal rows. -/
structure RowFam (Ξ : Type*) [TopologicalSpace Ξ] (Y : Lay K) (τ : Type*) [Fintype τ] where
  R : Ξ → RowN K τ
  ok : ∀ ξ, (R ξ).Ok Y
  cB : ℝ
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  hcB : 0 ≤ cB
  hc₁ : 0 ≤ c₁
  hB : ∀ ξ, ‖(R ξ).B‖ ≤ cB
  hbd : ∀ ξ, (R ξ).Bd c₁ c₂ c₃
  cont_gr : Continuous fun p : Ξ × EuclideanSpace ℝ K => (R p.1).gr (Y.Pr p.2)
  cont_d : Continuous fun p : Ξ × EuclideanSpace ℝ K => fderiv ℝ (R p.1).gr (Y.Pr p.2)

namespace RowFam

variable {Ξ : Type*} [TopologicalSpace Ξ] {Y : Lay K} (F : RowFam Ξ Y τ)

/-- The bound on `∇²f` at primal points. -/
noncomputable def cH : ℝ := F.cB + Fintype.card τ * (F.c₁ * 2)

lemma cH_nonneg : 0 ≤ F.cH := by
  unfold cH; have := F.hcB; have := F.hc₁; positivity

lemma fderiv_le (ξ : Ξ) (y : EK) : ‖fderiv ℝ (F.R ξ).gr (Y.Pr y)‖ ≤ F.cH :=
  (RowN.bound1 (F.hbd ξ) fun t => (F.ok ξ).d_zero y t).trans (add_le_add_left (F.hB ξ) _)

/-- The update map `y ↦ P y - J(z_dual + ∇f_ξ(P y) + S P y)`. -/
noncomputable def Tr (ξ : Ξ) (S : Matrix K K ℝ) (z y : EK) : EK :=
  Y.Pr y - Y.Js ((z - Y.Pr z) + (F.R ξ).gr (Y.Pr y) + mclm S (Y.Pr y))

/-- The solution of the row problem. -/
noncomputable def sol (ξ : Ξ) (S : Matrix K K ℝ) (z : EK) : EK := (F.Tr ξ S z)^[Y.m] 0

/-- The Hessian at the solution. -/
noncomputable def hess (ξ : Ξ) (S : Matrix K K ℝ) (z : EK) : EK →L[ℝ] EK :=
  fderiv ℝ (F.R ξ).gr (F.sol ξ S z) + mclm S

/-- The response. -/
noncomputable def resp (ξ : Ξ) (S : Matrix K K ℝ) (z : EK) : EK →L[ℝ] EK := (F.hess ξ S z).inverse

/-- An entry of the response. -/
noncomputable def rE (ξ : Ξ) (S : Matrix K K ℝ) (z : EK) (a b : K) : ℝ := F.resp ξ S z (ev b) a

/-! ### A row as causal data -/

/-- The row problem as frozen-path data without couplings. The only source is the noise. -/
noncomputable def data (ξ : Ξ) {S : Matrix K K ℝ} (hS : SOk Y S) (z : EK) :
    Frozen.Data (EuclideanSpace ℝ K) 0 where
  M _ := 0
  nv _ := z - Y.Pr z
  S0 := mclm S
  gf := (F.R ξ).gr
  hgf := (F.R ξ).contDiff_gr
  symM _ v w := by simp
  symS := mclm_symm hS.sym
  symf := (F.R ξ).sym_gr
  split _ := Or.inl rfl
  g3 := RowN.pg2 (F.hbd ξ)

/-- The parameter `(0, 1, 1)`. -/
def θ1 : Frozen.Par 0 := (0, 1, fun _ => 1)

lemma grad_data (ξ : Ξ) {S : Matrix K K ℝ} (hS : SOk Y S) (z : EK) (θ : Frozen.Par 0) (y : EK) :
    (F.data ξ hS z).gradΩ θ y = (θ.2.1 * θ.2.2 0) • (z - Y.Pr z) + (F.R ξ).gr y + θ.2.1 ^ 2 • mclm S y := by
  simp [Frozen.Data.gradΩ, data]

lemma Hop_data (ξ : Ξ) {S : Matrix K K ℝ} (hS : SOk Y S) (z y : EK) :
    (F.data ξ hS z).Hop θ1 y = fderiv ℝ (F.R ξ).gr y + mclm S := by
  ext1 w
  rw [Frozen.Data.Hop_apply]
  simp [data, θ1]

lemma Tm_data (ξ : Ξ) {S : Matrix K K ℝ} (hS : SOk Y S) (z : EK) :
    Tm Y (F.data ξ hS z) θ1 = F.Tr ξ S z := by
  funext y
  rw [Tm, grad_data, Tr]
  simp [θ1]

omit [Fintype τ] in
/-- `S P y` at a dual coordinate only sees primal columns at strictly earlier levels. -/
lemma mclm_loc {S : Matrix K K ℝ} (hS : SOk Y S) {q : ℕ} {x y : EK} (h : ∀ i, Y.lev i < q → x i = y i)
    (b : K) (hb : Y.lev b ≤ q) : mclm S (Y.Pr x) b = mclm S (Y.Pr y) b := by
  rw [mclm_apply, mclm_apply]
  refine sum_congr rfl fun d _ => ?_
  by_cases h0 : S b d = 0
  · simp [h0]
  · obtain ⟨hp, hl⟩ := hS.ne b d h0
    rw [Lay.Pr_apply, Lay.Pr_apply]
    by_cases hd : Y.prim d = true
    · rw [hd] at hp
      rw [h d (lt_of_lt_of_le (hl (by simpa using hp)) hb)]
    · simp [hd]

lemma cdata (ξ : Ξ) {S : Matrix K K ℝ} (hS : SOk Y S) (z : EK) : CData Y (F.data ξ hS z) where
  sM _ x := by simp [data]
  sS x := by
    show Y.Pr (mclm S x) + mclm S (Y.Pr x) = mclm S x
    ext a
    rw [PiLp.add_apply, Lay.Pr_apply, mclm_apply, mclm_apply]
    have key : ∀ b, S a b * Y.Pr x b = if Y.prim a = true then 0 else S a b * x b := fun b => by
      rw [Lay.Pr_apply]
      by_cases h : S a b = 0
      · simp [h]
      · have hp := (hS.ne a b h).1
        cases hb : Y.prim b <;> simp [hp, hb]
    simp_rw [key]
    by_cases h : Y.prim a = true <;> simp [h]
  nd _ := by
    show Y.Pr (z - Y.Pr z) = 0
    rw [map_sub, Y.Pr_Pr, sub_self]
  gp x := (F.ok ξ).gp x
  sw x v := (F.ok ξ).sw x v
  caus θ := by
    intro q x y hxy i hi
    have h1 : (Y.Pr x - Y.Js ((F.R ξ).gr (Y.Pr x))) i = (Y.Pr y - Y.Js ((F.R ξ).gr (Y.Pr y))) i :=
      (F.ok ξ).caus q x y hxy i hi
    have h2 := mclm_loc hS hxy (Y.pr i) (by rw [Y.lev_pr]; exact hi)
    have e : ∀ u, Tm Y (F.data ξ hS z) θ u i = (Y.Pr u - Y.Js ((F.R ξ).gr (Y.Pr u))) i -
        Y.ε i * ((θ.2.1 * θ.2.2 0) * (z - Y.Pr z) (Y.pr i) + θ.2.1 ^ 2 * mclm S (Y.Pr u) (Y.pr i)) := fun u => by
      rw [Tm, grad_data]
      simp only [PiLp.sub_apply, Lay.Js_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e, e, h1, h2]

section Basic

variable {S : Matrix K K ℝ} (hS : SOk Y S) (ξ : Ξ)
variable (z : EuclideanSpace ℝ K)

lemma X_data : (F.cdata ξ hS z).X θ1 = F.sol ξ S z := by
  unfold CData.X sol
  rw [F.Tm_data ξ hS z]

include hS

/-- The duals of the solution vanish. -/
lemma Pr_sol : Y.Pr (F.sol ξ S z) = F.sol ξ S z := by
  rw [← F.X_data hS]; exact (F.cdata ξ hS z).X_dual _

/-- **The solution is the only one with vanishing duals.** -/
lemma sol_unique {y : EK} (hy : Y.Pr y = y) (h : (z - Y.Pr z) + (F.R ξ).gr y + mclm S y = 0) :
    y = F.sol ξ S z := by
  rw [← F.X_data hS]
  refine ((F.cdata ξ hS z).stat_iff θ1 hy).1 ?_
  rw [grad_data]
  simpa [θ1] using h

omit hS in
/-- `κ = (2 + c_H + ‖S‖)^{m-1}`. -/
noncomputable def κr (S : Matrix K K ℝ) : ℝ := (2 + F.cH + ‖(mclm S : EK →L[ℝ] EK)‖) ^ (Y.m - 1)

omit hS in
lemma κr_nonneg (S : Matrix K K ℝ) : 0 ≤ F.κr S := by
  unfold κr; have := F.cH_nonneg; positivity

lemma κb_data : CData.κb Y (F.data ξ hS z) F.cH θ1 = F.κr S := by
  unfold CData.κb CData.βb κr
  congr 1
  simp [data, θ1]
  ring

/-- `‖sol‖ ≤ κ(‖z‖ + ‖∇f_ξ(0)‖)`. -/
lemma norm_sol_le : ‖F.sol ξ S z‖ ≤ F.κr S * (‖z‖ + ‖(F.R ξ).gr 0‖) := by
  have h := (F.cdata ξ hS z).norm_X_le F.cH_nonneg (F.fderiv_le ξ) θ1
  rw [X_data, κb_data, grad_data] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (F.κr_nonneg S))
  have h1 : ‖z - Y.Pr z‖ ≤ ‖z‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [Y.pyth z]
    linarith [sq_nonneg ‖Y.Pr z‖]
  simp only [θ1, mul_one, one_smul, map_zero, smul_zero, add_zero]
  exact (norm_add_le _ _).trans (add_le_add_left h1 _)

lemma norm_le_hess (v : EK) : ‖v‖ ≤ F.κr S * ‖F.hess ξ S z v‖ := by
  have h := (F.cdata ξ hS z).norm_le_Hop F.cH_nonneg (F.fderiv_le ξ) θ1 v
  rwa [X_data, κb_data, Hop_data] at h

lemma hess_inv : (F.hess ξ S z).IsInvertible :=
  isInvertible_of_injective fun v w h => by
    have h1 := F.norm_le_hess hS ξ z (v - w)
    rw [map_sub, h, sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

lemma hess_resp (v : EK) : F.hess ξ S z (F.resp ξ S z v) = v := by
  obtain ⟨e, he⟩ := F.hess_inv hS ξ z
  simp [resp, ← he]

lemma norm_resp_le (v : EK) : ‖F.resp ξ S z v‖ ≤ F.κr S * ‖v‖ := by
  have h := F.norm_le_hess hS ξ z (F.resp ξ S z v)
  rwa [F.hess_resp hS] at h

lemma resp_unique {v w : EK} (h : F.hess ξ S z v = w) : v = F.resp ξ S z w := by
  have h1 := F.norm_le_hess hS ξ z (v - F.resp ξ S z w)
  rw [map_sub, h, F.hess_resp hS, sub_self, norm_zero, mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

lemma abs_rE_le (a b : K) : |F.rE ξ S z a b| ≤ F.κr S := by
  have h1 : |F.rE ξ S z a b| ≤ ‖F.resp ξ S z (ev b)‖ := PiLp.norm_apply_le (F.resp ξ S z (ev b)) a
  have h2 := F.norm_resp_le hS ξ z (ev b)
  rw [norm_ev, mul_one] at h2
  exact h1.trans h2

lemma hess_sym (v w : EK) : ⟪F.hess ξ S z v, w⟫ = ⟪v, F.hess ξ S z w⟫ := by
  simp only [hess, ContinuousLinearMap.add_apply, inner_add_left, inner_add_right]
  rw [(F.R ξ).sym_gr, mclm_symm hS.sym]

/-- **The response is symmetric.** -/
lemma resp_symm (a b : K) : F.rE ξ S z a b = F.rE ξ S z b a := by
  unfold rE
  rw [← inner_ev a, ← inner_ev b]
  conv_lhs => rw [← F.hess_resp hS ξ z (ev a)]
  rw [F.hess_sym hS, F.hess_resp hS, real_inner_comm]

lemma hess_swap (v : EK) : F.hess ξ S z v - Y.Pr (F.hess ξ S z v) = F.hess ξ S z (Y.Pr v) := by
  have h := (F.cdata ξ hS z).hess_swap θ1 v
  rwa [X_data, Hop_data] at h

lemma hess_inj {v w : EK} (h : F.hess ξ S z v = F.hess ξ S z w) : v = w := by
  rw [F.resp_unique hS ξ z h, ← F.resp_unique hS ξ z rfl]

/-- The response to a dual source is primal. -/
lemma Pr_resp {b : K} (hb : Y.prim b = false) : Y.Pr (F.resp ξ S z (ev b)) = F.resp ξ S z (ev b) := by
  refine F.hess_inj hS ξ z ?_
  rw [← F.hess_swap hS, F.hess_resp hS, RowN.Pr_ev]
  simp [hb]

/-- The response to a primal source is dual. -/
lemma Pr_resp' {b : K} (hb : Y.prim b = true) : Y.Pr (F.resp ξ S z (ev b)) = 0 := by
  refine F.hess_inj hS ξ z ?_
  rw [← F.hess_swap hS, F.hess_resp hS, RowN.Pr_ev, map_zero]
  simp [hb]

omit hS in
/-- The row part of the update map. -/
noncomputable def Ur (ξ : Ξ) (x : EK) : EK := Y.Pr x - Y.Js ((F.R ξ).gr (Y.Pr x))

omit hS in
lemma hasFDerivAt_Ur (x : EK) : HasFDerivAt (F.Ur ξ)
    (Y.Pr - Y.Js.comp ((fderiv ℝ (F.R ξ).gr (Y.Pr x)).comp Y.Pr)) x := by
  have hd : DifferentiableAt ℝ (F.R ξ).gr (Y.Pr x) := (F.R ξ).contDiff_gr.differentiable (by norm_num) _
  exact Y.Pr.hasFDerivAt.sub (Y.Js.hasFDerivAt.comp x (hd.hasFDerivAt.comp x Y.Pr.hasFDerivAt))

/-- **The response to a dual source solves a forward recursion.** -/
lemma resp_rec {b : K} (hb : Y.prim b = false) (i : K) :
    F.resp ξ S z (ev b) i = fderiv ℝ (F.Ur ξ) (F.sol ξ S z) (F.resp ξ S z (ev b)) i -
      Y.ε i * mclm S (Y.Pr (F.resp ξ S z (ev b))) (Y.pr i) + Y.ε i * (if Y.pr i = b then 1 else 0) := by
  set y := F.resp ξ S z (ev b) with hy
  have hp : Y.Pr y = y := F.Pr_resp hS ξ z hb
  have h := F.hess_resp hS ξ z (ev b)
  rw [← hy] at h
  have h' : (fderiv ℝ (F.R ξ).gr (F.sol ξ S z) y + mclm S y) (Y.pr i) = ev b (Y.pr i) := by
    rw [← h]; rfl
  rw [PiLp.add_apply, ev_apply] at h'
  rw [(F.hasFDerivAt_Ur ξ _).fderiv, F.Pr_sol hS, ← h', hp]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, hp, PiLp.sub_apply, Lay.Js_apply]
  ring

/-- **Causality of the response**: a primal variable does not respond to sources at later levels. -/
lemma resp_caus {b : K} (hb : Y.prim b = false) : ∀ (q : ℕ) (i : K), Y.lev i = q → q < Y.lev b →
    F.resp ξ S z (ev b) i = 0 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro i hi hq
    have h0 : ∀ j, Y.lev j < q → F.resp ξ S z (ev b) j = (0 : EK) j := fun j hj => ih _ hj j rfl (hj.trans hq)
    rw [F.resp_rec hS ξ z hb]
    have hc := ((F.ok ξ).caus.deriv_caus (F.hasFDerivAt_Ur ξ (F.sol ξ S z)).differentiableAt) q _ _ h0 i hi.le
    have hc' : fderiv ℝ (F.Ur ξ) (F.sol ξ S z) (F.resp ξ S z (ev b)) i = 0 := by
      refine hc.trans ?_
      rw [map_zero]; rfl
    have hm := mclm_loc hS h0 (Y.pr i) (by rw [Y.lev_pr]; exact hi.le)
    rw [hc', hm, if_neg (fun e => by rw [← e, Y.lev_pr] at hq; omega)]
    simp

/-- **The support of the response.** -/
theorem resp_supp (a b : K) (h : F.rE ξ S z a b ≠ 0) :
    Y.prim a = !Y.prim b ∧ (Y.prim a = true → Y.lev b ≤ Y.lev a) := by
  cases hb : Y.prim b
  · have hp := F.Pr_resp hS ξ z hb
    have ha : Y.prim a = true := by
      by_contra h0
      refine h ?_
      unfold rE
      rw [← hp, Lay.Pr_apply, if_neg h0]
    refine ⟨by rw [ha]; rfl, fun _ => ?_⟩
    by_contra hl
    exact h (F.resp_caus hS ξ z hb _ a rfl (not_le.1 hl))
  · have hp := F.Pr_resp' hS ξ z hb
    have ha : Y.prim a = false := by
      by_contra h0
      have h1 : Y.prim a = true := by simpa using h0
      refine h ?_
      have := congrArg (fun x : EK => x a) hp
      simpa [Lay.Pr_apply, h1, rE] using this
    exact ⟨by rw [ha]; rfl, fun h1 => by rw [ha] at h1; cases h1⟩

end Basic

/-! ### Locality in the level -/

section Loc

variable {S S' : Matrix K K ℝ} (hS : SOk Y S) (hS' : SOk Y S') (ξ : Ξ)
variable {z z' : EuclideanSpace ℝ K} {r : ℕ}
variable (hz : ∀ d, Y.prim d = false → Y.lev d ≤ r → z d = z' d)
  (hSS : ∀ d b, Y.prim d = false → Y.lev d ≤ r → S d b = S' d b)

include hS hS' hSS in
omit [Fintype τ] in
lemma mclm_loc' (y : EK) (b : K) (hb : Y.lev b ≤ r) : mclm S (Y.Pr y) b = mclm S' (Y.Pr y) b := by
  rw [mclm_apply, mclm_apply]
  refine sum_congr rfl fun d _ => ?_
  cases hp : Y.prim b
  · rw [hSS b d hp hb]
  · have key : ∀ {A : Matrix K K ℝ}, SOk Y A → A b d * Y.Pr y d = 0 := fun {A} hA => by
      by_cases h : A b d = 0
      · rw [h, zero_mul]
      · have h1 := (hA.ne b d h).1
        rw [hp] at h1
        have h2 : Y.prim d = false := by simpa using h1.symm
        simp [Lay.Pr_apply, h2]
    rw [key hS, key hS']

include hS hS' hz hSS

/-- **Locality of the solution.** -/
theorem sol_loc (i : K) (hi : Y.lev i ≤ r) : F.sol ξ S z i = F.sol ξ S' z' i := by
  have e : ∀ (A : Matrix K K ℝ) (x y : EK) (j : K), F.Tr ξ A x y j = F.Ur ξ y j -
      Y.ε j * ((x - Y.Pr x) (Y.pr j) + mclm A (Y.Pr y) (Y.pr j)) := fun A x y j => by
    simp only [Tr, Ur, PiLp.sub_apply, Lay.Js_apply, PiLp.add_apply]; ring
  have hk : ∀ k i, Y.lev i ≤ r → (F.Tr ξ S z)^[k] 0 i = (F.Tr ξ S' z')^[k] 0 i := fun k => by
    induction k with
    | zero => intro i _; rfl
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, e]
      have hl : Y.lev (Y.pr i) ≤ r := by rw [Y.lev_pr]; exact hi
      have h1 : F.Ur ξ ((F.Tr ξ S z)^[k] 0) i = F.Ur ξ ((F.Tr ξ S' z')^[k] 0) i :=
        (F.ok ξ).caus r _ _ (fun j hj => ih j hj.le) i hi
      have h2 := mclm_loc hS (fun j hj => ih j (le_of_lt hj)) (Y.pr i) hl
      have h3 := mclm_loc' hS hS' hSS ((F.Tr ξ S' z')^[k] 0) (Y.pr i) hl
      have h4 : (z - Y.Pr z) (Y.pr i) = (z' - Y.Pr z') (Y.pr i) := by
        rw [PiLp.sub_apply, PiLp.sub_apply, Lay.Pr_apply, Lay.Pr_apply]
        cases hp : Y.prim (Y.pr i)
        · simp [hz _ hp hl]
        · simp
      rw [h1, h2, h3, h4]
  exact hk Y.m i hi

/-- **Locality of the response.** -/
theorem resp_loc {b : K} (hb : Y.prim b = false) : ∀ (q : ℕ) (i : K), Y.lev i = q → q ≤ r →
    F.rE ξ S z i b = F.rE ξ S' z' i b := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro i hi hq
    have h0 : ∀ j, Y.lev j < q → F.resp ξ S z (ev b) j = F.resp ξ S' z' (ev b) j := fun j hj =>
      ih _ hj j rfl (hj.le.trans hq)
    have hl : Y.lev (Y.pr i) ≤ q := by rw [Y.lev_pr]; exact hi.le
    have hdiff : Differentiable ℝ (F.Ur ξ) := fun x => (F.hasFDerivAt_Ur ξ x).differentiableAt
    unfold rE
    rw [F.resp_rec hS ξ z hb, F.resp_rec hS' ξ z' hb]
    have h1 := ((F.ok ξ).caus.deriv_caus (hdiff (F.sol ξ S z))) q _ _ h0 i hi.le
    have h2 : fderiv ℝ (F.Ur ξ) (F.sol ξ S z) (F.resp ξ S' z' (ev b)) i =
        fderiv ℝ (F.Ur ξ) (F.sol ξ S' z') (F.resp ξ S' z' (ev b)) i :=
      (F.ok ξ).caus.deriv_loc hdiff
        (fun j hj => F.sol_loc hS hS' ξ hz hSS j ((le_of_lt hj).trans hq)) _ i hi.le
    have h3 := mclm_loc hS h0 (Y.pr i) hl
    have h4 := mclm_loc' hS hS' hSS (F.resp ξ S' z' (ev b)) (Y.pr i) (hl.trans hq)
    have h1' : fderiv ℝ (F.Ur ξ) (F.sol ξ S z) (F.resp ξ S z (ev b)) i =
      fderiv ℝ (F.Ur ξ) (F.sol ξ S z) (F.resp ξ S' z' (ev b)) i := h1
    rw [h1', h2, h3, h4]

end Loc

/-! ### Continuity -/

lemma continuous_Tr (S : Matrix K K ℝ) :
    Continuous fun q : (Ξ × EuclideanSpace ℝ K) × EuclideanSpace ℝ K => F.Tr q.1.1 S q.1.2 q.2 := by
  have hp : Continuous fun q : (Ξ × EuclideanSpace ℝ K) × EuclideanSpace ℝ K => (q.1.1, q.2) := by fun_prop
  have h1 := Continuous.comp (g := fun p : Ξ × EuclideanSpace ℝ K => (F.R p.1).gr (Y.Pr p.2))
    (f := fun q : (Ξ × EuclideanSpace ℝ K) × EuclideanSpace ℝ K => (q.1.1, q.2)) F.cont_gr hp
  have key : ∀ {G : (Ξ × EuclideanSpace ℝ K) × EuclideanSpace ℝ K → EuclideanSpace ℝ K}, Continuous G →
      Continuous fun q : (Ξ × EuclideanSpace ℝ K) × EuclideanSpace ℝ K =>
        Y.Pr q.2 - Y.Js ((q.1.2 - Y.Pr q.1.2) + G q + mclm S (Y.Pr q.2)) := fun hG => by fun_prop
  exact key h1

lemma continuous_sol (S : Matrix K K ℝ) :
    Continuous fun p : Ξ × EuclideanSpace ℝ K => F.sol p.1 S p.2 :=
  continuous_iter_of (T := fun p : Ξ × EuclideanSpace ℝ K => F.Tr p.1 S p.2) (F.continuous_Tr S) Y.m

variable {S : Matrix K K ℝ} (hS : SOk Y S)

include hS

lemma continuous_hess : Continuous fun p : Ξ × EK => F.hess p.1 S p.2 := by
  have hp : Continuous fun p : Ξ × EuclideanSpace ℝ K => (p.1, F.sol p.1 S p.2) :=
    continuous_fst.prodMk (F.continuous_sol S)
  have h : Continuous fun p : Ξ × EuclideanSpace ℝ K => fderiv ℝ (F.R p.1).gr (Y.Pr (F.sol p.1 S p.2)) :=
    Continuous.comp (g := fun p : Ξ × EuclideanSpace ℝ K => fderiv ℝ (F.R p.1).gr (Y.Pr p.2))
      (f := fun p : Ξ × EuclideanSpace ℝ K => (p.1, F.sol p.1 S p.2)) F.cont_d hp
  simp_rw [F.Pr_sol hS] at h
  exact h.add continuous_const

lemma continuous_resp : Continuous fun p : Ξ × EK => F.resp p.1 S p.2 :=
  continuous_inv_of (F.continuous_hess hS) fun p => F.hess_inv hS p.1 p.2

lemma continuous_rE (a b : K) : Continuous fun p : Ξ × EK => F.rE p.1 S p.2 a b :=
  (co a).continuous.comp ((F.continuous_resp hS).clm_apply continuous_const)

end RowFam

end FrozenCGMT.MSR
