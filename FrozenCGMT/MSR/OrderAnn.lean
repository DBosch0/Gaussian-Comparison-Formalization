/-
**`thm:nonconvex`, order parameters in expectation over the row inputs and `X` jointly** (annealed).

For every entry `i` of `(Γ_L, Γ_R, χ_L, χ_R)` at every `s ∈ [0, 1]`,

  `|E ent_i − target_i| ≤ C/√n`,   (`order_mean_ann`)

with `E` over the i.i.d. row inputs and the Gaussian variables, and `C` independent of `n`.

The quenched bound `order` holds only on good row inputs, whose complement has probability `O(1/d²)`, not decaying in
`n`. Here instead:
* on `E₁ = {|dev g0sq| ≤ 1}` (both sides), Grönwall from a nonzero start gives
  `‖β_w(1)‖ ≤ (δ(w) + n^{-1/2}) e^{K₁}`, where `δ(w)` is a sum of the absolute row-average deviations
  (`beta_start`), and `E δ = O(n^{-1/2})` (`avg_abs_dev`);
* for every `w`, `|β_w(1)_i| ≤ B(w) = |target| + 2(1+α)√(momC(c₀(w)))`, with `c₀(w) = ‖∇f_w(0)‖/√n` (`abs_beta_crude`);
* `P(E₁ᶜ) = O(1/n)` (Chebyshev) and `E B² < ∞` if `E‖∇f(0;ξ)‖⁸ < ∞`, so `E[1_{E₁ᶜ} B] = O(n^{-1/2})` by Cauchy–Schwarz.
-/
import FrozenCGMT.MSR.ObsRate
import FrozenCGMT.MSR.HiXs
import FrozenCGMT.W2.RatesIID

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (fro Consts vn)

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "Ix" => (ι ⊕ κ) × K

/-! ### Crude bounds on the entries -/

lemma sum_sq_inl_le (x : Ix → ℝ) (a : K) : ∑ i : ι, x (Sum.inl i, a) ^ 2 ≤ vn x ^ 2 := by
  have e : vn x ^ 2 = ∑ y, x y ^ 2 := by
    rw [Est.vn, Real.sq_sqrt (Est.dot_self_nonneg x)]; simp [dotProduct, sq]
  rw [e, Fintype.sum_prod_type, Fintype.sum_sum_type]
  have h1 : ∑ i : ι, x (Sum.inl i, a) ^ 2 ≤ ∑ i : ι, ∑ c, x (Sum.inl i, c) ^ 2 :=
    sum_le_sum fun i _ => single_le_sum (f := fun c => x (Sum.inl i, c) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
  have h2 : 0 ≤ ∑ j : κ, ∑ c, x (Sum.inr j, c) ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma sum_sq_inr_le (x : Ix → ℝ) (a : K) : ∑ j : κ, x (Sum.inr j, a) ^ 2 ≤ vn x ^ 2 := by
  have e : vn x ^ 2 = ∑ y, x y ^ 2 := by
    rw [Est.vn, Real.sq_sqrt (Est.dot_self_nonneg x)]; simp [dotProduct, sq]
  rw [e, Fintype.sum_prod_type, Fintype.sum_sum_type]
  have h1 : ∑ j : κ, x (Sum.inr j, a) ^ 2 ≤ ∑ j : κ, ∑ c, x (Sum.inr j, c) ^ 2 :=
    sum_le_sum fun i _ => single_le_sum (f := fun c => x (Sum.inr i, c) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
  have h2 : 0 ≤ ∑ i : ι, ∑ c, x (Sum.inl i, c) ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma abs_sum_mul_le {σ : Type*} [Fintype σ] (u v : σ → ℝ) :
    |∑ i, u i * v i| ≤ (∑ i, u i ^ 2 + ∑ i, v i ^ 2) / 2 := by
  rw [← sum_add_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  nlinarith [sq_nonneg (|u i| - |v i|), sq_abs (u i), sq_abs (v i)]

/-- `|Γ_L(x)_{ab}| ≤ n⁻¹‖x‖²`. -/
lemma abs_ΓL_le' (x : Ix → ℝ) (a b : K) : |Est.ΓL x a b| ≤ nR⁻¹ * vn x ^ 2 := by
  unfold Est.ΓL
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_mul_le _ _).trans ?_) (by positivity)
  have := sum_sq_inl_le x a; have := sum_sq_inl_le x b
  linarith

/-- `|Γ_R(x)_{ab}| ≤ p⁻¹‖x‖²`. -/
lemma abs_ΓR_le' (x : Ix → ℝ) (a b : K) : |Est.ΓR x a b| ≤ pR⁻¹ * vn x ^ 2 := by
  unfold Est.ΓR
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_mul_le _ _).trans ?_) (by positivity)
  have := sum_sq_inr_le x a; have := sum_sq_inr_le x b
  linarith

namespace MProb

variable (P : MProb ι κ K τ)

lemma one_le_κb (θ : Frozen.Par (NC ι κ K)) : 1 ≤ P.core.κb θ := by
  show 1 ≤ (1 + CData.βb P.data P.cH θ) ^ (P.S.YL.m - 1)
  have h0 := CData.one_le_βb (D := P.data) P.cH_nonneg θ
  exact one_le_pow₀ (by linarith)

/-- **Crude bound**: `|ent_i(θ)| ≤ 2(1 + α) W(θ)²`, `α = n/p`. -/
lemma abs_entC_le (Q : Consts ι κ) (i : Fin 4 × K × K) (θ : Frozen.Par (NC ι κ K)) :
    |Mask.entC P.core P.S.A i θ| ≤ 2 * (1 + Q.α) * Mask.Wt P.core θ ^ 2 := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hκ := P.one_le_κb θ
  set x := ofLp (P.core.X θ)
  set Z := 1 + ‖P.core.X θ‖ / Real.sqrt nR
  have hZ1 : 1 ≤ Z := by simp only [Z]; have : 0 ≤ ‖P.core.X θ‖ / Real.sqrt nR := by positivity
                         linarith
  have hW : Mask.Wt P.core θ = P.core.κb θ ^ 5 * Z := rfl
  have hκ5 : P.core.κb θ ≤ P.core.κb θ ^ 5 := by
    calc P.core.κb θ = P.core.κb θ ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hκ (by norm_num)
  have hZW : Z ≤ Mask.Wt P.core θ := by rw [hW]; nlinarith [one_le_pow₀ (n := 5) hκ]
  have hκW : P.core.κb θ ≤ Mask.Wt P.core θ := by rw [hW]; nlinarith [one_le_pow₀ (n := 5) hκ]
  have hW1 : 1 ≤ Mask.Wt P.core θ := hZ1.trans hZW
  have hxv : vn (Mask.xcp P.core P.S.A θ) ^ 2 ≤ ‖P.core.X θ‖ ^ 2 := by
    have h : vn (Mask.xcp P.core P.S.A θ) ≤ vn (ofLp (P.core.X θ)) := Mask.vn_xcp_le P.core P.S.A θ
    have e : vn (ofLp (P.core.X θ)) = ‖P.core.X θ‖ := vn_ofLp _
    rw [e] at h
    exact pow_le_pow_left₀ (Est.vn_nonneg _) h 2
  have hxn : nR⁻¹ * ‖P.core.X θ‖ ^ 2 ≤ Z ^ 2 := by
    have hs := Real.sqrt_pos.2 hn
    have e : nR⁻¹ * ‖P.core.X θ‖ ^ 2 = (‖P.core.X θ‖ / Real.sqrt nR) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hn.le]; ring
    rw [e]
    have : 0 ≤ ‖P.core.X θ‖ / Real.sqrt nR := by positivity
    nlinarith
  have hpn : pR⁻¹ = Q.α * nR⁻¹ := by rw [Q.hnp]; field_simp
  have hWW : Mask.Wt P.core θ ≤ Mask.Wt P.core θ ^ 2 := by nlinarith
  have hZ2 : Z ^ 2 ≤ Mask.Wt P.core θ ^ 2 := pow_le_pow_left₀ (by linarith) hZW 2
  have hG := Mask.opLe_Gcp P.core P.S.A θ
  have hκ0 := P.core.κb_nonneg θ
  obtain ⟨k, a, b⟩ := i
  fin_cases k <;> simp only [Mask.entC, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · refine (abs_ΓL_le' _ a b).trans ?_
    have := mul_le_mul_of_nonneg_left hxv (inv_nonneg.2 hn.le)
    nlinarith
  · refine (abs_ΓR_le' _ a b).trans ?_
    have := mul_le_mul_of_nonneg_left hxv (inv_nonneg.2 hp.le)
    rw [hpn] at this ⊢
    nlinarith [mul_le_mul_of_nonneg_left hxn hα.le]
  · refine (abs_χL_le hκ0 hG a b).trans ?_
    nlinarith
  · refine (abs_χR_le hκ0 hG a b).trans ?_
    nlinarith

end MProb

/-! ### Bounds for one row input -/

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-- The target of entry `i`. -/
noncomputable def tgtV (V : KP S) (i : Fin 4 × K × K) : ℝ :=
  ![V.QL i.2.1 i.2.2, V.QR i.2.1 i.2.2, V.χL i.2.1 i.2.2, V.χR i.2.1 i.2.2] i.1

/-- `c₀(w) = ‖∇f_w(0)‖/√n`. -/
noncomputable def c0w (w : (ι → ΞL) × (κ → ΞR)) : ℝ := ‖(P.inst V w.1 w.2).base.gf 0‖ / Real.sqrt nR

/-- The crude bound `B(w)`. -/
noncomputable def Bw (Q : Consts ι κ) (i : Fin 4 × K × K) (w : (ι → ΞL) × (κ → ΞR)) : ℝ :=
  |tgtV V i| + 2 * (1 + Q.α) * Real.sqrt (momC (P.A0 V) (P.G0 V) (P.c0w V w) P.α kR S.YL.m)

lemma Ac_le {Q : Consts ι κ} (hα : Q.α = P.α) (ξ : ι → ΞL) (ς : κ → ΞR) : (P.inst V ξ ς).Ac ≤ P.A0 V := by
  have hn' : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [← hα]; exact np_ratio Q
  have h := (P.inst V ξ ς).norm_S0_le
  rw [hn'] at h
  have h' : ‖(clm (P.inst V ξ ς).S0m : EuclideanSpace ℝ ((ι ⊕ κ) × K) →L[ℝ] _)‖ ≤
    ‖(mclm V.χR : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ +
    P.α * ‖(mclm V.χL : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ := h
  exact add_le_add_right h' _

/-- `E_g W_s⁴ ≤ momC(c₀(w))` for every row input. -/
lemma moment_w {Q : Consts ι κ} (hα : Q.α = P.α) (w : (ι → ΞL) × (κ → ΞR)) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 4 ∂(gaussPi (NC ι κ K + 1)) ≤
      momC (P.A0 V) (P.G0 V) (P.c0w V w) P.α kR S.YL.m := by
  have hn := nR_pos Q
  have hsn := Real.sqrt_pos.2 hn
  have h0 : ‖(P.inst V w.1 w.2).base.gf 0‖ ≤ P.c0w V w * Real.sqrt nR := by
    rw [c0w, div_mul_cancel₀ _ hsn.ne']
  refine ((P.inst V w.1 w.2).moment Q (by unfold c0w; positivity) h0 hs).trans ?_
  rw [P.G0C_inst (V := V) (ξ := w.1) (ς := w.2) hα, hα]
  exact MProb.momC_mono (zero_le_one.trans (P.inst V w.1 w.2).one_le_Ac) (P.Ac_le V hα w.1 w.2)

/-- **Crude bound** for every row input: `|β_w(s)_i| ≤ B(w)`. -/
lemma abs_beta_crude {Q : Consts ι κ} (hα : Q.α = P.α) (w : (ι → ΞL) × (κ → ΞR)) (i : Fin 4 × K × K)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |∫ g, Mask.entC (P.inst V w.1 w.2).core S.A i (θs s g) ∂(gaussPi (NC ι κ K + 1)) - tgtV V i| ≤
      P.Bw V Q i w := by
  set γ := gaussPi (NC ι κ K + 1)
  set m := (P.inst V w.1 w.2).core
  have hW2 : Integrable (fun g => Mask.Wt m (θs s g) ^ 2) γ :=
    (Mask.pg_Wt_s m s 2).integrable (Mask.continuous_Wt_s m s 2).aestronglyMeasurable
  have hW4 : Integrable (fun g => Mask.Wt m (θs s g) ^ 4) γ :=
    (Mask.pg_Wt_s m s 4).integrable (Mask.continuous_Wt_s m s 4).aestronglyMeasurable
  have hα0 : 0 ≤ 1 + Q.α := by have := Q.hα; linarith
  -- `E W² ≤ (E W⁴)^{1/2}`
  have hJ : ∫ g, Mask.Wt m (θs s g) ^ 2 ∂γ ≤ Real.sqrt (∫ g, Mask.Wt m (θs s g) ^ 4 ∂γ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hv := variance_nonneg (fun g => Mask.Wt m (θs s g) ^ 2) γ
    have hm : MemLp (fun g => Mask.Wt m (θs s g) ^ 2) 2 γ :=
      (memLp_two_iff_integrable_sq hW2.aestronglyMeasurable).2
        (hW4.congr (Filter.Eventually.of_forall fun g => by simp only; ring))
    rw [variance_eq_sub hm] at hv
    have e : ∫ g, ((fun g => Mask.Wt m (θs s g) ^ 2) ^ 2) g ∂γ = ∫ g, Mask.Wt m (θs s g) ^ 4 ∂γ := by
      congr 1; ext g; simp only [Pi.pow_apply]; ring
    rw [e] at hv
    linarith
  have hent : Integrable (fun g => Mask.entC m S.A i (θs s g)) γ :=
    (hW2.const_mul (2 * (1 + Q.α))).mono'
      ((Mask.continuous_entC (m := m) (A := S.A) i).comp (Frozen.Core.continuous_th _ _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs]; exact (P.inst V w.1 w.2).abs_entC_le Q i _)
  have h1 : |∫ g, Mask.entC m S.A i (θs s g) ∂γ| ≤ 2 * (1 + Q.α) * ∫ g, Mask.Wt m (θs s g) ^ 2 ∂γ := by
    rw [← integral_const_mul]
    exact (abs_integral_le_integral_abs).trans (integral_mono hent.abs (hW2.const_mul _)
      fun g => (P.inst V w.1 w.2).abs_entC_le Q i _)
  have h2 := mul_le_mul_of_nonneg_left (hJ.trans (Real.sqrt_le_sqrt (P.moment_w V hα w hs))) (by positivity :
    0 ≤ 2 * (1 + Q.α))
  unfold Bw
  have := abs_sub (∫ g, Mask.entC m S.A i (θs s g) ∂γ) (tgtV V i)
  linarith

end PopProb

/-! ### The deviations of the row averages -/

section Dev

variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
variable {Y : Lay K} (F : RowFam Ξ Y τ) (P : Measure Ξ) (Sg T : Matrix K K ℝ)

/-- The sum of the absolute deviations of the row averages entering `Good`. -/
noncomputable def devSum {σ : Type*} [Fintype σ] (ξ : σ → Ξ) : ℝ :=
  (∑ ab : K × K, (|dev P (F.yQ Sg T ab.1 ab.2) ξ| + |dev P (F.yχ Sg T ab.1 ab.2) ξ|)) + |dev P (g0sq F) ξ|

lemma devSum_nonneg {σ : Type*} [Fintype σ] (ξ : σ → Ξ) : 0 ≤ devSum F P Sg T ξ :=
  add_nonneg (sum_nonneg fun _ _ => by positivity) (abs_nonneg _)

lemma good_devSum {σ : Type*} [Fintype σ] (ξ : σ → Ξ) {δ : ℝ} (hδ : devSum F P Sg T ξ ≤ δ) :
    Good F P Sg T δ ξ := by
  have hs : ∀ ab : K × K, |dev P (F.yQ Sg T ab.1 ab.2) ξ| + |dev P (F.yχ Sg T ab.1 ab.2) ξ| ≤
      ∑ ab : K × K, (|dev P (F.yQ Sg T ab.1 ab.2) ξ| + |dev P (F.yχ Sg T ab.1 ab.2) ξ|) := fun ab =>
    single_le_sum (f := fun ab : K × K => |dev P (F.yQ Sg T ab.1 ab.2) ξ| + |dev P (F.yχ Sg T ab.1 ab.2) ξ|)
      (fun _ _ => by positivity) (mem_univ ab)
  have h0 := abs_nonneg (dev P (g0sq F) ξ)
  unfold devSum at hδ
  refine ⟨fun a b => ?_, fun a b => ?_, ?_⟩
  · have := hs (a, b); have := abs_nonneg (dev P (F.yχ Sg T a b) ξ); linarith
  · have := hs (a, b); have := abs_nonneg (dev P (F.yQ Sg T a b) ξ); linarith
  · have : 0 ≤ ∑ ab : K × K, (|dev P (F.yQ Sg T ab.1 ab.2) ξ| + |dev P (F.yχ Sg T ab.1 ab.2) ξ|) :=
      sum_nonneg fun _ _ => by positivity
    linarith

/-- `Σ_ab (√Var y_Q + √Var y_χ) + √Var g0sq`. -/
noncomputable def vS : ℝ :=
  (∑ ab : K × K, (Real.sqrt (variance (F.yQ Sg T ab.1 ab.2) P) + Real.sqrt (variance (F.yχ Sg T ab.1 ab.2) P))) +
    Real.sqrt (variance (g0sq F) P)

lemma vS_nonneg : 0 ≤ vS F P Sg T := add_nonneg (sum_nonneg fun _ _ => by positivity) (Real.sqrt_nonneg _)

lemma integrable_abs_dev {σ : Type*} [Fintype σ] [IsProbabilityMeasure P] {f : Ξ → ℝ} (hf : Integrable f P) :
    Integrable (fun ξ : σ → Ξ => |dev P f ξ|) (Measure.pi fun _ : σ => P) := by
  have mp : ∀ i, MeasurePreserving (Function.eval i) (Measure.pi fun _ : σ => P) P := fun i =>
    measurePreserving_eval _ i
  have hX : ∀ i, Integrable (fun ξ : σ → Ξ => f (ξ i)) (Measure.pi fun _ : σ => P) := fun i =>
    ((mp i).integrable_comp hf.aestronglyMeasurable).2 hf
  exact (((integrable_finsetSum _ fun i _ => hX i).const_mul _).sub (integrable_const _)).abs

lemma integral_abs_dev_le {σ : Type*} [Fintype σ] [Nonempty σ] [IsProbabilityMeasure P] {f : Ξ → ℝ}
    (hf : MemLp f 2 P) :
    ∫ ξ, |dev P f ξ| ∂(Measure.pi fun _ : σ => P) ≤ Real.sqrt (variance f P) / Real.sqrt (Fintype.card σ) := by
  rw [← Real.sqrt_div' _ (Nat.cast_nonneg _)]
  exact avg_abs_dev P hf

/-- **`E δ ≤ v_S/√|σ|`.** -/
theorem int_devSum {σ : Type*} [Fintype σ] [Nonempty σ] [IsProbabilityMeasure P] (hT : SOk Y T)
    (h4 : MemLp (g0sq F) 2 P) :
    Integrable (devSum F P Sg T) (Measure.pi fun _ : σ => P) ∧
      ∫ ξ, devSum F P Sg T ξ ∂(Measure.pi fun _ : σ => P) ≤ vS F P Sg T / Real.sqrt (Fintype.card σ) := by
  obtain ⟨hQ, hχ⟩ := memLp_rows F P Sg hT h4
  set μ := Measure.pi fun _ : σ => P
  have iQ := fun ab : K × K => integrable_abs_dev (σ := σ) P ((hQ ab.1 ab.2).integrable (by norm_num : (1:ENNReal) ≤ 2))
  have iχ := fun ab : K × K => integrable_abs_dev (σ := σ) P ((hχ ab.1 ab.2).integrable (by norm_num : (1:ENNReal) ≤ 2))
  have i0 := integrable_abs_dev (σ := σ) P (h4.integrable (by norm_num : (1:ENNReal) ≤ 2))
  have i1 : Integrable (fun ξ : σ → Ξ => ∑ ab : K × K,
      (|dev P (F.yQ Sg T ab.1 ab.2) ξ| + |dev P (F.yχ Sg T ab.1 ab.2) ξ|)) μ :=
    integrable_finsetSum _ fun ab _ => (iQ ab).add (iχ ab)
  refine ⟨i1.add i0, ?_⟩
  unfold devSum
  rw [integral_add i1 i0]
  have iab : ∀ ab ∈ (univ : Finset (K × K)), Integrable (fun ξ : σ → Ξ =>
      |dev P (F.yQ Sg T ab.1 ab.2) ξ| + |dev P (F.yχ Sg T ab.1 ab.2) ξ|) μ := fun ab _ => (iQ ab).add (iχ ab)
  rw [integral_finsetSum _ iab]
  unfold vS
  rw [add_div, sum_div]
  refine add_le_add (sum_le_sum fun ab _ => ?_) (integral_abs_dev_le P h4)
  rw [integral_add (iQ ab) (iχ ab), add_div]
  exact add_le_add (integral_abs_dev_le P (hQ _ _)) (integral_abs_dev_le P (hχ _ _))

end Dev

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-- `δ(w)`: the deviations on both sides. -/
noncomputable def δw (w : (ι → ΞL) × (κ → ΞR)) : ℝ :=
  devSum P.FL P.PL V.QR (-V.χR) w.1 + devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2

lemma δw_nonneg (w : (ι → ΞL) × (κ → ΞR)) : 0 ≤ P.δw V w :=
  add_nonneg (devSum_nonneg _ _ _ _ _) (devSum_nonneg _ _ _ _ _)

/-- **Grönwall from a nonzero start**: if `|dev g0sq| ≤ 1` on both sides, then
`‖β_w(s)‖ ≤ (δ(w) + n^{-1/2}) e^{K₁}` with `K₁ = Ko V Q 1` independent of `n` and `w`. -/
theorem beta_start {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    (w : (ι → ΞL) × (κ → ΞR)) (hL0 : |dev P.PL (g0sq P.FL) w.1| ≤ 1) (hR0 : |dev P.PR (g0sq P.FR) w.2| ≤ 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖Mask.βC (P.inst V w.1 w.2).coords s‖ ≤ (P.δw V w + Q.s⁻¹) * Real.exp (P.Ko V Q 1) := by
  have hα := H.hα
  have hr : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [← hα]; exact np_ratio Q
  have hsi : 0 ≤ Q.s⁻¹ := inv_nonneg.2 Q.s_pos.le
  set ξ := w.1
  set ς := w.2
  have hδ := P.δw_nonneg V w
  have hL : Good P.FL P.PL V.QR (-V.χR) (P.δw V w) ξ := good_devSum _ _ _ _ _ (by
    unfold δw; linarith [devSum_nonneg P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) ς])
  have hR : Good P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (P.δw V w) ς := good_devSum _ _ _ _ _ (by
    unfold δw; linarith [devSum_nonneg P.FL P.PL V.QR (-V.χR) ξ])
  have hβ := P.beta0_le V ξ ς hr hV hδ hL hR
  have hc0 : 0 ≤ P.c0 1 := Real.sqrt_nonneg _
  have hf0 := P.gf0_le V hα ξ ς hL0 hR0
  have hG : Mask.G0C (P.inst V ξ ς).coords = P.G0 V := by
    show fro V.QR + (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) * fro V.QL = _
    rw [hr]; rfl
  have hM : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, Mask.Wt (P.inst V ξ ς).core (θs s g) ^ 4
      ∂(gaussPi (NC ι κ K + 1)) ≤ P.Mo V 1 := fun s hs => by
    refine ((P.inst V ξ ς).moment Q hc0 hf0 (Set.Ioo_subset_Icc_self hs)).trans ?_
    rw [hG, hα]
    exact MProb.momC_mono (zero_le_one.trans (P.inst V ξ ς).one_le_Ac) (P.Ac_le V hα ξ ς)
  have hB := (P.inst V ξ ς).bhyps H.h3 H.h4 H.hQ
  have hK : Mask.KcC (P.inst V ξ ς).coords Q (P.Mo V 1) = P.Ko V Q 1 := by
    unfold Mask.KcC Mask.KΦC Mask.KΨC Ko
    rw [hG]
  have hpos := (Mask.mask_deriv hB hA (P.inst V ξ ς).g4 hM).1
  have h := Mask.mask_comparison_start hB hA (P.inst V ξ ς).g4 hM s hs
  rw [hK] at h hpos
  have he : Real.exp (P.Ko V Q 1 * s) ≤ Real.exp (P.Ko V Q 1) :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right hpos.le hs.2)
  have h1 : (‖Mask.βC (P.inst V ξ ς).coords 0‖ + Q.s⁻¹) * Real.exp (P.Ko V Q 1 * s) ≤
      (P.δw V w + Q.s⁻¹) * Real.exp (P.Ko V Q 1) :=
    mul_le_mul (by linarith) he (Real.exp_pos _).le (by positivity)
  linarith [h.trans h1]

end PopProb

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

lemma gf0_sq' (ξ : ι → ΞL) (ς : κ → ΞR) :
    ‖(P.inst V ξ ς).base.gf 0‖ ^ 2 = ∑ i, g0sq P.FL (ξ i) + ∑ j, g0sq P.FR (ς j) := by
  set x := (P.inst V ξ ς).base.gf 0 with hx
  rw [← sum_norm_rowL_sq x, Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [hx, RowBase.rowL_gf, map_zero]; rfl
  · refine sum_congr rfl fun j _ => ?_
    rw [hx, RowBase.rowL_gf, map_zero]; rfl

lemma c0w_sq {Q : Consts ι κ} (w : (ι → ΞL) × (κ → ΞR)) :
    P.c0w V w ^ 2 = nR⁻¹ * (∑ i, g0sq P.FL (w.1 i) + ∑ j, g0sq P.FR (w.2 j)) := by
  have hn := nR_pos Q
  rw [c0w, div_pow, Real.sq_sqrt hn.le, gf0_sq']; ring

lemma continuous_c0w : Continuous (P.c0w (ι := ι) (κ := κ) V) := by
  have e : P.c0w (ι := ι) (κ := κ) V = fun w =>
      Real.sqrt (∑ i, g0sq P.FL (w.1 i) + ∑ j, g0sq P.FR (w.2 j)) / Real.sqrt nR := by
    funext w
    rw [c0w, ← gf0_sq', Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  refine (Real.continuous_sqrt.comp ((continuous_finsetSum _ fun i _ => (continuous_g0sq P.FL).comp
    ((continuous_apply i).comp continuous_fst)).add (continuous_finsetSum _ fun j _ =>
    (continuous_g0sq P.FR).comp ((continuous_apply j).comp continuous_snd)))).div_const _

lemma continuous_momC (A G α k : ℝ) (m : ℕ) : Continuous fun c => momC A G c α k m := by
  unfold momC; fun_prop

lemma momC_le (A G c α k : ℝ) (m : ℕ) (hc : 0 ≤ c) :
    momC A G c α k m ≤ momC A G 0 α k m + 2 ^ 16 * (1 + c ^ 8) := by
  have h := add_pow_le' zero_le_one zero_le_one hc 8
  simp only [one_mul, one_pow] at h
  unfold momC
  simp only [add_zero, one_pow]
  nlinarith

/-- The pointwise bound on `B(w)²`. -/
noncomputable def Dw (Q : Consts ι κ) (i : Fin 4 × K × K) (w : (ι → ΞL) × (κ → ΞR)) : ℝ :=
  2 * tgtV V i ^ 2 + 8 * (1 + Q.α) ^ 2 * (momC (P.A0 V) (P.G0 V) 0 P.α kR S.YL.m + 2 ^ 16 * (1 +
    8 * (nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ 4 + Q.α⁻¹ ^ 4 * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ 4))))

/-- `(n⁻¹(Σ_i a_i + Σ_j b_j))⁴ ≤ 8(n⁻¹Σa⁴ + α⁻⁴p⁻¹Σb⁴)`. -/
lemma c0w_pow8_le {Q : Consts ι κ} (w : (ι → ΞL) × (κ → ΞR)) :
    P.c0w V w ^ 8 ≤ 8 * (nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ 4 + Q.α⁻¹ ^ 4 * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ 4)) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have e8 : P.c0w V w ^ 8 = (P.c0w V w ^ 2) ^ 4 := by ring
  rw [e8, P.c0w_sq V (Q := Q) w, mul_add]
  set a := nR⁻¹ * ∑ i, g0sq P.FL (w.1 i)
  have hb : nR⁻¹ * ∑ j, g0sq P.FR (w.2 j) = Q.α⁻¹ * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j)) := by
    rw [Q.hnp]; field_simp
  rw [hb]
  set b := pR⁻¹ * ∑ j, g0sq P.FR (w.2 j)
  have ha0 : 0 ≤ a := mul_nonneg (inv_nonneg.2 hn.le) (sum_nonneg fun _ _ => sq_nonneg _)
  have hb0 : 0 ≤ b := mul_nonneg (inv_nonneg.2 hp.le) (sum_nonneg fun _ _ => sq_nonneg _)
  have pmL : a ^ 4 ≤ nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ 4 := by
    have h := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ : ι => nR⁻¹) (fun i => g0sq P.FL (w.1 i))
      (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) (by simp [card_univ]; field_simp) (fun i _ => sq_nonneg _) 4
    simpa [a, mul_sum] using h
  have pmR : b ^ 4 ≤ pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ 4 := by
    have h := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ : κ => pR⁻¹) (fun j => g0sq P.FR (w.2 j))
      (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) (by simp [card_univ]; field_simp) (fun i _ => sq_nonneg _) 4
    simpa [b, mul_sum] using h
  have hc := add_pow_le' ha0 (inv_nonneg.2 hα.le) hb0 4
  have h4 : (a + Q.α⁻¹ * b) ^ 4 ≤ 8 * (a ^ 4 + Q.α⁻¹ ^ 4 * b ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - (Q.α⁻¹ * b) ^ 2), sq_nonneg (a - Q.α⁻¹ * b), sq_nonneg (a + Q.α⁻¹ * b),
      mul_nonneg ha0 (mul_nonneg (inv_nonneg.2 hα.le) hb0)]
  have hq : 0 ≤ Q.α⁻¹ ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left pmR hq]

/-- `B(w)² ≤ D(w)`. -/
lemma Bw_sq_le {Q : Consts ι κ} (H : P.QHyps Q) (i : Fin 4 × K × K) (w : (ι → ΞL) × (κ → ΞR)) :
    P.Bw V Q i w ^ 2 ≤ P.Dw V Q i w := by
  have hα := Q.hα
  have hc0 : 0 ≤ P.c0w V w := by unfold c0w; positivity
  have hm := momC_le (P.A0 V) (P.G0 V) (P.c0w V w) P.α kR S.YL.m hc0
  have h8 := P.c0w_pow8_le V (Q := Q) w
  set M := momC (P.A0 V) (P.G0 V) (P.c0w V w) P.α kR S.YL.m
  have hW0 : ∀ g : Fin (NC ι κ K + 1) → ℝ, 0 ≤ Mask.Wt (P.inst V w.1 w.2).core (θs 1 g) ^ 4 := fun g => by
    have := (P.inst V w.1 w.2).core.κb_nonneg (θs 1 g)
    have : 0 ≤ Mask.Wt (P.inst V w.1 w.2).core (θs 1 g) := by unfold Mask.Wt; positivity
    positivity
  have hM0 : 0 ≤ M :=
    (integral_nonneg hW0).trans (P.moment_w V H.hα w (s := 1) ⟨zero_le_one, le_rfl⟩)
  unfold Bw Dw
  have hs := Real.sq_sqrt hM0
  have hsq := Real.sqrt_nonneg M
  set t := |tgtV V i|
  have ht : t ^ 2 = tgtV V i ^ 2 := sq_abs _
  have h1 : (t + 2 * (1 + Q.α) * Real.sqrt M) ^ 2 ≤ 2 * t ^ 2 + 8 * (1 + Q.α) ^ 2 * M := by
    nlinarith [sq_nonneg (t - 2 * (1 + Q.α) * Real.sqrt M)]
  have h2 : M ≤ momC (P.A0 V) (P.G0 V) 0 P.α kR S.YL.m + 2 ^ 16 * (1 +
      8 * (nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ 4 + Q.α⁻¹ ^ 4 * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ 4))) := by
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * (1 + Q.α) ^ 2)
  linarith

end PopProb

/-! ### The annealed bound -/

lemma integral_indicator_le_sqrt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) {B : Ω → ℝ} (hB0 : ∀ w, 0 ≤ B w) (hB : MemLp B 2 μ) :
    ∫ w, A.indicator B w ∂μ ≤ Real.sqrt (μ.real A) * Real.sqrt (∫ w, B w ^ 2 ∂μ) := by
  have h1 : MemLp (A.indicator (fun _ => (1:ℝ))) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    exact (memLp_const (1:ℝ)).indicator hA.nullMeasurableSet
  have hB' : MemLp B (ENNReal.ofReal 2) μ := by rw [show ENNReal.ofReal 2 = 2 by simp]; exact hB
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) w)
    (Filter.Eventually.of_forall hB0) h1 hB'
  have e1 : ∫ w, A.indicator (fun _ => (1:ℝ)) w * B w ∂μ = ∫ w, A.indicator B w ∂μ := by
    congr 1; funext w; by_cases hw : w ∈ A <;> simp [hw]
  have e2 : ∫ w, A.indicator (fun _ => (1:ℝ)) w ^ 2 ∂μ = μ.real A := by
    rw [← integral_indicator_one hA]; congr 1; funext w; by_cases hw : w ∈ A <;> simp [hw]
  simp only [Real.rpow_two] at h
  rw [e1, e2] at h
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  exact h

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

lemma integrable_ent_w {Q : Consts ι κ} (w : (ι → ΞL) × (κ → ΞR)) (i : Fin 4 × K × K) (s : ℝ) :
    Integrable (fun g => Mask.entC (P.inst V w.1 w.2).core S.A i (θs s g)) (gaussPi (NC ι κ K + 1)) := by
  set m := (P.inst V w.1 w.2).core
  have hW2 : Integrable (fun g => Mask.Wt m (θs s g) ^ 2) (gaussPi (NC ι κ K + 1)) :=
    (Mask.pg_Wt_s m s 2).integrable (Mask.continuous_Wt_s m s 2).aestronglyMeasurable
  exact (hW2.const_mul (2 * (1 + Q.α))).mono'
    ((Mask.continuous_entC (m := m) (A := S.A) i).comp (Frozen.Core.continuous_th _ _)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs]; exact (P.inst V w.1 w.2).abs_entC_le Q i _)

lemma int_abs_ent_le {Q : Consts ι κ} (hα : Q.α = P.α) (w : (ι → ΞL) × (κ → ΞR)) (i : Fin 4 × K × K)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, ‖Mask.entC (P.inst V w.1 w.2).core S.A i (θs s g)‖ ∂(gaussPi (NC ι κ K + 1)) ≤ P.Bw V Q i w := by
  set γ := gaussPi (NC ι κ K + 1)
  set m := (P.inst V w.1 w.2).core
  have hW2 : Integrable (fun g => Mask.Wt m (θs s g) ^ 2) γ :=
    (Mask.pg_Wt_s m s 2).integrable (Mask.continuous_Wt_s m s 2).aestronglyMeasurable
  have hW4 : Integrable (fun g => Mask.Wt m (θs s g) ^ 4) γ :=
    (Mask.pg_Wt_s m s 4).integrable (Mask.continuous_Wt_s m s 4).aestronglyMeasurable
  have hJ : ∫ g, Mask.Wt m (θs s g) ^ 2 ∂γ ≤ Real.sqrt (∫ g, Mask.Wt m (θs s g) ^ 4 ∂γ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hv := variance_nonneg (fun g => Mask.Wt m (θs s g) ^ 2) γ
    have hm : MemLp (fun g => Mask.Wt m (θs s g) ^ 2) 2 γ :=
      (memLp_two_iff_integrable_sq hW2.aestronglyMeasurable).2
        (hW4.congr (Filter.Eventually.of_forall fun g => by simp only; ring))
    rw [variance_eq_sub hm] at hv
    have e : ∫ g, ((fun g => Mask.Wt m (θs s g) ^ 2) ^ 2) g ∂γ = ∫ g, Mask.Wt m (θs s g) ^ 4 ∂γ := by
      congr 1; ext g; simp only [Pi.pow_apply]; ring
    rw [e] at hv
    linarith
  have hα0 : 0 ≤ 1 + Q.α := by have := Q.hα; linarith
  have h1 : ∫ g, ‖Mask.entC m S.A i (θs s g)‖ ∂γ ≤ 2 * (1 + Q.α) * ∫ g, Mask.Wt m (θs s g) ^ 2 ∂γ := by
    rw [← integral_const_mul]
    exact integral_mono (P.integrable_ent_w V (Q := Q) w i s).norm (hW2.const_mul _)
      fun g => by rw [Real.norm_eq_abs]; exact (P.inst V w.1 w.2).abs_entC_le Q i _
  have h2 := mul_le_mul_of_nonneg_left (hJ.trans (Real.sqrt_le_sqrt (P.moment_w V hα w hs))) (by positivity :
    0 ≤ 2 * (1 + Q.α))
  unfold Bw
  have := abs_nonneg (tgtV V i)
  linarith

lemma continuous_Bw (Q : Consts ι κ) (i : Fin 4 × K × K) : Continuous (P.Bw (ι := ι) (κ := κ) V Q i) := by
  unfold Bw
  exact continuous_const.add (continuous_const.mul (Real.continuous_sqrt.comp
    ((continuous_momC _ _ _ _ _).comp (P.continuous_c0w V))))

lemma Bw_nonneg {Q : Consts ι κ} (i : Fin 4 × K × K) (w : (ι → ΞL) × (κ → ΞR)) : 0 ≤ P.Bw V Q i w := by
  have := Q.hα
  unfold Bw; positivity

/-- The constant `∫ D`. -/
noncomputable def DC (Q : Consts ι κ) (i : Fin 4 × K × K) : ℝ :=
  2 * tgtV V i ^ 2 + 8 * (1 + Q.α) ^ 2 * (momC (P.A0 V) (P.G0 V) 0 P.α kR S.YL.m + 2 ^ 16 * (1 +
    8 * ((∫ ξ, g0sq P.FL ξ ^ 4 ∂P.PL) + Q.α⁻¹ ^ 4 * ∫ ς, g0sq P.FR ς ^ 4 ∂P.PR)))

/-- **The constant of `order_mean_ann`.** It does not depend on `n`. -/
noncomputable def Cann (Q : Consts ι κ) (i : Fin 4 × K × K) : ℝ :=
  Real.exp (P.Ko V Q 1) * (vS P.FL P.PL V.QR (-V.χR) + Real.sqrt Q.α *
      vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) + 1) +
    Real.sqrt (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR) * Real.sqrt (P.DC V Q i)

end PopProb

lemma int_comp_eval_fst {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ : Measure Ω₁) (ν : Measure Ω₂)
    [IsProbabilityMeasure ν] {f : Ω₁ → ℝ} (hf : Integrable f μ) :
    Integrable (fun w : Ω₁ × Ω₂ => f w.1) (μ.prod ν) ∧ ∫ w, f w.1 ∂(μ.prod ν) = ∫ x, f x ∂μ := by
  have mp : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  refine ⟨(mp.integrable_comp hf.aestronglyMeasurable).2 hf, ?_⟩
  have h := integral_map (μ := μ.prod ν) mp.measurable.aemeasurable (f := f)
    (by rw [mp.map_eq]; exact hf.aestronglyMeasurable)
  rw [mp.map_eq] at h
  exact h.symm

lemma int_comp_eval_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ : Measure Ω₁) (ν : Measure Ω₂)
    [IsProbabilityMeasure μ] [SFinite ν] {f : Ω₂ → ℝ} (hf : Integrable f ν) :
    Integrable (fun w : Ω₁ × Ω₂ => f w.2) (μ.prod ν) ∧ ∫ w, f w.2 ∂(μ.prod ν) = ∫ x, f x ∂ν := by
  have mp : MeasurePreserving Prod.snd (μ.prod ν) ν := measurePreserving_snd
  refine ⟨(mp.integrable_comp hf.aestronglyMeasurable).2 hf, ?_⟩
  have h := integral_map (μ := μ.prod ν) mp.measurable.aemeasurable (f := f)
    (by rw [mp.map_eq]; exact hf.aestronglyMeasurable)
  rw [mp.map_eq] at h
  exact h.symm

lemma memLp_two_of_four {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ] {f : Ξ → ℝ}
    (hc : AEStronglyMeasurable f μ) (h4 : Integrable (fun x => f x ^ 4) μ) : MemLp f 2 μ := by
  refine (memLp_two_iff_integrable_sq hc).2 (((integrable_const (1:ℝ)).add h4).mono' (hc.pow 2)
    (Filter.Eventually.of_forall fun x => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (f x ^ 2 - 1)]

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-- **`thm:nonconvex`, order parameters in expectation over the row inputs and `X` jointly**: for i.i.d. row inputs
with `E‖∇f(0;ξ)‖⁸ < ∞` on both sides, every entry `i` of `(Γ_L, Γ_R, χ_L, χ_R)` of the MSR action at every `s ∈ [0, 1]` satisfies
`|E ent_i − target_i| ≤ C n^{-1/2}`, with `E` over the row inputs and the Gaussian variables and `C = Cann`
independent of `n`. No good event for the row inputs is assumed. -/
theorem order_mean_ann [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty)
    (hV : P.Φ V = V) (m4L : Integrable (fun ξ => g0sq P.FL ξ ^ 4) P.PL)
    (m4R : Integrable (fun ς => g0sq P.FR ς ^ 4) P.PR) (i : Fin 4 × K × K) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |∫ q, Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs s q.2) ∂(P.PJ ι κ) - tgtV V i| ≤
      P.Cann V Q i * Q.s⁻¹ := by
  have := P.pL
  have := P.pR
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hsi : 0 ≤ Q.s⁻¹ := inv_nonneg.2 Q.s_pos.le
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  set γ := gaussPi (NC ι κ K + 1)
  set ent : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun q => Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs s q.2)
  have hcont : Continuous ent := P.continuous_order_s V s i
  set K1 := P.Ko V Q 1
  -- row moments
  have mL : MemLp (g0sq P.FL) 2 P.PL := memLp_two_of_four (continuous_g0sq P.FL).aestronglyMeasurable m4L
  have mR : MemLp (g0sq P.FR) 2 P.PR := memLp_two_of_four (continuous_g0sq P.FR).aestronglyMeasurable m4R
  -- `D` and `B`
  have iDL : Integrable (fun ξ : ι → ΞL => nR⁻¹ * ∑ i, g0sq P.FL (ξ i) ^ 4) μL := by
    have mp : ∀ i, MeasurePreserving (Function.eval i) μL P.PL := fun i => measurePreserving_eval _ i
    exact (integrable_finsetSum _ fun i _ => ((mp i).integrable_comp m4L.aestronglyMeasurable).2 m4L).const_mul _
  have iDR : Integrable (fun ς : κ → ΞR => pR⁻¹ * ∑ j, g0sq P.FR (ς j) ^ 4) μR := by
    have mp : ∀ j, MeasurePreserving (Function.eval j) μR P.PR := fun j => measurePreserving_eval _ j
    exact (integrable_finsetSum _ fun j _ => ((mp j).integrable_comp m4R.aestronglyMeasurable).2 m4R).const_mul _
  obtain ⟨jL, eL⟩ := int_comp_eval_fst μL μR iDL
  obtain ⟨jR, eR⟩ := int_comp_eval_snd μL μR iDR
  have eL' : ∫ ξ, nR⁻¹ * ∑ i, g0sq P.FL (ξ i) ^ 4 ∂μL = ∫ ξ, g0sq P.FL ξ ^ 4 ∂P.PL := int_avg (τ := ι) P.PL (Y := fun ξ => g0sq P.FL ξ ^ 4) m4L
  have eR' : ∫ ς, pR⁻¹ * ∑ j, g0sq P.FR (ς j) ^ 4 ∂μR = ∫ ς, g0sq P.FR ς ^ 4 ∂P.PR := int_avg (τ := κ) P.PR (Y := fun ς => g0sq P.FR ς ^ 4) m4R
  set fL : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ 4
  set fR : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ 4
  set a0 := 2 * tgtV V i ^ 2 + 8 * (1 + Q.α) ^ 2 * (momC (P.A0 V) (P.G0 V) 0 P.α kR S.YL.m + 2 ^ 16)
  set b0 := 8 * (1 + Q.α) ^ 2 * 2 ^ 16 * 8
  have eDw : ∀ w, P.Dw V Q i w = a0 + b0 * (fL w + Q.α⁻¹ ^ 4 * fR w) := fun w => by
    simp only [Dw, a0, b0, fL, fR]; ring
  have h1 : Integrable (fun w => fL w + Q.α⁻¹ ^ 4 * fR w) μW := jL.add (jR.const_mul _)
  have h2 : Integrable (fun w => b0 * (fL w + Q.α⁻¹ ^ 4 * fR w)) μW := h1.const_mul b0
  have h3 : Integrable (fun w => a0 + b0 * (fL w + Q.α⁻¹ ^ 4 * fR w)) μW := (integrable_const a0).add h2
  have iD : Integrable (P.Dw V Q i) μW := h3.congr (Filter.Eventually.of_forall fun w => (eDw w).symm)
  have eD : ∫ w, P.Dw V Q i w ∂μW = P.DC V Q i := by
    rw [integral_congr_ae (Filter.Eventually.of_forall eDw), integral_add (integrable_const _) h2,
      integral_const_mul b0, integral_add jL (jR.const_mul _), integral_const_mul (Q.α⁻¹ ^ 4)]
    simp only [fL, fR]
    rw [eL, eR, eL', eR']
    simp only [DC, a0, b0, probReal_univ, integral_const, smul_eq_mul, one_mul]
    ring
  have hBc := P.continuous_Bw V Q i
  have hB2 : MemLp (P.Bw V Q i) 2 μW :=
    (memLp_two_iff_integrable_sq hBc.aestronglyMeasurable).2 (iD.mono' (hBc.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact P.Bw_sq_le V H i w))
  have hBi : Integrable (P.Bw V Q i) μW := hB2.integrable (by norm_num)
  have hBB : ∫ w, P.Bw V Q i w ^ 2 ∂μW ≤ P.DC V Q i := by
    rw [← eD]
    exact integral_mono ((memLp_two_iff_integrable_sq hBc.aestronglyMeasurable).1 hB2) iD
      fun w => P.Bw_sq_le V H i w
  -- Fubini
  have hent : Integrable ent (P.PJ ι κ) := by
    refine (integrable_prod_iff hcont.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun w =>
      P.integrable_ent_w V (Q := Q) w i s, ?_⟩
    refine hBi.mono' (hcont.norm.aestronglyMeasurable.integral_prod_right')
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
    exact P.int_abs_ent_le V H.hα w i hs
  set β : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => ∫ g, ent (w, g) ∂γ - tgtV V i
  have hβi : Integrable β μW := hent.integral_prod_left.sub (integrable_const _)
  have e0 : ∫ q, ent q ∂(P.PJ ι κ) - tgtV V i = ∫ w, β w ∂μW := by
    rw [integral_prod _ hent, integral_sub hent.integral_prod_left (integrable_const _), integral_const]
    simp
  -- the deviations
  obtain ⟨dL, dL'⟩ := int_devSum (σ := ι) P.FL P.PL V.QR (-V.χR) V.sokL mL
  obtain ⟨dR, dR'⟩ := int_devSum (σ := κ) P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (V.sokR P.α) mR
  obtain ⟨k1, k1'⟩ := int_comp_eval_fst μL μR dL
  obtain ⟨k2, k2'⟩ := int_comp_eval_snd μL μR dR
  have hδi : Integrable (P.δw V) μW := k1.add k2
  have hδ : ∫ w, P.δw V w ∂μW ≤ (vS P.FL P.PL V.QR (-V.χR) + Real.sqrt Q.α *
      vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) * Q.s⁻¹ := by
    have e : ∫ w, P.δw V w ∂μW = ∫ w, devSum P.FL P.PL V.QR (-V.χR) w.1 ∂μW +
        ∫ w, devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ∂μW := integral_add k1 k2
    rw [e, k1', k2']
    have hsn : (Real.sqrt nR)⁻¹ = Q.s⁻¹ := rfl
    have hsp : (Real.sqrt pR)⁻¹ = Real.sqrt Q.α * Q.s⁻¹ := by
      have : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
      rw [this, Real.sqrt_div' _ hα.le, inv_div, div_eq_mul_inv]; rfl
    have a1 : vS P.FL P.PL V.QR (-V.χR) / Real.sqrt nR = vS P.FL P.PL V.QR (-V.χR) * Q.s⁻¹ := by
      rw [div_eq_mul_inv, hsn]
    have a2 : vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) / Real.sqrt pR =
        Real.sqrt Q.α * vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) * Q.s⁻¹ := by
      rw [div_eq_mul_inv, hsp]; ring
    have d1 := dL'.trans_eq a1
    have d2 := dR'.trans_eq a2
    linarith
  -- the bad event
  set E : Set ((ι → ΞL) × (κ → ΞR)) := {w | 1 ≤ |dev P.PL (g0sq P.FL) w.1|} ∪ {w | 1 ≤ |dev P.PR (g0sq P.FR) w.2|}
  have hEm : MeasurableSet E := by
    have c1 : Continuous fun w : (ι → ΞL) × (κ → ΞR) => |dev P.PL (g0sq P.FL) w.1| := by
      unfold dev
      exact ((continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_g0sq P.FL).comp
        ((continuous_apply i).comp continuous_fst))).sub continuous_const).abs
    have c2 : Continuous fun w : (ι → ΞL) × (κ → ΞR) => |dev P.PR (g0sq P.FR) w.2| := by
      unfold dev
      exact ((continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_g0sq P.FR).comp
        ((continuous_apply i).comp continuous_snd))).sub continuous_const).abs
    exact (measurableSet_le measurable_const c1.measurable).union (measurableSet_le measurable_const c2.measurable)
  have hE : μW.real E ≤ (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR) * Q.s⁻¹ ^ 2 := by
    have h1 := (prod_fst_le μL μR {ξ | 1 ≤ |dev P.PL (g0sq P.FL) ξ|}).trans
      (lln_cheb (τ := ι) P.PL mL one_pos)
    have h2 := (prod_snd_le μL μR {ς | 1 ≤ |dev P.PR (g0sq P.FR) ς|}).trans
      (lln_cheb (τ := κ) P.PR mR one_pos)
    have hv1 := variance_nonneg (g0sq P.FL) P.PL
    have hv2 := variance_nonneg (g0sq P.FR) P.PR
    have h3 : μW E ≤ ENNReal.ofReal (variance (g0sq P.FL) P.PL / (nR * 1 ^ 2) +
        variance (g0sq P.FR) P.PR / (pR * 1 ^ 2)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (measure_union_le _ _).trans (add_le_add h1 h2)
    have e : variance (g0sq P.FL) P.PL / (nR * 1 ^ 2) + variance (g0sq P.FR) P.PR / (pR * 1 ^ 2) =
        (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR) * Q.s⁻¹ ^ 2 := by
      rw [sq_s_inv Q]
      have : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
      rw [this]; field_simp
    rw [e] at h3
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  -- pointwise
  have hpt : ∀ w, |β w| ≤ (P.δw V w + Q.s⁻¹) * Real.exp K1 + E.indicator (P.Bw V Q i) w := fun w => by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      have := mul_nonneg (add_nonneg (P.δw_nonneg V w) hsi) (Real.exp_pos K1).le
      have := P.abs_beta_crude V H.hα w i hs
      linarith
    · rw [Set.indicator_of_notMem hw, add_zero]
      simp only [E, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hw
      have hb := P.beta_start V H hA hV w hw.1.le hw.2.le hs
      exact (norm_le_pi_norm (Mask.βC (P.inst V w.1 w.2).coords s) i).trans hb
  have hind : Integrable (E.indicator (P.Bw V Q i)) μW := hBi.indicator hEm
  have hδc : Integrable (fun w => P.δw V w + Q.s⁻¹) μW := hδi.add (integrable_const _)
  have hδK : Integrable (fun w => (P.δw V w + Q.s⁻¹) * Real.exp K1) μW := hδc.mul_const _
  have hrhs : Integrable (fun w => (P.δw V w + Q.s⁻¹) * Real.exp K1 + E.indicator (P.Bw V Q i) w) μW :=
    hδK.add hind
  have hCS := integral_indicator_le_sqrt μW hEm (P.Bw_nonneg V (Q := Q) i) hB2
  rw [e0]
  refine (abs_integral_le_integral_abs).trans ((integral_mono hβi.abs hrhs hpt).trans ?_)
  rw [integral_add hδK hind, integral_mul_const, integral_add hδi (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul]
  have hE' : Real.sqrt (μW.real E) ≤ Real.sqrt (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR) *
      Q.s⁻¹ := by
    have hv := add_nonneg (variance_nonneg (g0sq P.FL) P.PL)
      (mul_nonneg hα.le (variance_nonneg (g0sq P.FR) P.PR))
    rw [← Real.sqrt_sq hsi, ← Real.sqrt_mul hv]
    exact Real.sqrt_le_sqrt hE
  have hD' : Real.sqrt (∫ w, P.Bw V Q i w ^ 2 ∂μW) ≤ Real.sqrt (P.DC V Q i) := Real.sqrt_le_sqrt hBB
  have hK := Real.exp_pos K1
  unfold Cann
  have t1 := mul_le_mul_of_nonneg_right (add_le_add_right hδ Q.s⁻¹) hK.le
  have t2 := mul_le_mul hE' hD' (Real.sqrt_nonneg _) (by positivity)
  nlinarith

end PopProb

end FrozenCGMT.MSR
