/-
**The order parameters of an MSR action with i.i.d. row inputs** (Step 6 of the proof of `thm:nonconvex`).

* `PopProb.inst`: the problem of size `(n, p)` with row inputs `ξ`, `ς` and the order parameters `V = P.fp` of
  `lem:causal-fp` (or any other `V ∈ 𝒦`).
* `xr_eq`, `GC_eq`: **at `s = 0` the rows decouple.** The rows of the stationary point and the diagonal row blocks of
  `H⁻¹` are the solutions and responses of the row problems.
* `beta0_le`: on the good event `Good`, `‖β(0)‖ ≤ d n^{-1/2}`, because `V` is the fixed point. `good_prob`: the event has
  probability at least `1 - O(1/d²)`.
* **`order`**: on the good events, `‖β(s)‖ ≤ ((1+d)e^K - 1) n^{-1/2}` for all `s ∈ [0,1]`, where `K` does not depend
  on `n`. This is the order-parameter part of `thm:nonconvex`.
-/
import FrozenCGMT.MSR.FixedPoint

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
open FrozenCGMT.Est (Emat Pm Consts fro)

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "θs" => Frozen.Core.thS

/-! ### The rows at `s = 0` -/

namespace MProb

variable (P : MProb ι κ K τ)

/-- The noise vectors of row `r`. -/
noncomputable def ur (r : ι ⊕ κ) (c : Fin (NC ι κ K + 1)) : EuclideanSpace ℝ K := rowL r (P.nc c)

lemma noiseCov_ur (r : ι ⊕ κ) : noiseCov (P.ur r) =
    Sum.elim (fun _ => P.V.QR) (fun _ => (nR / pR) • P.V.QL) r := by
  have e : ∀ a b, noiseCov (P.ur r) a b = ∑ l, P.wS l (r, a) * P.wS l (r, b) := fun a b => by
    simp only [noiseCov, Matrix.sum_apply, vecMulVec_apply, ur, rowL_apply]
    rw [← Equiv.sum_comp eC.symm, Fintype.sum_sum_type]
    simp [nc]
  ext a b
  rw [e]
  have h := congrFun (congrFun P.hw (r, a)) (r, b)
  simp only [Matrix.sum_apply, vecMulVec_apply] at h
  rw [h]
  rcases r with i | j <;> simp [Est.bd]

lemma rowL_psi (r : ι ⊕ κ) (g : Fin (NC ι κ K + 1) → ℝ) : rowL r (∑ c, g c • P.nc c) = noiseMap (P.ur r) g := by
  simp only [noiseMap, ur, map_sum, map_smul]

/-- The noise acts on the dual coordinates. -/
lemma Pr_noise (r : ι ⊕ κ) (g : Fin (NC ι κ K + 1) → ℝ) : (P.S.side r).Pr (noiseMap (P.ur r) g) = 0 := by
  rw [← rowL_psi, ← P.S.rowL_Pr, map_sum]
  simp only [map_smul, P.nd, smul_zero, sum_const_zero, map_zero]

lemma rowL_S0 (r : ι ⊕ κ) (z : Sp) : rowL r (clm P.S0m z) = mclm (-P.Ab r) (rowL r z) := by
  rw [S0m, RowData.rowL_clm_neg_bd]; rfl

/-- The equation of a row at `s = 0`. -/
lemma row_eq (r : ι ⊕ κ) (g : Fin (NC ι κ K + 1) → ℝ) :
    noiseMap (P.ur r) g + (P.rw r).gr (rowL r (P.core.X (θs 0 g))) +
      mclm (-P.Ab r) (rowL r (P.core.X (θs 0 g))) = 0 := by
  have h : P.data.gradΩ (θs 0 g) (P.core.X (θs 0 g)) = 0 := P.core.gradΩ_X _
  have h' := congrArg (rowL r) h
  rw [map_zero] at h'
  rw [← h', ← rowL_psi, ← rowL_S0]
  have e1 : (θs 0 g).1 = 0 := thS0_fst g
  have e2 : (θs 0 g).2.1 = 1 := thS0_snd g
  have e3 : (θs 0 g).2.2 = g := rfl
  simp only [Frozen.Data.gradΩ, e1, e2, e3, zero_mul, zero_smul, sum_const_zero, zero_add, one_mul, one_pow, one_smul,
    map_add]
  have e4 : rowL r (P.data.gf (P.core.X (θs 0 g))) = (P.rw r).gr (rowL r (P.core.X (θs 0 g))) :=
    P.base.rowL_gf _ _
  rw [e4]
  rfl

/-- The Hessian at `s = 0` is row-diagonal. -/
lemma hop_embL (r : ι ⊕ κ) (g : Fin (NC ι κ K + 1) → ℝ) (x : Sp) (v : EK) :
    P.core.Hop (θs 0 g) x (embL r v) =
      embL r (fderiv ℝ (P.rw r).gr (rowL r x) v + mclm (-P.Ab r) v) := by
  have e1 : (θs 0 g).1 = 0 := thS0_fst g
  have e2 : (θs 0 g).2.1 = 1 := thS0_snd g
  rw [Frozen.Data.Hop_apply]
  simp only [e1, e2, zero_mul, zero_smul, sum_const_zero, zero_add, one_pow, one_smul]
  refine eq_of_rows fun r' => ?_
  have h1 : rowL r' (fderiv ℝ P.core.gf x (embL r v)) =
      fderiv ℝ (P.rw r').gr (rowL r' x) (rowL r' (embL r v)) := P.base.rowL_D1 r' x _
  have h2 : rowL r' (P.core.S0 (embL r v)) = mclm (-P.Ab r') (rowL r' (embL r v)) := P.rowL_S0 r' _
  rw [map_add, h1, h2]
  by_cases h : r' = r
  · subst h
    rw [rowL_embL_self, rowL_embL_self]
  · rw [rowL_embL_ne h, rowL_embL_ne h, map_zero, map_zero, add_zero]

/-- `‖𝒮₀‖ ≤ ‖χ⁰_R‖ + (n/p)‖χ⁰_L‖`. -/
lemma norm_S0_le : ‖(clm P.S0m : Sp →L[ℝ] Sp)‖ ≤
    ‖(mclm P.V.χR : EK →L[ℝ] EK)‖ + nR / pR * ‖(mclm P.V.χL : EK →L[ℝ] EK)‖ := by
  have hq : 0 ≤ nR / pR := by positivity
  refine norm_le_of_rows (by positivity) fun r v => ?_
  rw [rowL_S0]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have e : (mclm (-P.Ab r) : EK →L[ℝ] EK) = -mclm (P.Ab r) := map_neg _ _
  rw [e, norm_neg]
  rcases r with i | j
  · exact le_add_of_nonneg_right (by positivity)
  · have e2 : (mclm ((nR / pR) • P.V.χL) : EK →L[ℝ] EK) = (nR / pR) • mclm P.V.χL := map_smul _ _ _
    show ‖(mclm ((nR / pR) • P.V.χL) : EK →L[ℝ] EK)‖ ≤ _
    rw [e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
    exact le_add_of_nonneg_left (norm_nonneg _)

lemma momC_mono {A A' G c₀ α k : ℝ} {m : ℕ} (h0 : 0 ≤ A) (h : A ≤ A') : momC A G c₀ α k m ≤ momC A' G c₀ α k m := by
  unfold momC
  gcongr

end MProb

/-! ### Good events -/

section Good

variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
variable {Y : Lay K} (F : RowFam Ξ Y τ) (P : Measure Ξ) (Sg T : Matrix K K ℝ)

/-- The deviation of a row average from its mean. -/
noncomputable def dev {σ : Type*} [Fintype σ] (f : Ξ → ℝ) (ξ : σ → Ξ) : ℝ :=
  (Fintype.card σ : ℝ)⁻¹ * ∑ i, f (ξ i) - ∫ x, f x ∂P

/-- The squared gradient at `0`. -/
noncomputable def g0sq (ξ : Ξ) : ℝ := ‖(F.R ξ).gr 0‖ ^ 2

/-- The row averages are within `δ` of their means. -/
structure Good {σ : Type*} [Fintype σ] (δ : ℝ) (ξ : σ → Ξ) : Prop where
  hQ : ∀ a b, |dev P (F.yQ Sg T a b) ξ| ≤ δ
  hχ : ∀ a b, |dev P (F.yχ Sg T a b) ξ| ≤ δ
  h0 : |dev P (g0sq F) ξ| ≤ δ

/-- The sum of the variances in `good_prob`. -/
noncomputable def vG : ℝ :=
  (∑ ab : K × K, (variance (F.yQ Sg T ab.1 ab.2) P + variance (F.yχ Sg T ab.1 ab.2) P)) + variance (g0sq F) P

/-- The row quantities are in `L²` if `E‖∇f_ξ(0)‖⁴ < ∞`. -/
lemma memLp_rows [IsProbabilityMeasure P] {T : Matrix K K ℝ} (hT : SOk Y T) (h4 : MemLp (g0sq F) 2 P) :
    (∀ a b, MemLp (F.yQ Sg T a b) 2 P) ∧ ∀ a b, MemLp (F.yχ Sg T a b) 2 P := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · exact memLp_rE Sg P (F.cont_mul T a b) (h4.const_mul (2 * F.κr T ^ 2)) (c₁ := 0) (c₂ := 2 * F.κr T ^ 2)
      (by positivity) fun ξ z => F.abs_mul_le hT ξ z a b
  · exact memLp_rE Sg P (F.continuous_rE hT a b) (memLp_const (0:ℝ)) (c₁ := F.κr T) (c₂ := 0) le_rfl
      fun ξ z => by simpa using F.abs_rE_le hT ξ z a b

/-- **The good event has probability at least `1 - v/(|σ|δ²)`.** -/
theorem good_prob {σ : Type*} [Fintype σ] [Nonempty σ] [IsProbabilityMeasure P] {T : Matrix K K ℝ}
    (hT : SOk Y T) (h4 : MemLp (g0sq F) 2 P) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : σ => P) {ξ | ¬ Good F P Sg T δ ξ} ≤
      ENNReal.ofReal (vG F P Sg T / (Fintype.card σ * δ ^ 2)) := by
  obtain ⟨hQ, hχ⟩ := memLp_rows F P Sg hT h4
  set μ := Measure.pi fun _ : σ => P
  set B := fun f : Ξ → ℝ => {ξ : σ → Ξ | δ ≤ |dev P f ξ|}
  have hv : ∀ f : Ξ → ℝ, 0 ≤ variance f P / (Fintype.card σ * δ ^ 2) := fun f =>
    div_nonneg (variance_nonneg _ _) (by positivity)
  have hB : ∀ f, MemLp f 2 P → μ (B f) ≤ ENNReal.ofReal (variance f P / (Fintype.card σ * δ ^ 2)) :=
    fun f hf => lln_cheb (τ := σ) P hf hδ
  have hsub : {ξ : σ → Ξ | ¬ Good F P Sg T δ ξ} ⊆
      (⋃ ab : K × K, (B (F.yQ Sg T ab.1 ab.2) ∪ B (F.yχ Sg T ab.1 ab.2))) ∪ B (g0sq F) := by
    intro ξ hξ
    by_contra h
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, B, Set.mem_setOf_eq, not_le] at h
    exact hξ ⟨fun a b => (h.1 (a, b)).1.le, fun a b => (h.1 (a, b)).2.le, h.2.le⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have h1 : μ (⋃ ab : K × K, (B (F.yQ Sg T ab.1 ab.2) ∪ B (F.yχ Sg T ab.1 ab.2))) ≤
      ENNReal.ofReal (∑ ab : K × K, (variance (F.yQ Sg T ab.1 ab.2) P / (Fintype.card σ * δ ^ 2) +
        variance (F.yχ Sg T ab.1 ab.2) P / (Fintype.card σ * δ ^ 2))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun ab _ => add_nonneg (hv _) (hv _)]
    refine (measure_iUnion_fintype_le _ _).trans (sum_le_sum fun ab _ => ?_)
    rw [ENNReal.ofReal_add (hv _) (hv _)]
    exact (measure_union_le _ _).trans (add_le_add (hB _ (hQ _ _)) (hB _ (hχ _ _)))
  refine (add_le_add h1 (hB _ h4)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (sum_nonneg fun ab _ => add_nonneg (hv _) (hv _)) (hv _)]
  congr 1
  simp only [vG, add_div, sum_div]

end Good

/-! ### The finite problem -/

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR)

/-- The bound on `∇²f` for both sides. -/
noncomputable def C1 : ℝ := max P.FL.c₁ P.FR.c₁
noncomputable def C2 : ℝ := max P.FL.c₂ P.FR.c₂
noncomputable def C3 : ℝ := max P.FL.c₃ P.FR.c₃

/-- **The problem with row inputs `ξ`, `ς`.** -/
noncomputable def inst (V : KP S) (ξ : ι → ΞL) (ς : κ → ΞR) : MProb ι κ K τ where
  S := S
  V := V
  rw := Sum.elim (fun i => P.FL.R (ξ i)) (fun j => P.FR.R (ς j))
  ok r := by
    rcases r with i | j
    · exact P.FL.ok (ξ i)
    · exact P.FR.ok (ς j)
  cB := max P.FL.cB P.FR.cB
  c₁ := P.C1
  c₂ := P.C2
  c₃ := P.C3
  hcB := le_max_of_le_left P.FL.hcB
  hc₁ := le_max_of_le_left P.FL.hc₁
  hB r := by
    rcases r with i | j
    · exact (P.FL.hB (ξ i)).trans (le_max_left _ _)
    · exact (P.FR.hB (ς j)).trans (le_max_right _ _)
  hbd r := by
    rcases r with i | j
    · have h := P.FL.hbd (ξ i)
      exact ⟨fun t x => (h.h1 t x).trans (le_max_left _ _), fun t x => (h.h2 t x).trans (le_max_left _ _),
        fun t x => (h.h3 t x).trans (le_max_left _ _)⟩
    · have h := P.FR.hbd (ς j)
      exact ⟨fun t x => (h.h1 t x).trans (le_max_right _ _), fun t x => (h.h2 t x).trans (le_max_right _ _),
        fun t x => (h.h3 t x).trans (le_max_right _ _)⟩

/-- The parts of `inst` that do not depend on the row inputs. -/
lemma inst_parts (V : KP S) (ξ : ι → ΞL) (ς : κ → ΞR) :
    (P.inst V ξ ς).S.A = S.A ∧ (P.inst V ξ ς).S.YL.m = S.YL.m ∧ (P.inst V ξ ς).V.χR = V.χR ∧
      (P.inst V ξ ς).V.χL = V.χL ∧ (P.inst V ξ ς).cB = max P.FL.cB P.FR.cB ∧ (P.inst V ξ ς).c₁ = P.C1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`κ(θ)` does not depend on the row inputs.** -/
lemma inst_κb (V : KP S) (ξ : ι → ΞL) (ς : κ → ΞR) (ξ' : ι → ΞL) (ς' : κ → ΞR) (θ : Frozen.Par (NC ι κ K)) :
    (P.inst V ξ ς).core.κb θ = (P.inst V ξ' ς').core.κb θ := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := P.inst_parts V ξ ς
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := P.inst_parts V ξ' ς'
  exact MProb.κb_congr _ _ (a1.trans b1.symm) (a2.trans b2.symm) (a3.trans b3.symm) (a4.trans b4.symm)
    (a5.trans b5.symm) (a6.trans b6.symm) θ

section Rows

variable (V : KP S) (ξ : ι → ΞL) (ς : κ → ΞR)
variable (hα : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α)

lemma sub_Pr_noise (r : ι ⊕ κ) (g : Fin (NC ι κ K + 1) → ℝ) :
    noiseMap ((P.inst V ξ ς).ur r) g - (S.side r).Pr (noiseMap ((P.inst V ξ ς).ur r) g) =
      noiseMap ((P.inst V ξ ς).ur r) g := by
  have h : (S.side r).Pr (noiseMap ((P.inst V ξ ς).ur r) g) = 0 := (P.inst V ξ ς).Pr_noise r g
  rw [h, sub_zero]

/-- **The `L`-rows of `x_0` are the solutions of the row problems.** -/
lemma xL_eq (i : ι) (g : Fin (NC ι κ K + 1) → ℝ) : rowL (Sum.inl i) ((P.inst V ξ ς).core.X (θs 0 g)) =
    P.FL.sol (ξ i) (-V.χR) (noiseMap ((P.inst V ξ ς).ur (Sum.inl i)) g) := by
  refine P.FL.sol_unique V.sokL _ _ ((P.inst V ξ ς).X_rowPr _ (Sum.inl i)) ?_
  have h1 := P.sub_Pr_noise V ξ ς (Sum.inl i) g
  have h2 := (P.inst V ξ ς).row_eq (Sum.inl i) g
  have h1' : noiseMap ((P.inst V ξ ς).ur (Sum.inl i)) g - S.YL.Pr (noiseMap ((P.inst V ξ ς).ur (Sum.inl i)) g) =
      noiseMap ((P.inst V ξ ς).ur (Sum.inl i)) g := h1
  rw [h1']
  exact h2

include hα

/-- **The `R`-rows of `x_0` are the solutions of the row problems.** -/
lemma xR_eq (j : κ) (g : Fin (NC ι κ K + 1) → ℝ) : rowL (Sum.inr j) ((P.inst V ξ ς).core.X (θs 0 g)) =
    P.FR.sol (ς j) (-(P.α • V.χL)) (noiseMap ((P.inst V ξ ς).ur (Sum.inr j)) g) := by
  refine P.FR.sol_unique (V.sokR P.α) _ _ ((P.inst V ξ ς).X_rowPr _ (Sum.inr j)) ?_
  have h1 : noiseMap ((P.inst V ξ ς).ur (Sum.inr j)) g - S.YR.Pr (noiseMap ((P.inst V ξ ς).ur (Sum.inr j)) g) =
      noiseMap ((P.inst V ξ ς).ur (Sum.inr j)) g := P.sub_Pr_noise V ξ ς (Sum.inr j) g
  have h2 := (P.inst V ξ ς).row_eq (Sum.inr j) g
  rw [h1, ← hα]
  exact h2

omit hα in
lemma GC_entry (r : ι ⊕ κ) (g : Fin (NC ι κ K + 1) → ℝ) (a b : K) {v : EK}
    (h : fderiv ℝ ((P.inst V ξ ς).rw r).gr (rowL r ((P.inst V ξ ς).core.X (θs 0 g))) v +
      mclm (-(P.inst V ξ ς).Ab r) v = ev b) :
    Mask.GC (P.inst V ξ ς).core (θs 0 g) (r, a) (r, b) = v a := by
  have h1 : (P.inst V ξ ς).core.HiX (θs 0 g) (embL r (ev b)) = embL r v := by
    rw [Frozen.Core.HiX_eq]
    refine (P.inst V ξ ς).core.HinvX_eq_of _ ?_
    rw [MProb.hop_embL, h]
  have e : (EuclideanSpace.single b (1:ℝ) : EK) = ev b := rfl
  rw [Mask.GC, mat_entry, single_eq_embL, single_eq_embL, e, h1, inner_embL_embL]
  exact inner_ev a v

omit hα in
/-- **The `L`-blocks of `H_0⁻¹` are the row responses.** -/
lemma GL_eq (i : ι) (g : Fin (NC ι κ K + 1) → ℝ) (a b : K) :
    Mask.GC (P.inst V ξ ς).core (θs 0 g) (Sum.inl i, a) (Sum.inl i, b) =
      P.FL.rE (ξ i) (-V.χR) (noiseMap ((P.inst V ξ ς).ur (Sum.inl i)) g) a b := by
  refine P.GC_entry V ξ ς _ g a b ?_
  rw [P.xL_eq V ξ ς]
  exact P.FL.hess_resp V.sokL (ξ i) _ (ev b)

/-- **The `R`-blocks of `H_0⁻¹` are the row responses.** -/
lemma GR_eq (j : κ) (g : Fin (NC ι κ K + 1) → ℝ) (a b : K) :
    Mask.GC (P.inst V ξ ς).core (θs 0 g) (Sum.inr j, a) (Sum.inr j, b) =
      P.FR.rE (ς j) (-(P.α • V.χL)) (noiseMap ((P.inst V ξ ς).ur (Sum.inr j)) g) a b := by
  refine P.GC_entry V ξ ς _ g a b ?_
  rw [P.xR_eq V ξ ς hα]
  have h := P.FR.hess_resp (V.sokR P.α) (ς j) (noiseMap ((P.inst V ξ ς).ur (Sum.inr j)) g) (ev b)
  rw [← hα] at h ⊢
  exact h

end Rows

/-! ### The start of the comparison -/

section Beta

variable (V : KP S) (ξ : ι → ΞL) (ς : κ → ΞR)

lemma xcp_entry (m : Frozen.Core (EuclideanSpace ℝ ((ι ⊕ κ) × K)) (NC ι κ K)) (A : Finset K)
    (θ : Frozen.Par (NC ι κ K)) (r : ι ⊕ κ) (a : K) :
    Mask.xcp m A θ (r, a) = if a ∈ A then rowL r (m.X θ) a else 0 := by
  rw [Mask.xcp, Est.Pm_mulVec]; rfl

lemma Gcp_entry (m : Frozen.Core (EuclideanSpace ℝ ((ι ⊕ κ) × K)) (NC ι κ K)) (A : Finset K)
    (θ : Frozen.Par (NC ι κ K)) (x y : (ι ⊕ κ) × K) :
    Mask.Gcp m A θ x y = if x.2 ∈ A ∧ y.2 ∈ A then Mask.GC m θ x y else 0 := by
  rw [Mask.Gcp, Est.Pm, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hx : x.2 ∈ A <;> by_cases hy : y.2 ∈ A <;> simp [hx, hy]

/-- The average over the rows of one side, on the coupled columns, minus the population value. -/
lemma avg_dev {Ξ σ : Type*} [Fintype σ] [MeasurableSpace Ξ] (Pm : Measure Ξ) (c : Prop) [Decidable c]
    (f : Ξ → ℝ) (x : σ → Ξ) {D : ℕ} (h : σ → (Fin D → ℝ) → ℝ) (hi : ∀ i, Integrable (h i) (gaussPi D))
    (he : ∀ i, ∫ g, h i g ∂(gaussPi D) = f (x i)) {δ : ℝ} (hδ : 0 ≤ δ) (hd : |dev Pm f x| ≤ δ) :
    |(∫ g, (Fintype.card σ : ℝ)⁻¹ * ∑ i, (if c then h i g else 0) ∂(gaussPi D)) -
      (if c then ∫ y, f y ∂Pm else 0)| ≤ δ := by
  by_cases hc : c
  · simp only [hc, if_true]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
    simp_rw [he]
    exact hd
  · simp [hc, hδ]

lemma int_row (Q : MProb ι κ K τ) (r : ι ⊕ κ) {f : EuclideanSpace ℝ K → ℝ} (hf : Continuous f) {c₁ c₂ : ℝ}
    (hb : ∀ z, |f z| ≤ c₁ + c₂ * ‖z‖ ^ 2) :
    Integrable (fun g => f (noiseMap (Q.ur r) g)) (gaussPi (NC ι κ K + 1)) := by
  have h1 : Integrable f ((gaussPi (NC ι κ K + 1)).map (noiseMap (Q.ur r))) := by
    rw [map_noise]; exact int_z _ hf hb
  exact h1.comp_measurable (continuous_noiseMap _).measurable

lemma law_row (Q : MProb ι κ K τ) (r : ι ⊕ κ) {Sg : Matrix K K ℝ} (hS : noiseCov (Q.ur r) = Sg)
    {f : EuclideanSpace ℝ K → ℝ} (hf : Continuous f) :
    ∫ g, f (noiseMap (Q.ur r) g) ∂(gaussPi (NC ι κ K + 1)) = ∫ z, f z ∂(multivariateGaussian 0 Sg) := by
  subst hS
  exact integral_noise _ hf.aestronglyMeasurable

/-- Averages over the rows of one side, for the two kinds of entries. -/
lemma side_Q {Ξ σ : Type*} [Fintype σ] [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    [SecondCountableTopology Ξ] {Y : Lay K} (F : RowFam Ξ Y τ) (Pm : Measure Ξ) (A : Finset K)
    {Sg T : Matrix K K ℝ} (hT : SOk Y T) (x : σ → Ξ) (Q : MProb ι κ K τ) (e : σ → ι ⊕ κ)
    (hS : ∀ i, noiseCov (Q.ur (e i)) = Sg) {δ : ℝ} (hδ : 0 ≤ δ) (hG : Good F Pm Sg T δ x) (a b : K) :
    |(∫ g, (Fintype.card σ : ℝ)⁻¹ * ∑ i, (if a ∈ A ∧ b ∈ A then
      F.sol (x i) T (noiseMap (Q.ur (e i)) g) a * F.sol (x i) T (noiseMap (Q.ur (e i)) g) b else 0)
      ∂(gaussPi (NC ι κ K + 1))) - newQ F Pm A Sg T a b| ≤ δ := by
  have hc : ∀ i, Continuous fun z => F.sol (x i) T z a * F.sol (x i) T z b := fun i =>
    cont_fix (f := fun x z => F.sol x T z a * F.sol x T z b) (F.cont_mul T a b) (x i)
  exact avg_dev Pm (a ∈ A ∧ b ∈ A) (F.yQ Sg T a b) x
    (fun i g => F.sol (x i) T (noiseMap (Q.ur (e i)) g) a * F.sol (x i) T (noiseMap (Q.ur (e i)) g) b)
    (fun i => int_row Q (e i) (f := fun z => F.sol (x i) T z a * F.sol (x i) T z b) (hc i) (c₁ := 2 * F.κr T ^ 2 * ‖(F.R (x i)).gr 0‖ ^ 2) (c₂ := 2 * F.κr T ^ 2)
      fun z => by have := F.abs_mul_le hT (x i) z a b; linarith)
    (fun i => law_row Q (e i) (hS i) (f := fun z => F.sol (x i) T z a * F.sol (x i) T z b) (hc i)) hδ (hG.hQ a b)

lemma side_χ {Ξ σ : Type*} [Fintype σ] [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    [SecondCountableTopology Ξ] {Y : Lay K} (F : RowFam Ξ Y τ) (Pm : Measure Ξ) (A : Finset K)
    {Sg T : Matrix K K ℝ} (hT : SOk Y T) (x : σ → Ξ) (Q : MProb ι κ K τ) (e : σ → ι ⊕ κ)
    (hS : ∀ i, noiseCov (Q.ur (e i)) = Sg) {δ : ℝ} (hδ : 0 ≤ δ) (hG : Good F Pm Sg T δ x) (a b : K) :
    |(∫ g, (Fintype.card σ : ℝ)⁻¹ * ∑ i, (if a ∈ A ∧ b ∈ A then
      F.rE (x i) T (noiseMap (Q.ur (e i)) g) a b else 0)
      ∂(gaussPi (NC ι κ K + 1))) - newχ F Pm A Sg T a b| ≤ δ := by
  have hc : ∀ i, Continuous fun z => F.rE (x i) T z a b := fun i =>
    cont_fix (f := fun x z => F.rE x T z a b) (F.continuous_rE hT a b) (x i)
  exact avg_dev Pm (a ∈ A ∧ b ∈ A) (F.yχ Sg T a b) x
    (fun i g => F.rE (x i) T (noiseMap (Q.ur (e i)) g) a b)
    (fun i => int_row Q (e i) (f := fun z => F.rE (x i) T z a b) (hc i) (c₁ := F.κr T) (c₂ := 0)
      fun z => by simpa using F.abs_rE_le hT (x i) z a b)
    (fun i => law_row Q (e i) (hS i) (f := fun z => F.rE (x i) T z a b) (hc i)) hδ (hG.hχ a b)

lemma βC_eq (Q : MProb ι κ K τ) (i : Fin 4 × K × K) : Mask.βC Q.coords 0 i =
    (∫ g, Mask.entC Q.core Q.S.A i (θs 0 g) ∂(gaussPi (NC ι κ K + 1))) -
      ![Q.V.QL i.2.1 i.2.2, Q.V.QR i.2.1 i.2.2, Q.V.χL i.2.1 i.2.2, Q.V.χR i.2.1 i.2.2] i.1 := rfl

lemma ent0 (g : Fin (NC ι κ K + 1) → ℝ) (a b : K) :
    Mask.entC (P.inst V ξ ς).core S.A ((0 : Fin 4), a, b) (θs 0 g) = (Fintype.card ι : ℝ)⁻¹ * ∑ i,
      (if a ∈ S.A ∧ b ∈ S.A then
        P.FL.sol (ξ i) (-V.χR) (noiseMap ((P.inst V ξ ς).ur (Sum.inl i)) g) a *
        P.FL.sol (ξ i) (-V.χR) (noiseMap ((P.inst V ξ ς).ur (Sum.inl i)) g) b else 0) := by
  show (Fintype.card ι : ℝ)⁻¹ * ∑ i, Mask.xcp (P.inst V ξ ς).core S.A (θs 0 g) (Sum.inl i, a) *
    Mask.xcp (P.inst V ξ ς).core S.A (θs 0 g) (Sum.inl i, b) = _
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [xcp_entry, xcp_entry, P.xL_eq V ξ ς]
  by_cases ha : a ∈ S.A <;> by_cases hb : b ∈ S.A <;> simp only [ha, hb, if_true, if_false, and_self, and_true,
    and_false, mul_zero, zero_mul, true_and, false_and]

lemma ent1 (hα : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α) (g : Fin (NC ι κ K + 1) → ℝ) (a b : K) :
    Mask.entC (P.inst V ξ ς).core S.A ((1 : Fin 4), a, b) (θs 0 g) = (Fintype.card κ : ℝ)⁻¹ * ∑ j,
      (if a ∈ S.A ∧ b ∈ S.A then
        P.FR.sol (ς j) (-(P.α • V.χL)) (noiseMap ((P.inst V ξ ς).ur (Sum.inr j)) g) a *
        P.FR.sol (ς j) (-(P.α • V.χL)) (noiseMap ((P.inst V ξ ς).ur (Sum.inr j)) g) b else 0) := by
  show (Fintype.card κ : ℝ)⁻¹ * ∑ j, Mask.xcp (P.inst V ξ ς).core S.A (θs 0 g) (Sum.inr j, a) *
    Mask.xcp (P.inst V ξ ς).core S.A (θs 0 g) (Sum.inr j, b) = _
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [xcp_entry, xcp_entry, P.xR_eq V ξ ς hα]
  by_cases ha : a ∈ S.A <;> by_cases hb : b ∈ S.A <;> simp only [ha, hb, if_true, if_false, and_self, and_true,
    and_false, mul_zero, zero_mul, true_and, false_and]

lemma ent2 (g : Fin (NC ι κ K + 1) → ℝ) (a b : K) :
    Mask.entC (P.inst V ξ ς).core S.A ((2 : Fin 4), a, b) (θs 0 g) = (Fintype.card ι : ℝ)⁻¹ * ∑ i,
      (if a ∈ S.A ∧ b ∈ S.A then
        P.FL.rE (ξ i) (-V.χR) (noiseMap ((P.inst V ξ ς).ur (Sum.inl i)) g) a b else 0) := by
  show (Fintype.card ι : ℝ)⁻¹ * ∑ i, Mask.Gcp (P.inst V ξ ς).core S.A (θs 0 g) (Sum.inl i, a) (Sum.inl i, b) = _
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Gcp_entry, P.GL_eq V ξ ς]

lemma ent3 (hα : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α) (g : Fin (NC ι κ K + 1) → ℝ) (a b : K) :
    Mask.entC (P.inst V ξ ς).core S.A ((3 : Fin 4), a, b) (θs 0 g) = (Fintype.card κ : ℝ)⁻¹ * ∑ j,
      (if a ∈ S.A ∧ b ∈ S.A then
        P.FR.rE (ς j) (-(P.α • V.χL)) (noiseMap ((P.inst V ξ ς).ur (Sum.inr j)) g) a b else 0) := by
  show (Fintype.card κ : ℝ)⁻¹ * ∑ j, Mask.Gcp (P.inst V ξ ς).core S.A (θs 0 g) (Sum.inr j, a) (Sum.inr j, b) = _
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Gcp_entry, P.GR_eq V ξ ς hα]

/-- **`‖β(0)‖ ≤ δ` on the good events, for the fixed point `V`.** -/
theorem beta0_le (hα : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α) (hV : P.Φ V = V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hL : Good P.FL P.PL V.QR (-V.χR) δ ξ) (hR : Good P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) δ ς) :
    ‖Mask.βC (P.inst V ξ ς).coords 0‖ ≤ δ := by
  have hQL : ∀ a b, V.QL a b = newQ P.FL P.PL S.A V.QR (-V.χR) a b := fun a b =>
    congrFun (congrFun (congrArg KP.QL hV).symm a) b
  have hQR : ∀ a b, V.QR a b = newQ P.FR P.PR S.A (P.α • V.QL) (-(P.α • V.χL)) a b := fun a b =>
    congrFun (congrFun (congrArg KP.QR hV).symm a) b
  have hχL : ∀ a b, V.χL a b = newχ P.FL P.PL S.A V.QR (-V.χR) a b := fun a b =>
    congrFun (congrFun (congrArg KP.χL hV).symm a) b
  have hχR : ∀ a b, V.χR a b = newχ P.FR P.PR S.A (P.α • V.QL) (-(P.α • V.χL)) a b := fun a b =>
    congrFun (congrFun (congrArg KP.χR hV).symm a) b
  have cL : ∀ i, noiseCov ((P.inst V ξ ς).ur (Sum.inl i)) = V.QR := fun i =>
    (P.inst V ξ ς).noiseCov_ur (Sum.inl i)
  have cR : ∀ j, noiseCov ((P.inst V ξ ς).ur (Sum.inr j)) = P.α • V.QL := fun j => by
    rw [← hα]; exact (P.inst V ξ ς).noiseCov_ur (Sum.inr j)
  refine (pi_norm_le_iff_of_nonneg hδ).2 fun ⟨k, a, b⟩ => ?_
  rw [Real.norm_eq_abs, βC_eq]
  have q0 := side_Q P.FL P.PL S.A V.sokL ξ (P.inst V ξ ς) Sum.inl cL hδ hL a b
  have q1 := side_Q P.FR P.PR S.A (V.sokR P.α) ς (P.inst V ξ ς) Sum.inr cR hδ hR a b
  have q2 := side_χ P.FL P.PL S.A V.sokL ξ (P.inst V ξ ς) Sum.inl cL hδ hL a b
  have q3 := side_χ P.FR P.PR S.A (V.sokR P.α) ς (P.inst V ξ ς) Sum.inr cR hδ hR a b
  rw [← hQL] at q0
  rw [← hQR] at q1
  rw [← hχL] at q2
  rw [← hχR] at q3
  rw [← integral_congr_ae (ae_of_all _ fun g => P.ent0 V ξ ς g a b)] at q0
  rw [← integral_congr_ae (ae_of_all _ fun g => P.ent1 V ξ ς hα g a b)] at q1
  rw [← integral_congr_ae (ae_of_all _ fun g => P.ent2 V ξ ς g a b)] at q2
  rw [← integral_congr_ae (ae_of_all _ fun g => P.ent3 V ξ ς hα g a b)] at q3
  fin_cases k
  · exact q0
  · exact q1
  · exact q2
  · exact q3

end Beta

/-! ### The order parameters -/

section Order

variable (V : KP S)

/-- `A = 2 + c_H + ‖χ⁰_R‖ + α‖χ⁰_L‖`. -/
noncomputable def A0 : ℝ := 2 + (max P.FL.cB P.FR.cB + Fintype.card τ * (P.C1 * 2)) +
  (‖(mclm V.χR : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ +
    P.α * ‖(mclm V.χL : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖)

/-- `G₀ = ‖Q_R‖_F + α‖Q_L‖_F`. -/
noncomputable def G0 : ℝ := fro V.QR + P.α * fro V.QL

/-- `c₀² = E‖∇f^L(0)‖² + d + α⁻¹(E‖∇f^R(0)‖² + d)`. -/
noncomputable def c0 (d : ℝ) : ℝ :=
  Real.sqrt ((∫ ξ, g0sq P.FL ξ ∂P.PL) + d + P.α⁻¹ * ((∫ ξ, g0sq P.FR ξ ∂P.PR) + d))

/-- The moment constant. It does not depend on `n`. -/
noncomputable def Mo (d : ℝ) : ℝ := momC (P.A0 V) (P.G0 V) (P.c0 d) P.α (Fintype.card K) S.YL.m

/-- **The constant of `thm:nonconvex`.** It depends on the numerical constants in `Q`, on `k`, `G₀` and `Mo`. It does not
depend on `n`. -/
noncomputable def Ko (Q : Consts ι κ) (d : ℝ) : ℝ :=
  Kc Q.base K (P.Mo V d) (P.Mo V d) (Cvar Q K
    (((4 * Q.α + P.G0 V) * Q.φ₁ ^ 2 + (8 * (Fintype.card K : ℝ) ^ 2 * (1 + Q.α) * Q.π₀ ^ 2 +
      (4 * Q.α + P.G0 V) * (Q.c₃ ^ 2 * (Fintype.card K : ℝ) ^ 2 * Q.π₀ ^ 2 * (1 + Q.α⁻¹)))) * P.Mo V d))

/-- `‖∇f(0)‖ ≤ c₀√n` on the good events. -/
lemma gf0_le {Q : Consts ι κ} (hα : Q.α = P.α) (ξ : ι → ΞL) (ς : κ → ΞR) {d : ℝ}
    (hL : |dev P.PL (g0sq P.FL) ξ| ≤ d) (hR : |dev P.PR (g0sq P.FR) ς| ≤ d) :
    ‖(P.inst V ξ ς).base.gf 0‖ ≤ P.c0 d * Real.sqrt (Fintype.card ι) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hQα := Q.hα
  set x := (P.inst V ξ ς).base.gf 0 with hx
  have e : ‖x‖ ^ 2 = ∑ i, g0sq P.FL (ξ i) + ∑ j, g0sq P.FR (ς j) := by
    rw [← sum_norm_rowL_sq x, Fintype.sum_sum_type]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [hx, RowBase.rowL_gf, map_zero]; rfl
    · refine sum_congr rfl fun j _ => ?_
      rw [hx, RowBase.rowL_gf, map_zero]; rfl
  have l1 := (abs_le.1 hL).2
  have r1 := (abs_le.1 hR).2
  unfold dev at l1 r1
  have l2 : ∑ i, g0sq P.FL (ξ i) ≤ (Fintype.card ι : ℝ) * ((∫ y, g0sq P.FL y ∂P.PL) + d) := by
    have h := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.1 l1) hn.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at h
  have r2 : ∑ j, g0sq P.FR (ς j) ≤ (Fintype.card κ : ℝ) * ((∫ y, g0sq P.FR y ∂P.PR) + d) := by
    have h := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.1 r1) hp.le
    rwa [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at h
  have hpn : (Fintype.card κ : ℝ) = (Fintype.card ι : ℝ) * P.α⁻¹ := by
    rw [Q.hnp, ← hα]; field_simp
  have hs : ‖x‖ ^ 2 ≤ ((∫ ξ, g0sq P.FL ξ ∂P.PL) + d + P.α⁻¹ * ((∫ ξ, g0sq P.FR ξ ∂P.PR) + d)) *
      (Fintype.card ι : ℝ) := by
    rw [e]
    rw [hpn] at r2
    nlinarith
  unfold c0
  rw [← Real.sqrt_mul' _ hn.le]
  exact Real.le_sqrt_of_sq_le hs

/-- **`thm:nonconvex`, order parameters, for a general MSR action.** Let `V` be the fixed point of `lem:causal-fp`. If
the row inputs are in the good events (which have probability at least `1 - O(1/d²)` by `good_prob`), then
`‖β(s)‖ ≤ ((1 + d)e^K - 1) n^{-1/2}` for all `s ∈ [0,1]`. -/
theorem order {Q : Consts ι κ} (hα : Q.α = P.α) (h3 : Fintype.card τ * (P.C2 * 3) ≤ Q.c₃)
    (h4 : Fintype.card τ * (P.C3 * 4) ≤ Q.c₄) (hQ : RowData.QOk Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    {ξ : ι → ΞL} {ς : κ → ΞR} {d : ℝ} (hd : 0 ≤ d)
    (hL : Good P.FL P.PL V.QR (-V.χR) (d * Q.s⁻¹) ξ)
    (hR : Good P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (d * Q.s⁻¹) ς) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖Mask.βC (P.inst V ξ ς).coords s‖ ≤
      Q.s⁻¹ * ((1 + d) * Real.exp (P.Ko V Q d) - 1) := by
  have hr : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [← hα]; exact np_ratio Q
  have hsi : 0 ≤ Q.s⁻¹ := inv_nonneg.2 Q.s_pos.le
  have hs1 : Q.s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ Q.s_one
  have hδ : 0 ≤ d * Q.s⁻¹ := mul_nonneg hd hsi
  have hδd : d * Q.s⁻¹ ≤ d := mul_le_of_le_one_right hd hs1
  have hβ := P.beta0_le V ξ ς hr hV hδ hL hR
  have hc0 : 0 ≤ P.c0 d := Real.sqrt_nonneg _
  have hf0 := P.gf0_le V hα ξ ς (hL.h0.trans hδd) (hR.h0.trans hδd)
  have hG : Mask.G0C (P.inst V ξ ς).coords = P.G0 V := by
    show fro V.QR + (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) * fro V.QL = _
    rw [hr]; rfl
  have hAc : (P.inst V ξ ς).Ac ≤ P.A0 V := by
    have h := (P.inst V ξ ς).norm_S0_le
    rw [hr] at h
    have h' : ‖(clm (P.inst V ξ ς).S0m : EuclideanSpace ℝ ((ι ⊕ κ) × K) →L[ℝ] _)‖ ≤
      ‖(mclm V.χR : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ +
      P.α * ‖(mclm V.χL : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ := h
    exact add_le_add_right h' _
  have hM : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, Mask.Wt (P.inst V ξ ς).core (θs s g) ^ 4
      ∂(gaussPi (NC ι κ K + 1)) ≤ P.Mo V d := fun s hs => by
    refine ((P.inst V ξ ς).moment Q hc0 hf0 (Set.Ioo_subset_Icc_self hs)).trans ?_
    rw [hG, hα]
    exact MProb.momC_mono (zero_le_one.trans (P.inst V ξ ς).one_le_Ac) hAc
  have hB := (P.inst V ξ ς).bhyps h3 h4 hQ
  have hK : Mask.KcC (P.inst V ξ ς).coords Q (P.Mo V d) = P.Ko V Q d := by
    unfold Mask.KcC Mask.KΦC Mask.KΨC Ko
    rw [hG]
  have hpos := (Mask.mask_deriv hB hA (P.inst V ξ ς).g4 hM).1
  intro s hs
  have h := Mask.mask_comparison_start hB hA (P.inst V ξ ς).g4 hM s hs
  rw [hK] at h hpos
  have he : Real.exp (P.Ko V Q d * s) ≤ Real.exp (P.Ko V Q d) :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right hpos.le hs.2)
  have h1 : (‖Mask.βC (P.inst V ξ ς).coords 0‖ + Q.s⁻¹) * Real.exp (P.Ko V Q d * s) ≤
      (d * Q.s⁻¹ + Q.s⁻¹) * Real.exp (P.Ko V Q d) :=
    mul_le_mul (by linarith) he (Real.exp_pos _).le (by positivity)
  have h2 := h.trans h1
  nlinarith

end Order

end PopProb

end FrozenCGMT.MSR
