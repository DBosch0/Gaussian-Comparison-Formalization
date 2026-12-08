/-
**Comparing the fixed points for two laws of the patterns** (`thm:sgd`(iii)).

At `s = 1` the order parameters of the path do not depend on the reference `V`. So the comparison theorem, applied to the
same SGD run with two references `fp(π)` and `fp(π')`, bounds `fp(π') - fp(π)`.

* `ent_one`, `sgd_ent`: the order parameters at `s = 1` do not depend on `V`.
* **`MaskPop.fp_close`**: if `L = B_L‖πL' - πL‖₁ + B_R‖πR' - πR‖₁ < 1`, then the entries of `fp(π') - fp(π)` are at most
  `e^K L`. The constants are those of `π`. `MSR/MaskUnif` makes them uniform.
* `MaskPop.sz_bdd`: the fixed points are bounded, by compactness of the simplex.
-/
import FrozenCGMT.MSR.MaskCont

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts fro)

local notation "θs" => Frozen.Core.thS

/-! ### The order parameters at `s = 1` -/

section One

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

/-- Two problems with the same rows have the same stationary point and the same `H⁻¹` at `s = 1`. -/
lemma one_congr (P P' : MProb ι κ K τ) (hS : P.S = P'.S) (h : ∀ r, P.rw r = P'.rw r) (g : Fin (NC ι κ K + 1) → ℝ) :
    P.core.X (1, 0, g) = P'.core.X (1, 0, g) ∧ P.core.HiX (1, 0, g) = P'.core.HiX (1, 0, g) := by
  have hg : ∀ z, P.data.gradΩ (1, 0, g) z = P'.data.gradΩ (1, 0, g) z := fun z => by
    ext ⟨r, a⟩
    have hM : (∑ c, g c • P.Mc c) z (r, a) = (∑ c, g c • P'.Mc c) z (r, a) := by
      rcases r with i | j
      · rw [MProb.sumM_L, MProb.sumM_L, hS]
      · rw [MProb.sumM_R, MProb.sumM_R, hS]
    rw [MProb.grad_apply, MProb.grad_apply, h r, hM]
    ring
  have hX : P.core.X (1, 0, g) = P'.core.X (1, 0, g) := by
    refine (P'.stat_iff (1, 0, g) (by rw [← hS]; exact P.cdata.X_dual _)).1 ?_
    rw [← hg]
    exact (P.stat_iff (1, 0, g) (P.cdata.X_dual _)).2 rfl
  refine ⟨hX, ?_⟩
  have h1 := P.core.toData.hasFDerivAt_gradΩ (1, 0, g) (P.core.X (1, 0, g))
  have h2 := P'.core.toData.hasFDerivAt_gradΩ (1, 0, g) (P.core.X (1, 0, g))
  have hf : P.core.toData.gradΩ (1, 0, g) = P'.core.toData.gradΩ (1, 0, g) := funext hg
  rw [hf] at h1
  have hH : P.core.HX (1, 0, g) = P'.core.HX (1, 0, g) := by
    show P.core.Hop (1, 0, g) (P.core.X (1, 0, g)) = P'.core.Hop (1, 0, g) (P'.core.X (1, 0, g))
    rw [← hX]
    exact h1.unique h2
  show (P.core.HX (1, 0, g)).inverse = (P'.core.HX (1, 0, g)).inverse
  rw [hH]

lemma ent_one (P P' : MProb ι κ K τ) (hS : P.S = P'.S) (h : ∀ r, P.rw r = P'.rw r) (A : Finset K) (i : Fin 4 × K × K)
    (g : Fin (NC ι κ K + 1) → ℝ) : Mask.entC P.core A i (θs 1 g) = Mask.entC P'.core A i (θs 1 g) := by
  have e : (θs 1 g : Frozen.Par (NC ι κ K)) = (1, 0, g) := by simp [Frozen.Core.thS, Frozen.Core.th]
  obtain ⟨h1, h2⟩ := one_congr P P' hS h g
  rw [e]
  unfold Mask.entC Mask.Gcp Mask.GC Mask.xcp
  rw [h1, h2]

end One

/-- The entries of the order parameters. -/
def tg {K : Type*} [Fintype K] {S : Cols K} (V : KP S) (i : Fin 4 × K × K) : ℝ :=
  ![V.QL i.2.1 i.2.2, V.QR i.2.1 i.2.2, V.χL i.2.1 i.2.2, V.χR i.2.1 i.2.2] i.1

variable {M : ℕ}

lemma rows_congr {D D' : SGDPop M} (hG : D.G = D'.G) (hb : D.b = D'.b) (x : Inp M) :
    D.rowsL x = D'.rowsL x ∧ D.rowsR x = D'.rowsR x := by
  rcases D with ⟨G, b⟩
  rcases D' with ⟨G', b'⟩
  simp only at hG hb
  subst hG hb
  exact ⟨rfl, rfl⟩

/-- **The order parameters of SGD at `s = 1` do not depend on `V`.** -/
lemma sgd_ent {D D' : SGDPop M} (hG : D.G = D'.G) (hb : D.b = D'.b) {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (V V' : KP (sgdCols M)) (ξ : ι → Inp M) (ς : κ → Inp M)
    (i : Fin 4 × SK M × SK M) :
    Mask.βC (D.path V ξ ς).coords 1 i + tg V i = Mask.βC (D'.path V' ξ ς).coords 1 i + tg V' i := by
  have e : ∀ (D : SGDPop M) (V : KP (sgdCols M)), Mask.βC (D.path V ξ ς).coords 1 i =
      (∫ g, Mask.entC (D.path V ξ ς).core (sgdCols M).A i (θs 1 g) ∂(gaussPi (NC ι κ (SK M) + 1))) - tg V i :=
    fun D V => rfl
  rw [e, e, sub_add_cancel, sub_add_cancel]
  have hr : ∀ r, (D.path V ξ ς).rw r = (D'.path V' ξ ς).rw r := fun r => by
    rcases r with i | j
    · exact (rows_congr hG hb (ξ i)).1
    · exact (rows_congr hG hb (ς j)).2
  have hS : ∀ (D : SGDPop M) (V : KP (sgdCols M)), (D.path V ξ ς).S = sgdCols M := fun _ _ => rfl
  have h := fun g => ent_one (D.path V ξ ς) (D'.path V' ξ ς) ((hS D V).trans (hS D' V').symm) hr (sgdCols M).A i g
  exact integral_congr_ae (ae_of_all _ h)

/-! ### The local comparison -/

namespace MaskPop

variable (D : MaskPop)

/-- `B_L`. -/
noncomputable def bL (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR] : ℝ :=
  BG (D.sgd πL πR).famL D.μy (D.sgd πL πR).pop.fp.QR (-(D.sgd πL πR).pop.fp.χR)

/-- `B_R`. -/
noncomputable def bR (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR] : ℝ :=
  BG (D.sgd πL πR).famR D.μw (D.α • (D.sgd πL πR).pop.fp.QL) (-(D.α • (D.sgd πL πR).pop.fp.χL))

/-- `V_L`. -/
noncomputable def vL (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR] : ℝ :=
  VG (D.sgd πL πR).famL D.μy (D.sgd πL πR).pop.fp.QR (-(D.sgd πL πR).pop.fp.χR)

/-- `V_R`. -/
noncomputable def vR (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR] : ℝ :=
  VG (D.sgd πL πR).famR D.μw (D.α • (D.sgd πL πR).pop.fp.QL) (-(D.α • (D.sgd πL πR).pop.fp.χL))

/-- The entries of the fixed point. -/
noncomputable def fpe (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR] :
    Fin 4 × SK M × SK M → ℝ := tg (D.sgd πL πR).pop.fp

/-- `|η| + |η/b|`. -/
noncomputable def cm : ℝ := |D.G.η| + |D.G.η / D.b|

/-- The numerical constants. They depend on the size through `n` and `p` only, and not on the patterns. -/
noncomputable def cs (M : ℕ) {ι κ : Type*} [Fintype ι] [Fintype κ] (hα : 0 < D.α)
    (hnp : (Fintype.card ι : ℝ) = D.α * Fintype.card κ) (hn : 1 ≤ (Fintype.card ι : ℝ)) : Consts ι κ where
  μ := 1
  c₃ := |Fintype.card (Fin M × Fin 3) * (D.cm * D.G.C * 3)|
  c₄ := |Fintype.card (Fin M × Fin 3) * (D.cm * D.G.C * 4)|
  π₀ := 1 + D.α
  φ₁ := 2 + 2 * D.α
  φ₂ := 2 + 2 * D.α
  α := D.α
  hμ := one_pos
  hc₃ := abs_nonneg _
  hc₄ := abs_nonneg _
  hπ₀ := by positivity
  hφ₁ := by positivity
  hφ₂ := by positivity
  hα := hα
  hn := hn
  hnp := hnp

section Local

variable (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR]

lemma C1_eq : (D.sgd πL πR).pop.C1 = D.cm * D.G.C + 1 := max_self _
lemma C2_eq : (D.sgd πL πR).pop.C2 = D.cm * D.G.C := max_self _
lemma C3_eq : (D.sgd πL πR).pop.C3 = D.cm * D.G.C := max_self _

lemma cs_hyps {ι κ : Type*} [Fintype ι] [Fintype κ] (hα : 0 < D.α)
    (hnp : (Fintype.card ι : ℝ) = D.α * Fintype.card κ) (hn : 1 ≤ (Fintype.card ι : ℝ)) :
    (D.sgd πL πR).pop.QHyps (D.cs M hα hnp hn) where
  hα := rfl
  h3 := by rw [C2_eq]; exact le_abs_self _
  h4 := by rw [C3_eq]; exact le_abs_self _
  hQ := by
    exact ⟨⟨by simp only [cs]; linarith, by simp only [cs]; linarith⟩,
      ⟨by simp only [cs]; linarith, by simp only [cs]; linarith⟩,
      ⟨by simp only [cs]; linarith, by simp only [cs]; linarith⟩⟩

variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

variable {D}

/-- The numerical constants at size `n`. -/
noncomputable def Qs (M : ℕ) (Z : SGDPop.Grow D.α ι κ) (n : ℕ) : Consts (ι n) (κ n) :=
  D.cs M Z.hα (Z.hnp n) (PopProb.one_le_card (ι n))

/-- The rate `K` of the comparison. It does not depend on the size (`kK_eq`). -/
noncomputable def kK (Z : SGDPop.Grow D.α ι κ) (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL]
    [IsProbabilityMeasure πR] : ℝ :=
  (D.sgd πL πR).pop.Ko (D.sgd πL πR).pop.fp (Qs M Z 0) 1

lemma kK_eq (Z : SGDPop.Grow D.α ι κ) (n : ℕ) :
    (D.sgd πL πR).pop.Ko (D.sgd πL πR).pop.fp (Qs M Z n) 1 = kK Z πL πR :=
  (D.sgd πL πR).pop.Ko_congr (D.sgd πL πR).pop.fp (Q := Qs M Z n) (Q' := Qs M Z 0)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ 1

/-- One SGD run at `s = 1`, compared with `fp(πL, πR)`. -/
lemma one_le (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) (n : ℕ) (s : ι n → Pat M) (c : κ n → Pat M) {u : ℝ} (hu : 0 ≤ u)
    (h1 : D.δ πL πR s c u ≤ 1) {y : ι n → ℝ} {w : κ n → ℝ} (hG : D.GoodM πL πR s c u y w)
    (i : Fin 4 × SK M × SK M) :
    |Mask.βC ((D.sgd πL πR).path (D.sgd πL πR).pop.fp (fun i => (y i, s i)) fun j => (w j, c j)).coords 1 i| ≤
      (D.δ πL πR s c u + (Qs M Z n).s⁻¹) * Real.exp (kK Z πL πR) := by
  have h := D.rate πL πR hM (Q := Qs M Z n) (D.cs_hyps πL πR Z.hα (Z.hnp n) (PopProb.one_le_card (ι n))) s c hu h1 hG 1
    (by simp)
  rw [kK_eq] at h
  have h2 := (norm_le_pi_norm (Mask.βC ((D.sgd πL πR).path (D.sgd πL πR).pop.fp
    (fun i => (y i, s i)) fun j => (w j, c j)).coords 1) i).trans h
  rw [Real.norm_eq_abs] at h2
  have h3 : 0 ≤ (Qs M Z n).s⁻¹ := inv_nonneg.2 (Qs M Z n).s_pos.le
  linarith

/-- The bad event has small probability, for all masks. -/
lemma bad_small (Z : SGDPop.Grow D.α ι κ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n => ENNReal.ofReal (D.vL πL πR / (Fintype.card (ι n) * u ^ 2)) +
      ENNReal.ofReal (D.vR πL πR / (Fintype.card (κ n) * u ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ENNReal.ofReal (D.vL πL πR / (Fintype.card (ι n) * u ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop (Z.hn.atTop_mul_const (by positivity)))
  have h2 : Tendsto (fun n => ENNReal.ofReal (D.vR πL πR / (Fintype.card (κ n) * u ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop ((grow_p Z).atTop_mul_const (by positivity)))
  simpa using h1.add h2

/-- Patterns whose frequencies are close to `π`. -/
lemma exists_pat {σ : ℕ → Type*} [∀ n, Fintype (σ n)] [∀ n, Nonempty (σ n)]
    (hn : Tendsto (fun n => (Fintype.card (σ n) : ℝ)) atTop atTop) (π : Measure (Pat M)) [IsProbabilityMeasure π]
    {u : ℝ} (hu : 0 < u) : ∀ᶠ n in atTop, ∃ s : σ n → Pat M, tvd s π ≤ u := by
  have h1 : Tendsto (fun n => Real.sqrt (2 ^ M / Fintype.card (σ n))) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop hn)
  rw [Real.sqrt_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hu)] with n hn'
  obtain ⟨s, hs⟩ := exists_le_integral (μ := Measure.pi fun _ : σ n => π) (f := fun s : σ n → Pat M => tvd s π)
    Integrable.of_finite
  exact ⟨s, hs.trans ((tvd_iid π).trans hn'.le)⟩

variable (πL' πR' : Measure (Pat M)) [IsProbabilityMeasure πL'] [IsProbabilityMeasure πR']

/-- **The local comparison of two fixed points.** The constants are those of `(πL, πR)`. -/
theorem fp_close (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M)
    (hL : D.bL πL πR * l1 πL' πL + D.bR πL πR * l1 πR' πR < 1) (i : Fin 4 × SK M × SK M) :
    |D.fpe πL' πR' i - D.fpe πL πR i| ≤
      Real.exp (kK Z πL πR) * (D.bL πL πR * l1 πL' πL + D.bR πL πR * l1 πR' πR) := by
  set L := D.bL πL πR * l1 πL' πL + D.bR πL πR * l1 πR' πR with hLdef
  set E := Real.exp (kK Z πL πR)
  set E' := Real.exp (kK Z πL' πR')
  set b := D.bL πL πR + D.bR πL πR + 1 with hb
  set b' := D.bL πL' πR' + D.bR πL' πR' + 1 with hb'
  have p1 : 0 ≤ D.bL πL πR := BG_nonneg _ _
  have p2 : 0 ≤ D.bR πL πR := BG_nonneg _ _
  have p3 : 0 ≤ D.bL πL' πR' := BG_nonneg _ _
  have p4 : 0 ≤ D.bR πL' πR' := BG_nonneg _ _
  have hE : 0 < E := Real.exp_pos _
  have hE' : 0 < E' := Real.exp_pos _
  have hs : Tendsto (fun n => (Qs M Z n).s⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    exact Real.tendsto_sqrt_atTop.comp Z.hn
  have hq : (0 : ENNReal) < 1 / 4 := by simp
  -- the bound for every small `u`
  have key : ∀ u : ℝ, 0 < u → L + b * u ≤ 1 → b' * u ≤ 1 →
      |D.fpe πL' πR' i - D.fpe πL πR i| ≤ (L + b * u + u) * E + (b' * u + u) * E' := fun u hu hu1 hu2 => by
    obtain ⟨n, ⟨⟨⟨⟨s, hs1⟩, ⟨c, hc1⟩⟩, hbad⟩, hbad'⟩, hsn⟩ := ((((exists_pat Z.hn πL' hu).and
      (exists_pat (grow_p Z) πR' hu)).and ((bad_small πL πR Z hu).eventually (ge_mem_nhds hq))).and
      ((bad_small πL' πR' Z hu).eventually (ge_mem_nhds hq))).and (hs.eventually (gt_mem_nhds hu)) |>.exists
    have hA := (D.prob_good πL πR s c hu).trans hbad
    have hB := (D.prob_good πL' πR' s c hu).trans hbad'
    obtain ⟨q, hq1, hq2⟩ := exists_not_not hA hB
    simp only [Set.mem_setOf_eq, not_not] at hq1 hq2
    have t1 : tvd s πL ≤ u + l1 πL' πL := (tvd_le s πL' πL).trans (by linarith)
    have t2 : tvd c πR ≤ u + l1 πR' πR := (tvd_le c πR' πR).trans (by linarith)
    have d1 : D.δ πL πR s c u ≤ L + b * u := by
      show D.bL πL πR * tvd s πL + D.bR πL πR * tvd c πR + u ≤ _
      have m1 := mul_le_mul_of_nonneg_left t1 p1
      have m2 := mul_le_mul_of_nonneg_left t2 p2
      rw [hLdef, hb]
      linarith
    have d2 : D.δ πL' πR' s c u ≤ b' * u := by
      show D.bL πL' πR' * tvd s πL' + D.bR πL' πR' * tvd c πR' + u ≤ _
      have m1 := mul_le_mul_of_nonneg_left hs1 p3
      have m2 := mul_le_mul_of_nonneg_left hc1 p4
      rw [hb']
      linarith
    have r1 := one_le πL πR Z hM n s c hu.le (d1.trans hu1) hq1 i
    have r2 := one_le πL' πR' Z hM n s c hu.le (d2.trans hu2) hq2 i
    have he := sgd_ent (D := D.sgd πL πR) (D' := D.sgd πL' πR') rfl rfl (D.sgd πL πR).pop.fp
      (D.sgd πL' πR').pop.fp (fun i => (q.1 i, s i)) (fun j => (q.2 j, c j)) i
    have m1 : (D.δ πL πR s c u + (Qs M Z n).s⁻¹) * E ≤ (L + b * u + u) * E :=
      mul_le_mul_of_nonneg_right (by linarith) hE.le
    have m2 : (D.δ πL' πR' s c u + (Qs M Z n).s⁻¹) * E' ≤ (b' * u + u) * E' :=
      mul_le_mul_of_nonneg_right (by linarith) hE'.le
    have a1 := abs_le.1 (r1.trans m1)
    have a2 := abs_le.1 (r2.trans m2)
    show |tg (D.sgd πL' πR').pop.fp i - tg (D.sgd πL πR).pop.fp i| ≤ _
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  -- the limit `u → 0`
  have hc : Tendsto (fun u : ℝ => (L + b * u + u) * E + (b' * u + u) * E') (𝓝[>] 0)
      (𝓝 ((L + b * 0 + 0) * E + (b' * 0 + 0) * E')) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hcont : Continuous fun u : ℝ => (L + b * u + u) * E + (b' * u + u) * E' := by fun_prop
    exact hcont.tendsto 0
  have hv : (L + b * 0 + 0) * E + (b' * 0 + 0) * E' = E * L := by ring
  rw [hv] at hc
  refine ge_of_tendsto hc ?_
  have e1 : ∀ᶠ u : ℝ in 𝓝[>] 0, L + b * u < 1 := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hcont : Continuous fun u : ℝ => L + b * u := by fun_prop
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hL))
  have e2 : ∀ᶠ u : ℝ in 𝓝[>] 0, b' * u < 1 := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hcont : Continuous fun u : ℝ => b' * u := by fun_prop
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [e1, e2, self_mem_nhdsWithin] with u h1 h2 h3
  exact key u h3 h1.le h2.le

/-! ### The fixed points are bounded -/

lemma real_mem (π : Measure (Pat M)) [IsProbabilityMeasure π] :
    (fun q => π.real {q}) ∈ stdSimplex ℝ (Pat M) := ⟨fun q => measureReal_nonneg, by simp⟩

lemma subseq_meas (π : ℕ → Measure (Pat M)) [∀ k, IsProbabilityMeasure (π k)] :
    ∃ (v : Pat M → ℝ) (φ : ℕ → ℕ), v ∈ stdSimplex ℝ (Pat M) ∧ StrictMono φ ∧
      Tendsto (fun k => l1 (π (φ k)) (mkπ v)) atTop (𝓝 0) := by
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_stdSimplex ℝ (Pat M)).tendsto_subseq fun n => real_mem (π n)
  refine ⟨v, φ, hv, hφ, ?_⟩
  have h : Tendsto (fun k => ∑ q, |(π (φ k)).real {q} - v q|) atTop (𝓝 (∑ q : Pat M, |v q - v q|)) :=
    tendsto_finsetSum _ fun q _ => (((tendsto_pi_nhds.1 hlim q)).sub_const (v q)).abs
  simp only [sub_self, abs_zero, sum_const_zero] at h
  refine h.congr fun k => ?_
  unfold l1
  exact sum_congr rfl fun q _ => by rw [mkπ_real hv]

/-- **The fixed points are bounded, uniformly in the laws of the patterns.** -/
theorem sz_bdd (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) : ∃ R : ℝ, 0 ≤ R ∧
    ∀ (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR],
      ∀ i, |D.fpe πL πR i| ≤ R := by
  by_contra hno
  have h : ∀ k : ℕ, ∃ (πL πR : ProbabilityMeasure (Pat M)) (i : Fin 4 × SK M × SK M),
      (k : ℝ) < |D.fpe (πL : Measure (Pat M)) (πR : Measure (Pat M)) i| := fun k => by
    by_contra hk
    refine hno ⟨k, Nat.cast_nonneg k, fun πL πR _ _ i => ?_⟩
    by_contra hlt
    exact hk ⟨⟨πL, inferInstance⟩, ⟨πR, inferInstance⟩, i, not_le.1 hlt⟩
  choose a c i hi using h
  obtain ⟨v, φ, hv, hφ, hvl⟩ := subseq_meas fun k => (a k : Measure (Pat M))
  obtain ⟨v', φ', hv', hφ', hvl'⟩ := subseq_meas fun k => (c (φ k) : Measure (Pat M))
  have := mkπ_prob hv
  have := mkπ_prob hv'
  have hvl2 : Tendsto (fun k => l1 (a (φ (φ' k)) : Measure (Pat M)) (mkπ v)) atTop (𝓝 0) :=
    hvl.comp hφ'.tendsto_atTop
  have hlim := (hvl2.const_mul (D.bL (mkπ v) (mkπ v'))).add (hvl'.const_mul (D.bR (mkπ v) (mkπ v')))
  rw [mul_zero, mul_zero, add_zero] at hlim
  set T := ∑ j, |D.fpe (mkπ v) (mkπ v') j| + Real.exp (kK Z (mkπ v) (mkπ v')) with hT
  have hm : Tendsto (fun k => ((φ (φ' k) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hφ.tendsto_atTop.comp hφ'.tendsto_atTop)
  obtain ⟨k, h1, h2⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and (hm.eventually_ge_atTop T)).exists
  have h3 := fp_close (mkπ v) (mkπ v') (a (φ (φ' k)) : Measure (Pat M)) (c (φ (φ' k)) : Measure (Pat M))
    Z hM h1 (i (φ (φ' k)))
  have h4 := hi (φ (φ' k))
  have h5 := single_le_sum (f := fun j => |D.fpe (mkπ v) (mkπ v') j|) (fun _ _ => abs_nonneg _)
    (mem_univ (i (φ (φ' k))))
  have h6 : Real.exp (kK Z (mkπ v) (mkπ v')) * (D.bL (mkπ v) (mkπ v') * l1 (a (φ (φ' k)) : Measure (Pat M)) (mkπ v) +
      D.bR (mkπ v) (mkπ v') * l1 (c (φ (φ' k)) : Measure (Pat M)) (mkπ v')) ≤
      Real.exp (kK Z (mkπ v) (mkπ v')) := mul_le_of_le_one_right (Real.exp_pos _).le h1.le
  have h7 := abs_sub_abs_le_abs_sub (D.fpe (a (φ (φ' k)) : Measure (Pat M)) (c (φ (φ' k)) : Measure (Pat M))
    (i (φ (φ' k)))) (D.fpe (mkπ v) (mkπ v') (i (φ (φ' k))))
  linarith

end Local

end MaskPop

end FrozenCGMT.MSR
