/-
**Sequences of problems at the population fixed point, and uniqueness of the fixed point** (`cor:fp-unique`).

* `PopHyp.transfer`, `PopSol.transfer`: the hypotheses and the fixed point depend on the sizes `(n, p)` only through
  the scalar constants (`SameScalars`), so they transfer between sizes with the same `α = n/p`.
* `PopSol.seqFam`, `PopSol.seqHyp`: along any sequence of sizes with the same scalars and `n → ∞`, the constructed
  models at one population fixed point satisfy `SeqHyp`. Hence every sequence theorem of `W2/` (`thm:obs-w2`,
  `cor:chaos`) holds with no fixed-point hypothesis.
* `Consts.blow`: sizes `(n(m+1), p(m+1))`, so such a sequence always exists.
* `PopSol.unique`: **`cor:fp-unique`**. At `s = 1` the saddle point and the Hessian do not involve the fixed point
  (`ent_one_eq`), and `thm:main` along the blown-up sequence identifies any two fixed points.
-/
import FrozenCGMT.Frozen.Construct
import FrozenCGMT.W2.ChaosJoint
import FrozenCGMT.W2.ChaosDyn

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Consts)

variable {ι κ ι' κ' K : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] [DecidableEq K]

/-! ### Transfer between sizes -/

section Transfer

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL]
  [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR}
  {Q : Consts ι κ}

lemma RowData.QOk.transfer (hQ : RowData.QOk Q) {Q' : Consts ι' κ'} (h : SameScalars Q' Q) :
    RowData.QOk Q' where
  hφ₁ := by rw [h.hφ₁, h.hα]; exact hQ.hφ₁
  hφ₂ := by rw [h.hφ₂, h.hα]; exact hQ.hφ₂
  hπ₀ := by rw [h.hπ₀, h.hα]; exact hQ.hπ₀

theorem PopHyp.transfer (H : PopHyp Q FL FR PL PR) {Q' : Consts ι' κ'} (h : SameScalars Q' Q) :
    PopHyp Q' FL FR PL PR where
  regL := by rw [h.hc₃, h.hc₄]; exact H.regL
  regR := by rw [h.hc₃, h.hc₄]; exact H.regR
  hμL := H.hμL.trans h.hμ.symm
  hμR := H.hμR.trans h.hμ.symm
  hJ := H.hJ
  probL := H.probL
  probR := H.probR
  hgL := H.hgL
  hgR := H.hgR
  hQ := H.hQ.transfer h

/-- The fixed point at another size with the same scalars. -/
noncomputable def PopSol.transfer (S : PopSol Q FL FR PL PR) (Q' : Consts ι' κ') (h : SameScalars Q' Q) :
    PopSol Q' FL FR PL PR where
  QL := S.QL
  QR := S.QR
  tL := S.tL
  tR := S.tR
  hQL := S.hQL
  hQR := S.hQR
  htL := S.htL
  htR := S.htR
  eQL := S.eQL
  eQR := by rw [h.hα]; exact S.eQR
  etL := by rw [h.hα]; exact S.etL
  etR := by rw [h.hα]; exact S.etR
  bound := by rw [h.hα, h.hμ]; exact S.bound

end Transfer

/-- **Blow-up**: sizes `(n(m+1), p(m+1))` with the same scalars. -/
def blow (Q : Consts ι κ) (m : ℕ) : Consts (ι × Fin (m + 1)) (κ × Fin (m + 1)) where
  μ := Q.μ
  c₃ := Q.c₃
  c₄ := Q.c₄
  π₀ := Q.π₀
  φ₁ := Q.φ₁
  φ₂ := Q.φ₂
  α := Q.α
  hμ := Q.hμ
  hc₃ := Q.hc₃
  hc₄ := Q.hc₄
  hπ₀ := Q.hπ₀
  hφ₁ := Q.hφ₁
  hφ₂ := Q.hφ₂
  hα := Q.hα
  hnp := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [Q.hnp]; ring
  hn := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have h1 : (1:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    nlinarith [Q.hn]

lemma blow_same (Q : Consts ι κ) (m : ℕ) : SameScalars (blow Q m) Q := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma blow_tendsto (Q : Consts ι κ) :
    Tendsto (fun m => (Fintype.card (ι × Fin (m + 1)) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [Q.hn]

/-! ### The sequence at one fixed point -/

section Seq

variable [Nonempty K] {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL]
  [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR} {Q : Consts ι κ}
  {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
  [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]

/-- The constructed models along a sequence of sizes, at one population fixed point. -/
noncomputable def PopSol.seqFam (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (Qn : ∀ n, Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q) (x : ΞL) (y : ΞR) (n : ℕ) :
    IIDFam (Qn n) (FL.withT S.tL) (FR.withT S.tR) (Option ((a n ⊕ b n) × K)) (NC (a n) (b n) K) :=
  (S.transfer (Qn n) (hs n)).family (H.transfer (hs n)) (fun _ => x, fun _ => y)

/-- **Every sequence of sizes with the same scalars and `n → ∞` satisfies `SeqHyp`**: no fixed point is assumed. -/
theorem PopSol.seqHyp (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (Qn : ∀ n, Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q) (x : ΞL) (y : ΞR)
    (hn : Tendsto (fun n => (Fintype.card (a n) : ℝ)) atTop atTop) :
    SeqHyp (S.seqFam H Qn hs x y) PL PR where
  fp n := (S.transfer (Qn n) (hs n)).popFP (H.transfer (hs n)) _ _
  hg4L := hg4L
  hg4R := hg4R
  hQ n := ⟨(hs n).hμ.trans (hs 0).hμ.symm, (hs n).hc₃.trans (hs 0).hc₃.symm, (hs n).hc₄.trans (hs 0).hc₄.symm,
    (hs n).hπ₀.trans (hs 0).hπ₀.symm, (hs n).hφ₁.trans (hs 0).hφ₁.symm, (hs n).hφ₂.trans (hs 0).hφ₂.symm,
    (hs n).hα.trans (hs 0).hα.symm⟩
  hL n := rfl
  hR n := rfl
  hm n := (hs n).hμ.trans (hs 0).hμ.symm
  hφ₁ := by have := (H.hQ.transfer (hs 0)).hφ₁.1; linarith
  hφ₂ := by have := (H.hQ.transfer (hs 0)).hφ₂.1; linarith
  hn := hn

end Seq

/-! ### Uniqueness -/

/-- Two models with the same `∇f` and couplings have the same saddle point and Hessian at `s = 1`. -/
lemma model_one_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {N : ℕ}
    (m m' : Frozen.Model E N) (hf : m.gf = m'.gf) (hM : m.M = m'.M)
    (hJ : m.J = m'.J) (hμ : m.μ = m'.μ) (g : Fin (N + 1) → ℝ) :
    m.X (Frozen.Core.thS 1 g) = m'.X (Frozen.Core.thS 1 g) ∧
      m.HiX (Frozen.Core.thS 1 g) = m'.HiX (Frozen.Core.thS 1 g) := by
  have h0 : (Frozen.Core.thS 1 g).2.1 = 0 := by simp [Frozen.Core.thS, Frozen.Core.th]
  have hG : ∀ x, m.gradΩ (Frozen.Core.thS 1 g) x = m'.gradΩ (Frozen.Core.thS 1 g) x := fun x => by
    simp only [Frozen.Data.gradΩ, h0, hf, hM]; simp
  have hH : ∀ x, m.Hop (Frozen.Core.thS 1 g) x = m'.Hop (Frozen.Core.thS 1 g) x := fun x => by
    simp only [Frozen.Data.Hop, h0, hf, hM]; simp
  have hX : m.X (Frozen.Core.thS 1 g) = m'.X (Frozen.Core.thS 1 g) := by
    refine (saddle_existsUnique m.hμ (m.contDiff_Gmap.differentiable (by norm_num)) m.Gmap_pos
      (Frozen.Core.thS 1 g)).unique ⟨m.Gmap_X _, (m.X_spec _).2⟩ ?_
    have e : ∀ x, m.Gmap (Frozen.Core.thS 1 g, x) = m'.Gmap (Frozen.Core.thS 1 g, x) := fun x => by
      show m.J (m.gradΩ _ x) = m'.J (m'.gradΩ _ x)
      rw [hG, hJ]
    refine ⟨(e _).trans (m'.Gmap_X _), ?_⟩
    rw [e, hμ]; exact (m'.X_spec _).2
  refine ⟨hX, ?_⟩
  show (m.Hop _ (m.X _)).inverse = (m'.Hop _ (m'.X _)).inverse
  rw [hX, hH]

section Unique

variable [Nonempty K] {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL]
  [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR}

/-- **The order parameters at `s = 1` do not involve the fixed point.** -/
lemma ent_one_eq {Q : Consts ι κ} (S S' : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (ξ : ι → ΞL) (ς : κ → ΞR) (i : Fin 4 × K × K) (g : Fin (NC ι κ K + 1) → ℝ) :
    ent (S.mdl H ξ ς) i (Frozen.Core.thS 1 g) = ent (S'.mdl H ξ ς) i (Frozen.Core.thS 1 g) := by
  obtain ⟨hX, hH⟩ := model_one_eq (S.mdl H ξ ς) (S'.mdl H ξ ς) rfl rfl rfl rfl g
  have hG : Gm (ι := ι) (κ := κ) (K := K) (S.mdl H ξ ς) (Frozen.Core.thS 1 g) =
      Gm (S'.mdl H ξ ς) (Frozen.Core.thS 1 g) := by
    unfold Gm; rw [hH]
  simp only [ent, hX, hG]

/-- The target vector `(Q_L, Q_R, χ⁰_L, χ⁰_R)`. -/
noncomputable def PopSol.target {Q : Consts ι κ} (S : PopSol Q FL FR PL PR) (i : Fin 4 × K × K) : ℝ :=
  ![S.QL i.2.1 i.2.2, S.QR i.2.1 i.2.2, S.χL i.2.1 i.2.2, S.χR i.2.1 i.2.2] i.1

/-- **The order parameters converge in probability along the blown-up sequence.** -/
theorem PopSol.tendsto_ent [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (S : PopSol Q FL FR PL PR)
    (H : PopHyp Q FL FR PL PR) (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL)
    (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR) (i : Fin 4 × K × K) {τ : ℝ} (hτ : 0 < τ) :
    haveI := H.probL; haveI := H.probR
    Tendsto (fun m => (((Measure.pi fun _ : ι × Fin (m + 1) => PL).prod
        (Measure.pi fun _ : κ × Fin (m + 1) => PR)).prod (gaussPi (NC (ι × Fin (m + 1)) (κ × Fin (m + 1)) K + 1)))
      {p | τ ≤ |ent ((S.transfer (blow Q m) (blow_same Q m)).mdl (H.transfer (blow_same Q m)) p.1.1 p.1.2) i
        (Frozen.Core.thS 1 p.2) - S.target i|}) atTop (𝓝 0) := by
  haveI := H.probL; haveI := H.probR
  obtain ⟨x⟩ : Nonempty ΞL := PL.nonempty_of_neZero
  obtain ⟨y⟩ : Nonempty ΞR := PR.nonempty_of_neZero
  let F : ∀ m, IIDFam (blow Q m) (FL.withT S.tL) (FR.withT S.tR)
      (Option ((ι × Fin (m + 1) ⊕ κ × Fin (m + 1)) × K)) (NC (ι × Fin (m + 1)) (κ × Fin (m + 1)) K) :=
    fun m => (S.transfer (blow Q m) (blow_same Q m)).family (H.transfer (blow_same Q m))
      (fun _ => x, fun _ => y)
  have hsc : ∀ m, SameScalars (blow Q m) (blow Q 0) := fun m => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hs : Tendsto (fun m => (blow Q m).s) atTop atTop := by
    simp only [Est.Consts.s]; exact Real.tendsto_sqrt_atTop.comp (blow_tendsto Q)
  have hb : ∀ ε : ℝ, 0 < ε → ∃ c' b : ℝ, ∃ a : ENNReal, a ≤ ENNReal.ofReal ε ∧
      ∀ m (t : ℝ), 0 < t → (((Measure.pi fun _ : ι × Fin (m + 1) => PL).prod
        (Measure.pi fun _ : κ × Fin (m + 1) => PR)).prod (gaussPi (NC (ι × Fin (m + 1)) (κ × Fin (m + 1)) K + 1)))
        {p | (c' + t) / (blow Q m).s ≤ |ent ((F m).m p.1) i (Frozen.Core.thS 1 p.2) - S.target i|} ≤
        a + ENNReal.ofReal (b / t ^ 2) := by
    intro ε hε
    obtain ⟨R, hR1, hR2⟩ := (((tendsto_err0 F PL PR).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).and
      (eventually_gt_atTop 0)).exists
    refine ⟨(1 + R) * Real.exp (Kbc (F 0).C₀ (blow Q 0) K (Real.sqrt (R ^ 2 + R ^ 2 / Q.α))) - 1,
      Vc (F 0).C₀ (blow Q 0) (Real.sqrt (R ^ 2 + R ^ 2 / Q.α)), err0 (F 0) PL PR R R R, hR1, fun m t ht => ?_⟩
    have h := Bridge.joint_order (F m) PL PR
      ((S.transfer (blow Q m) (blow_same Q m)).popFP (H.transfer (blow_same Q m)) _ _) hg4L hg4R hR2 hR2 hR2 i ht
    have e1 := Kbc_congr (K := K) (F m).C₀ (F 0).C₀ (hsc m) rfl rfl rfl (Real.sqrt (R ^ 2 + R ^ 2 / Q.α))
    have e2 := Vc_congr (K := K) (F m).C₀ (F 0).C₀ (hsc m) rfl rfl rfl (Real.sqrt (R ^ 2 + R ^ 2 / Q.α))
    have e3 : tgt (F m).C₀ i = S.target i := rfl
    rw [← e1, ← e2, ← e3]
    exact h
  exact W2.tendsto_of_scaled_bound _ hs hb hτ

/-- **`cor:fp-unique`**: any two population fixed points have the same order parameters. -/
theorem PopSol.target_unique [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (S S' : PopSol Q FL FR PL PR)
    (H : PopHyp Q FL FR PL PR) (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL)
    (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR) : S.target = S'.target := by
  haveI := H.probL; haveI := H.probR
  funext i
  by_contra hne
  set τ := |S.target i - S'.target i| / 2
  have hτ : 0 < τ := half_pos (abs_pos.2 (sub_ne_zero.2 hne))
  have h := (S.tendsto_ent H hg4L hg4R i hτ).add (S'.tendsto_ent H hg4L hg4R i hτ)
  rw [add_zero] at h
  obtain ⟨m, hm⟩ := (h.eventually (gt_mem_nhds one_pos)).exists
  refine absurd hm (not_lt.2 ?_)
  -- the two events cover the whole space
  refine le_trans (le_of_eq ?_) (measure_union_le _ _)
  rw [← measure_univ (μ := (((Measure.pi fun _ : ι × Fin (m + 1) => PL).prod
    (Measure.pi fun _ : κ × Fin (m + 1) => PR)).prod (gaussPi (NC (ι × Fin (m + 1)) (κ × Fin (m + 1)) K + 1))))]
  congr 1
  symm
  refine Set.eq_univ_of_forall fun p => ?_
  by_contra hp
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hp
  obtain ⟨h1, h2⟩ := hp
  rw [ent_one_eq (S'.transfer (blow Q m) (blow_same Q m)) (S.transfer (blow Q m) (blow_same Q m))] at h2
  have this : |S.target i - S'.target i| < τ + τ := by
    rw [abs_lt] at h1 h2 ⊢
    exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  simp only [τ, add_halves] at this
  exact lt_irrefl _ this

/-- **`cor:fp-unique`**: the population fixed point `(Q_L, Q_R, χ⁰_L, χ⁰_R)`, and with it the Onsager terms, is unique. -/
theorem PopSol.unique [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (S S' : PopSol Q FL FR PL PR)
    (H : PopHyp Q FL FR PL PR) (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL)
    (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR) :
    S.QL = S'.QL ∧ S.QR = S'.QR ∧ S.tL = S'.tL ∧ S.tR = S'.tR := by
  have h := S.target_unique S' H hg4L hg4R
  have e : ∀ (j : Fin 4) (x y : K), S.target (j, x, y) = S'.target (j, x, y) := fun j x y => congrFun h _
  have hL : S.χL = S'.χL := Matrix.ext fun x y => e 2 x y
  have hR : S.χR = S'.χR := Matrix.ext fun x y => e 3 x y
  refine ⟨Matrix.ext fun x y => e 0 x y, Matrix.ext fun x y => e 1 x y, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [← neg_inj, ← S.χR_eq, ← S'.χR_eq, hR]
  · rw [← neg_inj, ← S.αχL_eq, ← S'.αχL_eq, hL]

end Unique

end FrozenCGMT.Bridge
