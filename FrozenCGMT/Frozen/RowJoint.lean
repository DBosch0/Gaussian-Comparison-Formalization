/-
**Random row inputs: the joint (annealed) statements.** The row inputs `w = (ξ, ς)` and the Gaussian variables `g`
are drawn jointly, with law `(P_L^{⊗n} ⊗ P_R^{⊗p}) ⊗ γ`. A family of models `w ↦ m w` (`IIDFam`) carries
`∇f_w = Σ_r g(w_r, ·)`, shares the linear data and the population fixed point. The bad events are then jointly measurable
(`Frozen.SameLin.continuous_X`, `continuous_HiX`), and their joint probability is at most the probability of the bad
row-input events plus the Gaussian bound of the quenched theorems (`prod_le_of_sections`).
-/
import FrozenCGMT.Frozen.RowMoments
import FrozenCGMT.Frozen.Family

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

/-- **Assembly over a product.** If every section of a measurable `A` over `x ∈ G` has `γ`-measure at most `ε`,
then `(P ⊗ γ)(A) ≤ P(Gᶜ) + ε` (`G` need not be measurable). -/
theorem prod_le_of_sections {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (P : Measure Ω₁)
    [IsProbabilityMeasure P] (γ' : Measure Ω₂) [IsProbabilityMeasure γ'] {A : Set (Ω₁ × Ω₂)}
    (hA : MeasurableSet A) (G : Set Ω₁) {ε : ENNReal} (h : ∀ x ∈ G, γ' (Prod.mk x ⁻¹' A) ≤ ε) :
    (P.prod γ') A ≤ P Gᶜ + ε := by
  rw [Measure.prod_apply hA]
  calc ∫⁻ x, γ' (Prod.mk x ⁻¹' A) ∂P ≤ ∫⁻ x, ((toMeasurable P Gᶜ).indicator 1 x + ε) ∂P :=
        lintegral_mono fun x => by
          by_cases hx : x ∈ G
          · exact le_add_left (h x hx)
          · have : x ∈ toMeasurable P Gᶜ := subset_toMeasurable _ _ hx
            rw [Set.indicator_of_mem this]
            exact le_add_right prob_le_one
    _ = P Gᶜ + ε := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable,
          lintegral_const, measure_univ, mul_one]

open FrozenCGMT.Est (bd vn OpLe Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR]

/-- A family of row-separable models indexed by the row inputs `w = (ξ, ς)`, sharing the linear data and the
order parameters (the population fixed point). -/
structure IIDFam (Q : Consts ι κ) (FL : RowSide ΞL K) (FR : RowSide ΞR K) (Λ : Type*) [Fintype Λ]
    (N : ℕ) where
  m : (ι → ΞL) × (κ → ΞR) → Frozen.Model Sp N
  C : ∀ w, Coords (m w) Λ
  R : ∀ w, RowSep (C w)
  RI : ∀ w, RowInputs (R w) FL FR w.1 w.2
  H : ∀ w, MHyps (C w) Q
  m₀ : Frozen.Model Sp N
  C₀ : Coords m₀ Λ
  lin : Frozen.SameLin m m₀
  hQL : ∀ w, (C w).QL = C₀.QL
  hQR : ∀ w, (C w).QR = C₀.QR
  hχL : ∀ w, (C w).χ0L = C₀.χ0L
  hχR : ∀ w, (C w).χ0R = C₀.χ0R

/-- The row gradients of the inputs `w`. -/
def rowG (FL : RowSide ΞL K) (FR : RowSide ΞR K) (w : (ι → ΞL) × (κ → ΞR)) : ι ⊕ κ → EK → EK :=
  Sum.elim (fun i => FL.g (w.1 i)) (fun j => FR.g (w.2 j))

/-- The row functions of the inputs `w`. -/
def rowF (FL : RowSide ΞL K) (FR : RowSide ΞR K) (w : (ι → ΞL) × (κ → ΞR)) : ι ⊕ κ → EK → ℝ :=
  Sum.elim (fun i => FL.f (w.1 i)) (fun j => FR.f (w.2 j))

namespace IIDFam

variable {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K} (F : IIDFam Q FL FR Λ N)

lemma gr_eq (w : (ι → ΞL) × (κ → ΞR)) : (F.R w).gr = rowG FL FR w :=
  funext fun r => by rcases r with i | j; exacts [(F.RI w).hgL i, (F.RI w).hgR j]

lemma fr_eq (w : (ι → ΞL) × (κ → ΞR)) : (F.R w).fr = rowF FL FR w :=
  funext fun r => by rcases r with i | j; exacts [(F.RI w).hfL i, (F.RI w).hfR j]

lemma continuous_rowG (r : ι ⊕ κ) :
    Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × EK => rowG FL FR p.1 r p.2 := by
  rcases r with i | j <;> simp only [rowG, rowF, Sum.elim_inl, Sum.elim_inr]
  · have h : Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × EK => (p.1.1 i, p.2) := by fun_prop
    exact FL.hcont.comp h
  · have h : Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × EK => (p.1.2 j, p.2) := by fun_prop
    exact FR.hcont.comp h

lemma continuous_drowG (r : ι ⊕ κ) :
    Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × EK => fderiv ℝ (rowG FL FR p.1 r) p.2 := by
  rcases r with i | j <;> simp only [rowG, rowF, Sum.elim_inl, Sum.elim_inr]
  · have h : Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × EK => (p.1.1 i, p.2) := by fun_prop
    exact FL.hdcont.comp h
  · have h : Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × EK => (p.1.2 j, p.2) := by fun_prop
    exact FR.hdcont.comp h

lemma continuous_rowF (r : ι ⊕ κ) :
    Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × EK => rowF FL FR p.1 r p.2 := by
  rcases r with i | j <;> simp only [rowG, rowF, Sum.elim_inl, Sum.elim_inr]
  · have h : Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × EK => (p.1.1 i, p.2) := by fun_prop
    exact FL.hfcont.comp h
  · have h : Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × EK => (p.1.2 j, p.2) := by fun_prop
    exact FR.hfcont.comp h

lemma continuous_gf : Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × Sp => (F.m p.1).gf p.2 := by
  have e : ∀ p : ((ι → ΞL) × (κ → ΞR)) × Sp, (F.m p.1).gf p.2 =
      ∑ r, embL r (rowG FL FR p.1 r (rowL r p.2)) := fun p => by
    rw [(F.R p.1).hgf p.2, F.gr_eq]
  simp_rw [e]
  refine continuous_finsetSum _ fun r _ => (embL r).continuous.comp ?_
  exact (continuous_rowG (FL := FL) (FR := FR) r).comp (continuous_fst.prodMk ((rowL r).continuous.comp continuous_snd))

lemma continuous_dgf :
    Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × Sp => fderiv ℝ (F.m p.1).gf p.2 := by
  have e : ∀ p : ((ι → ΞL) × (κ → ΞR)) × Sp, fderiv ℝ (F.m p.1).gf p.2 =
      ∑ r, embL r ∘L (fderiv ℝ (rowG FL FR p.1 r) (rowL r p.2) ∘L rowL r) := fun p => by
    rw [((F.R p.1).hasFDerivAt_gf p.2).fderiv, F.gr_eq]
  simp_rw [e]
  refine continuous_finsetSum _ fun r _ => continuous_const.clm_comp ?_
  exact ((continuous_drowG (FL := FL) (FR := FR) r).comp (continuous_fst.prodMk
    ((rowL r).continuous.comp continuous_snd))).clm_comp continuous_const

lemma continuous_X : Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × Frozen.Par N => (F.m p.1).X p.2 :=
  F.lin.continuous_X F.continuous_gf

lemma continuous_HiX :
    Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × Frozen.Par N => (F.m p.1).HiX p.2 :=
  F.lin.continuous_HiX F.continuous_gf F.continuous_dgf

end IIDFam

lemma continuous_thS (s : ℝ) : Continuous fun g : Fin (N + 1) → ℝ => θs s g := by
  unfold Frozen.Core.thS Frozen.Core.th; fun_prop

namespace IIDFam

variable {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K} (F : IIDFam Q FL FR Λ N)

local notation "W" => (ι → ΞL) × (κ → ΞR)

lemma continuous_ent (i : Fin 4 × K × K) :
    Continuous fun p : W × Frozen.Par N => ent (F.m p.1) i p.2 := by
  obtain ⟨k, a, b⟩ := i
  have hX : Continuous fun p : W × Frozen.Par N => ofLp ((F.m p.1).X p.2) :=
    (PiLp.continuous_ofLp 2 _).comp F.continuous_X
  have hG : Continuous fun p : W × Frozen.Par N => Gm (ι := ι) (κ := κ) (K := K) (F.m p.1) p.2 :=
    continuous_mat.comp F.continuous_HiX
  have hXe : ∀ x : Ix, Continuous fun p : W × Frozen.Par N => ofLp ((F.m p.1).X p.2) x := fun x =>
    (continuous_apply x).comp hX
  have hGe : ∀ x y : Ix, Continuous fun p : W × Frozen.Par N =>
      Gm (ι := ι) (κ := κ) (K := K) (F.m p.1) p.2 x y := fun x y =>
    (continuous_apply y).comp ((continuous_apply x).comp hG)
  fin_cases k <;> simp only [ent, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, Est.ΓL, Est.ΓR, Est.χL, Est.χR]
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ => (hXe _).mul (hXe _))
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ => (hXe _).mul (hXe _))
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ => hGe _ _)
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ => hGe _ _)

lemma continuous_rowObs (φ : RowFn K) (s : ℝ) :
    Continuous fun p : W × (Fin (N + 1) → ℝ) =>
      nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((F.m p.1).X (θs s p.2))) := by
  have h : Continuous fun p : W × (Fin (N + 1) → ℝ) => (F.m p.1).X (θs s p.2) :=
    F.continuous_X.comp (continuous_fst.prodMk ((continuous_thS s).comp continuous_snd))
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (continuous_rowFn φ).comp ((rowL _).continuous.comp h))

lemma continuous_rowObsR (φ : RowFn K) (s : ℝ) :
    Continuous fun p : W × (Fin (N + 1) → ℝ) =>
      pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((F.m p.1).X (θs s p.2))) := by
  have h : Continuous fun p : W × (Fin (N + 1) → ℝ) => (F.m p.1).X (θs s p.2) :=
    F.continuous_X.comp (continuous_fst.prodMk ((continuous_thS s).comp continuous_snd))
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (continuous_rowFn φ).comp ((rowL _).continuous.comp h))

lemma continuous_value (s : ℝ) :
    Continuous fun p : W × (Fin (N + 1) → ℝ) =>
      (F.m p.1).Ω (fsum (F.R p.1)) (θs s p.2) ((F.m p.1).X (θs s p.2)) := by
  have hx : Continuous fun p : W × (Fin (N + 1) → ℝ) => (F.m p.1).X (θs s p.2) :=
    F.continuous_X.comp (continuous_fst.prodMk ((continuous_thS s).comp continuous_snd))
  have hθ : Continuous fun p : W × (Fin (N + 1) → ℝ) => θs s p.2 := (continuous_thS s).comp continuous_snd
  have hf : Continuous fun p : W × (Fin (N + 1) → ℝ) => fsum (F.R p.1) ((F.m p.1).X (θs s p.2)) := by
    simp only [fsum, F.fr_eq]
    exact continuous_finsetSum _ fun r _ => (continuous_rowF (FL := FL) (FR := FR) r).comp
      (continuous_fst.prodMk ((rowL r).continuous.comp hx))
  simp only [Frozen.Core.Ω, F.lin.hM, F.lin.hnv, F.lin.hS0]
  have h1 : Continuous fun p : W × (Fin (N + 1) → ℝ) => (θs s p.2).1 := continuous_fst.comp hθ
  have h2 : Continuous fun p : W × (Fin (N + 1) → ℝ) => (θs s p.2).2.1 :=
    continuous_fst.comp (continuous_snd.comp hθ)
  have h3 : ∀ c, Continuous fun p : W × (Fin (N + 1) → ℝ) => (θs s p.2).2.2 c := fun c =>
    (continuous_apply c).comp (continuous_snd.comp (continuous_snd.comp hθ))
  refine ((continuous_finsetSum _ fun c _ => (h1.mul (h3 c)).mul
    ((((F.m₀.M c).continuous.comp hx).inner hx).div_const _)).add
    (continuous_finsetSum _ fun c _ => (h2.mul (h3 c)).mul (continuous_const.inner hx))).add hf |>.add ?_
  exact (h2.pow 2).mul (((F.m₀.S0.continuous.comp hx).inner hx).div_const _)

/-! Constants depend on the model only through `μ` and the order parameters. -/

lemma tgt_eq (w : W) (i : Fin 4 × K × K) : tgt (F.C w) i = tgt F.C₀ i := by
  simp only [tgt, F.hQL w, F.hQR w, F.hχL w, F.hχR w]

lemma M4c_eq (w : W) (c₀ : ℝ) : M4c (F.C w) c₀ = M4c F.C₀ c₀ := by
  simp only [M4c, F.hQL w, F.hQR w, F.lin.hμ w]

lemma KΦ_eq (w : W) : KΦ (F.C w) Q = KΦ F.C₀ Q := by
  simp only [KΦ, G0, F.hQL w, F.hQR w]

lemma KΨ_eq (w : W) : KΨ (F.C w) Q = KΨ F.C₀ Q := by
  simp only [KΨ, G0, F.hQL w, F.hQR w]

lemma Vc_eq (w : W) (c₀ : ℝ) : Vc (F.C w) Q c₀ = Vc F.C₀ Q c₀ := by
  simp only [Vc, F.KΦ_eq w, F.KΨ_eq w, F.M4c_eq w]

lemma Kbc_eq (w : W) (c₀ : ℝ) : Kbc (F.C w) Q K c₀ = Kbc F.C₀ Q K c₀ := by
  simp only [Kbc, F.Vc_eq w, F.M4c_eq w]

lemma KOE_eq (w : W) (c₀ Eb : ℝ) : KOE (F.C w) Q K c₀ Eb = KOE F.C₀ Q K c₀ Eb := by
  simp only [KOE, F.Vc_eq w, F.M4c_eq w]

lemma popFP [MeasurableSpace ΞL] [MeasurableSpace ΞR] (w : W) {PL : Measure ΞL} {PR : Measure ΞR}
    (fp : PopFP F.C₀ Q FL FR PL PR) : PopFP (F.C w) Q FL FR PL PR where
  hQL a b := by rw [F.hQR w, F.hQL w]; exact fp.hQL a b
  hQR a b := by rw [F.hQL w, F.hQR w]; exact fp.hQR a b
  hχL a b := by rw [F.hQR w, F.hχL w]; exact fp.hχL a b
  hχR a b := by rw [F.hQL w, F.hχR w]; exact fp.hχR a b

lemma KV_eq (w : W) (M : ℝ) : KV (F.C w) Q M = KV F.C₀ Q M := by
  simp only [KV, G0, F.hQL w, F.hQR w]

lemma M4_eq (w : W) (c₀ : ℝ) :
    Frozen.Model.M4 (F.m w).μ c₀ (trace (F.C w).QR + trace (F.C w).QL) =
      Frozen.Model.M4 F.m₀.μ c₀ (trace F.C₀.QR + trace F.C₀.QL) := by
  rw [F.lin.hμ w, F.hQR w, F.hQL w]

lemma CvE_eq (w : W) (c₀ Eb : ℝ) : CvE (F.C w) Q K c₀ Eb = CvE F.C₀ Q K c₀ Eb := by
  simp only [CvE, F.KΦ_eq w, F.KΨ_eq w, F.M4_eq w]

lemma cstar_eq (w : W) : cstar (F.C w) = cstar F.C₀ := by
  simp only [cstar, F.hQL w, F.hQR w, F.hχL w, F.hχR w]

lemma v0_eq [MeasurableSpace ΞL] [MeasurableSpace ΞR] (w : W) (PL : Measure ΞL) (PR : Measure ΞR) :
    v0 (F.C w) Q FL FR PL PR = v0 F.C₀ Q FL FR PL PR := by
  simp only [v0, F.hQL w, F.hQR w]

end IIDFam

/-! ### Union bounds for the row-input events -/

lemma prod_bad_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ₁ : Measure α) (μ₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (p : α → Prop) (q : β → Prop) :
    (μ₁.prod μ₂) {w | p w.1 ∧ q w.2}ᶜ ≤ μ₁ {x | ¬ p x} + μ₂ {y | ¬ q y} := by
  calc (μ₁.prod μ₂) {w | p w.1 ∧ q w.2}ᶜ ≤
        (μ₁.prod μ₂) ({x | ¬ p x} ×ˢ Set.univ ∪ Set.univ ×ˢ {y | ¬ q y}) :=
        measure_mono fun w hw => by
          simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or] at hw
          rcases hw with h | h
          · exact Or.inl ⟨h, trivial⟩
          · exact Or.inr ⟨trivial, h⟩
    _ ≤ (μ₁.prod μ₂) ({x | ¬ p x} ×ˢ Set.univ) + (μ₁.prod μ₂) (Set.univ ×ˢ {y | ¬ q y}) :=
        measure_union_le _ _
    _ = _ := by rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]

lemma and_bad_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (p q : α → Prop) :
    μ {x | ¬ (p x ∧ q x)} ≤ μ {x | ¬ p x} + μ {x | ¬ q x} :=
  (measure_mono fun x hx => by
    simp only [Set.mem_setOf_eq, not_and_or] at hx; exact hx).trans (measure_union_le _ _)

/-! ### The joint statements -/

section Joint

variable [MeasurableSpace ΞL] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

variable {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}

local notation "W" => (ι → ΞL) × (κ → ΞR)

lemma goodL_of {F : IIDFam Q FL FR Λ N} {PL : Measure ΞL} {d : ℝ} (w : W)
    (h : GoodL F.C₀ Q FL PL d w.1) : GoodL (F.C w) Q FL PL d w.1 := by
  unfold GoodL; rw [F.hQR w]; exact h

lemma goodR_of {F : IIDFam Q FL FR Λ N} {PR : Measure ΞR} {d : ℝ} (w : W)
    (h : GoodR F.C₀ Q FR PR d w.2) : GoodR (F.C w) Q FR PR d w.2 := by
  unfold GoodR; rw [F.hQL w]; exact h

/-- The probability that the row-input events of the first display fail. -/
lemma bad_first [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {d cL cR : ℝ} (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR) :
    ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR))
      {w : W | (GoodL F.C₀ Q FL PL d w.1 ∧ ∑ i, ‖FL.g (w.1 i) 0‖ ^ 2 < cL ^ 2 * nR) ∧
        (GoodR F.C₀ Q FR PR d w.2 ∧ ∑ j, ‖FR.g (w.2 j) 0‖ ^ 2 < cR ^ 2 * pR)}ᶜ ≤
      (ENNReal.ofReal (∑ a, ∑ b, (variance (YQ FL F.C₀.QR a b) PL + variance (Yχ FL F.C₀.QR a b) PL) /
          d ^ 2) + ENNReal.ofReal ((∫ x, ‖FL.g x 0‖ ^ 2 ∂PL) / cL ^ 2)) +
      (ENNReal.ofReal (∑ a, ∑ b, Q.α * (variance (YQ FR (Q.α • F.C₀.QL) a b) PR +
          variance (Yχ FR (Q.α • F.C₀.QL) a b) PR) / d ^ 2) +
        ENNReal.ofReal ((∫ x, ‖FR.g x 0‖ ^ 2 ∂PR) / cR ^ 2)) := by
  refine (prod_bad_le (Measure.pi fun _ : ι => PL) (Measure.pi fun _ : κ => PR)
    (fun ξ => GoodL F.C₀ Q FL PL d ξ ∧ ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 < cL ^ 2 * nR)
    (fun ς => GoodR F.C₀ Q FR PR d ς ∧ ∑ j, ‖FR.g (ς j) 0‖ ^ 2 < cR ^ 2 * pR)).trans
    (add_le_add ?_ ?_)
  · exact (and_bad_le (Measure.pi fun _ : ι => PL) (fun ξ => GoodL F.C₀ Q FL PL d ξ)
      (fun ξ => ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 < cL ^ 2 * nR)).trans (add_le_add (goodL_prob4 F.C₀ Q FL PL hg4L hd)
      (grad_prob (τ := ι) FL PL hg4L hcL))
  · exact (and_bad_le (Measure.pi fun _ : κ => PR) (fun ς => GoodR F.C₀ Q FR PR d ς)
      (fun ς => ∑ j, ‖FR.g (ς j) 0‖ ^ 2 < cR ^ 2 * pR)).trans (add_le_add (goodR_prob4 F.C₀ Q FR PR hg4R hd)
      (grad_prob (τ := κ) FR PR hg4R hcR))

/-- **`cor:rowlaw` (order parameters), joint over the row inputs and the Gaussian variables.** With
`c₀ = √(c_L² + c_R²/α)`, the joint probability that an order parameter deviates from its population value by
`((1+d)e^K − 1 + t)/√n` is at most the probability of the bad row-input events (`bad_first`) plus `V/t²`. -/
theorem joint_order [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {d cL cR : ℝ} (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR) (i : Fin 4 × K × K) {t : ℝ} (ht : 0 < t) :
    (((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ)
      {p | ((1 + d) * Real.exp (Kbc F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))) - 1 + t) / Q.s ≤
        |ent (F.m p.1) i (θs 1 p.2) - tgt F.C₀ i|} ≤
      ((ENNReal.ofReal (∑ a, ∑ b, (variance (YQ FL F.C₀.QR a b) PL + variance (Yχ FL F.C₀.QR a b) PL) /
          d ^ 2) + ENNReal.ofReal ((∫ x, ‖FL.g x 0‖ ^ 2 ∂PL) / cL ^ 2)) +
      (ENNReal.ofReal (∑ a, ∑ b, Q.α * (variance (YQ FR (Q.α • F.C₀.QL) a b) PR +
          variance (Yχ FR (Q.α • F.C₀.QL) a b) PR) / d ^ 2) +
        ENNReal.ofReal ((∫ x, ‖FR.g x 0‖ ^ 2 ∂PR) / cR ^ 2))) +
      ENNReal.ofReal (Vc F.C₀ Q (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)) / t ^ 2) := by
  have hθ : Continuous fun p : W × (Fin (N + 1) → ℝ) => (p.1, θs 1 p.2) := by
    have h1 : Continuous fun g : Fin (N + 1) → ℝ => θs 1 g := continuous_thS (N := N) 1
    exact continuous_fst.prodMk (h1.comp continuous_snd)
  have hc₀ : 0 ≤ Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α) := Real.sqrt_nonneg _
  have hcont : Continuous fun p : W × (Fin (N + 1) → ℝ) => ent (F.m p.1) i (θs 1 p.2) := by
    have h2 := (F.continuous_ent i).comp hθ
    exact h2
  have hA : MeasurableSet {p : W × (Fin (N + 1) → ℝ) |
      ((1 + d) * Real.exp (Kbc F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))) - 1 + t) / Q.s ≤
        |ent (F.m p.1) i (θs 1 p.2) - tgt F.C₀ i|} :=
    measurableSet_le measurable_const ((hcont.sub continuous_const).abs).measurable
  refine (prod_le_of_sections _ _ hA _ fun w hw => ?_).trans
    (add_le_add (bad_first F PL PR hg4L hg4R hd hcL hcR) le_rfl)
  obtain ⟨⟨hL, hgL⟩, hR, hgR⟩ := hw
  have h := iid_order (F.H w) (F.RI w) (F.popFP w fp) hc₀ (hg0_of (Q := Q) hgL hgR) hd.le
    (goodL_of w hL) (goodR_of w hR) i ht
  rw [F.Kbc_eq, F.tgt_eq, F.Vc_eq] at h
  exact h

/-- The row-input event of the first display. -/
def good0 (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) (d cL cR : ℝ) : Set W :=
  {w | (GoodL F.C₀ Q FL PL d w.1 ∧ ∑ i, ‖FL.g (w.1 i) 0‖ ^ 2 < cL ^ 2 * nR) ∧
    (GoodR F.C₀ Q FR PR d w.2 ∧ ∑ j, ‖FR.g (w.2 j) 0‖ ^ 2 < cR ^ 2 * pR)}

/-- The bound of `bad_first`. -/
noncomputable def err0 (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) (d cL cR : ℝ) :
    ENNReal :=
  (ENNReal.ofReal (∑ a, ∑ b, (variance (YQ FL F.C₀.QR a b) PL + variance (Yχ FL F.C₀.QR a b) PL) /
      d ^ 2) + ENNReal.ofReal ((∫ x, ‖FL.g x 0‖ ^ 2 ∂PL) / cL ^ 2)) +
  (ENNReal.ofReal (∑ a, ∑ b, Q.α * (variance (YQ FR (Q.α • F.C₀.QL) a b) PR +
      variance (Yχ FR (Q.α • F.C₀.QL) a b) PR) / d ^ 2) +
    ENNReal.ofReal ((∫ x, ‖FR.g x 0‖ ^ 2 ∂PR) / cR ^ 2))

lemma add_L_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ₁ : Measure α) (μ₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (G : Set (α × β)) (q : α → Prop) :
    (μ₁.prod μ₂) {w | w ∈ G ∧ q w.1}ᶜ ≤ (μ₁.prod μ₂) Gᶜ + μ₁ {x | ¬ q x} := by
  calc (μ₁.prod μ₂) {w | w ∈ G ∧ q w.1}ᶜ ≤ (μ₁.prod μ₂) (Gᶜ ∪ {x | ¬ q x} ×ˢ Set.univ) :=
        measure_mono fun w hw => by
          simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or] at hw
          rcases hw with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, trivial⟩
    _ ≤ _ := (measure_union_le _ _).trans (by rw [Measure.prod_prod, measure_univ, mul_one])

lemma add_R_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ₁ : Measure α) (μ₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (G : Set (α × β)) (q : β → Prop) :
    (μ₁.prod μ₂) {w | w ∈ G ∧ q w.2}ᶜ ≤ (μ₁.prod μ₂) Gᶜ + μ₂ {x | ¬ q x} := by
  calc (μ₁.prod μ₂) {w | w ∈ G ∧ q w.2}ᶜ ≤ (μ₁.prod μ₂) (Gᶜ ∪ Set.univ ×ˢ {x | ¬ q x}) :=
        measure_mono fun w hw => by
          simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or] at hw
          rcases hw with h | h
          · exact Or.inl h
          · exact Or.inr ⟨trivial, h⟩
    _ ≤ _ := (measure_union_le _ _).trans (by rw [Measure.prod_prod, measure_univ, one_mul])

/-- **`cor:rowlaw` (`L`-rows), joint over the row inputs and the Gaussian variables**, with the population target
`E_ξ Φ̄(ξ) = E φ(ℓ*)`. -/
theorem joint_rowlaw_L [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {d cL cR d' : ℝ} (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR) (hd' : 0 < d')
    (φ : RowFn K) (hF1 : Real.sqrt 2 * φ.h₁ ≤ Q.φ₁) (hF2 : Real.sqrt 2 * φ.h₂ ≤ Q.φ₁)
    (hF3 : φ.h₂ ≤ Q.φ₂) {t : ℝ} (ht : 0 < t) :
    (((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ)
      {p | (KOE F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
          ((1 + d) * Real.exp (Kbc F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)))) + t + d') / Q.s ≤
        |nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2))) -
          ∫ x, Φbar FL F.C₀.QR φ x ∂PL|} ≤
      (err0 F PL PR d cL cR + ENNReal.ofReal (variance (Φbar FL F.C₀.QR φ) PL / d' ^ 2)) +
      ENNReal.ofReal (KΦ F.C₀ Q * M4c F.C₀ (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)) / t ^ 2) := by
  have hc₀ : 0 ≤ Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α) := Real.sqrt_nonneg _
  have hcont := F.continuous_rowObs φ 1
  have hA : MeasurableSet {p : W × (Fin (N + 1) → ℝ) | (KOE F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
      ((1 + d) * Real.exp (Kbc F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)))) + t + d') / Q.s ≤
        |nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2))) - ∫ x, Φbar FL F.C₀.QR φ x ∂PL|} :=
    measurableSet_le measurable_const ((hcont.sub continuous_const).abs).measurable
  set qφ : (ι → ΞL) → Prop := fun ξ =>
    |nR⁻¹ * ∑ i, Φbar FL F.C₀.QR φ (ξ i) - ∫ x, Φbar FL F.C₀.QR φ x ∂PL| ≤ d' * Q.s⁻¹
  refine (prod_le_of_sections _ _ hA {w | w ∈ good0 F PL PR d cL cR ∧ qφ w.1} fun w hw => ?_).trans
    (add_le_add ((add_L_le _ _ _ qφ).trans (add_le_add (bad_first F PL PR hg4L hg4R hd hcL hcR)
      (avg_prob_L Q PL (memLp_Φbar FL _ PL hg4L φ) hd'))) le_rfl)
  obtain ⟨⟨⟨hL, hgL⟩, hR, hgR⟩, hq⟩ := hw
  have hq' : |nR⁻¹ * ∑ i, Φbar FL (F.C w).QR φ (w.1 i) - ∫ x, Φbar FL (F.C w).QR φ x ∂PL| ≤
      d' * Q.s⁻¹ := by rw [F.hQR w]; exact hq
  have h := iid_rowlaw_L (F.H w) (F.RI w) (F.popFP w fp) hc₀ (hg0_of (Q := Q) hgL hgR) hd.le
    (goodL_of w hL) (goodR_of w hR) φ hF1 hF2 hF3 hq' ht
  rw [F.KOE_eq, F.Kbc_eq, F.KΦ_eq, F.M4c_eq, F.hQR w] at h
  exact h

/-- **`cor:rowlaw` (`R`-rows), joint over the row inputs and the Gaussian variables.** -/
theorem joint_rowlaw_R [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {d cL cR d' : ℝ} (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR) (hd' : 0 < d')
    (φ : RowFn K) (hF1 : Real.sqrt 2 * Real.sqrt Q.α * φ.h₁ ≤ Q.φ₁)
    (hF2 : Real.sqrt 2 * Q.α * φ.h₂ ≤ Q.φ₁) (hF3 : Q.α * φ.h₂ ≤ Q.φ₂) {t : ℝ} (ht : 0 < t) :
    (((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ)
      {p | (KOE F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
          ((1 + d) * Real.exp (Kbc F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)))) + t + d') / Q.s ≤
        |pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2))) -
          ∫ x, Φbar FR (Q.α • F.C₀.QL) φ x ∂PR|} ≤
      (err0 F PL PR d cL cR + ENNReal.ofReal (Q.α * variance (Φbar FR (Q.α • F.C₀.QL) φ) PR / d' ^ 2)) +
      ENNReal.ofReal (KΦ F.C₀ Q * M4c F.C₀ (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)) / t ^ 2) := by
  have hc₀ : 0 ≤ Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α) := Real.sqrt_nonneg _
  have hcont := F.continuous_rowObsR φ 1
  have hA : MeasurableSet {p : W × (Fin (N + 1) → ℝ) | (KOE F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
      ((1 + d) * Real.exp (Kbc F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)))) + t + d') / Q.s ≤
        |pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2))) - ∫ x, Φbar FR (Q.α • F.C₀.QL) φ x ∂PR|} :=
    measurableSet_le measurable_const ((hcont.sub continuous_const).abs).measurable
  set qφ : (κ → ΞR) → Prop := fun ς =>
    |pR⁻¹ * ∑ j, Φbar FR (Q.α • F.C₀.QL) φ (ς j) - ∫ x, Φbar FR (Q.α • F.C₀.QL) φ x ∂PR| ≤ d' * Q.s⁻¹
  refine (prod_le_of_sections _ _ hA {w | w ∈ good0 F PL PR d cL cR ∧ qφ w.2} fun w hw => ?_).trans
    (add_le_add ((add_R_le _ _ _ qφ).trans (add_le_add (bad_first F PL PR hg4L hg4R hd hcL hcR)
      (avg_prob_R Q PR (memLp_Φbar FR _ PR hg4R φ) hd'))) le_rfl)
  obtain ⟨⟨⟨hL, hgL⟩, hR, hgR⟩, hq⟩ := hw
  have hq' : |pR⁻¹ * ∑ j, Φbar FR (Q.α • (F.C w).QL) φ (w.2 j) -
      ∫ x, Φbar FR (Q.α • (F.C w).QL) φ x ∂PR| ≤ d' * Q.s⁻¹ := by rw [F.hQL w]; exact hq
  have h := iid_rowlaw_R (F.H w) (F.RI w) (F.popFP w fp) hc₀ (hg0_of (Q := Q) hgL hgR) hd.le
    (goodL_of w hL) (goodR_of w hR) φ hF1 hF2 hF3 hq' ht
  rw [F.KOE_eq, F.Kbc_eq, F.KΦ_eq, F.M4c_eq, F.hQL w] at h
  exact h

/-- **`thm:main` (value fluctuation), joint over the row inputs and the Gaussian variables**, with the population
value `v₀ = E ω̄_L + α⁻¹ E ω̄_R`. Needs a quadratic bound on the row functions `f`. -/
theorem joint_value_fluct [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {cfL cfR : ℝ} (hcfL : 0 ≤ cfL) (hcfR : 0 ≤ cfR) {hfL : ΞL → ℝ} {hfR : ΞR → ℝ}
    (hhfL : MemLp hfL 2 PL) (hhfR : MemLp hfR 2 PR)
    (hfbL : ∀ ξ y, |FL.f ξ y| ≤ cfL * (‖y‖ ^ 2 + hfL ξ))
    (hfbR : ∀ ς y, |FR.f ς y| ≤ cfR * (‖y‖ ^ 2 + hfR ς))
    {d cL cR d' : ℝ} (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR) (hd' : 0 < d') {t : ℝ} (ht : 0 < t) :
    (((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ)
      {p | (CvE F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
          ((1 + d) * Real.exp (Kbc F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)))) / Q.s +
            (1 + Q.α⁻¹) * d' + t) / Q.s ≤
        |(F.m p.1).Ω (fsum (F.R p.1)) (θs 1 p.2) ((F.m p.1).X (θs 1 p.2)) / nR -
          (v0 F.C₀ Q FL FR PL PR + cstar F.C₀)|} ≤
      ((err0 F PL PR d cL cR + ENNReal.ofReal (variance (ωL FL F.C₀.QR) PL / d' ^ 2)) +
        ENNReal.ofReal (Q.α * variance (ωL FR (Q.α • F.C₀.QL)) PR / d' ^ 2)) +
      ENNReal.ofReal (KV F.C₀ Q (Frozen.Model.M4 F.m₀.μ (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
        (trace F.C₀.QR + trace F.C₀.QL)) / t ^ 2) := by
  have hc₀ : 0 ≤ Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α) := Real.sqrt_nonneg _
  have hcont := F.continuous_value 1
  have hA : MeasurableSet {p : W × (Fin (N + 1) → ℝ) | (CvE F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
          ((1 + d) * Real.exp (Kbc F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)))) / Q.s +
            (1 + Q.α⁻¹) * d' + t) / Q.s ≤
        |(F.m p.1).Ω (fsum (F.R p.1)) (θs 1 p.2) ((F.m p.1).X (θs 1 p.2)) / nR -
          (v0 F.C₀ Q FL FR PL PR + cstar F.C₀)|} :=
    measurableSet_le measurable_const (((hcont.div_const _).sub continuous_const).abs).measurable
  set qL : (ι → ΞL) → Prop := fun ξ =>
    |nR⁻¹ * ∑ i, ωL FL F.C₀.QR (ξ i) - ∫ x, ωL FL F.C₀.QR x ∂PL| ≤ d' * Q.s⁻¹
  set qR : (κ → ΞR) → Prop := fun ς =>
    |pR⁻¹ * ∑ j, ωL FR (Q.α • F.C₀.QL) (ς j) - ∫ x, ωL FR (Q.α • F.C₀.QL) x ∂PR| ≤ d' * Q.s⁻¹
  refine (prod_le_of_sections _ _ hA {w | w ∈ {w | w ∈ good0 F PL PR d cL cR ∧ qL w.1} ∧ qR w.2}
    fun w hw => ?_).trans (add_le_add ((add_R_le _ _ _ qR).trans (add_le_add
      ((add_L_le _ _ _ qL).trans (add_le_add (bad_first F PL PR hg4L hg4R hd hcL hcR)
        (avg_prob_L Q PL (memLp_ωL FL _ PL hg4L hcfL hhfL hfbL) hd')))
      (avg_prob_R Q PR (memLp_ωL FR _ PR hg4R hcfR hhfR hfbR) hd'))) le_rfl)
  obtain ⟨⟨⟨⟨hL, hgL⟩, hR, hgR⟩, hqL⟩, hqR⟩ := hw
  have hqL' : |nR⁻¹ * ∑ i, ωL FL (F.C w).QR (w.1 i) - ∫ x, ωL FL (F.C w).QR x ∂PL| ≤ d' * Q.s⁻¹ := by
    rw [F.hQR w]; exact hqL
  have hqR' : |pR⁻¹ * ∑ j, ωL FR (Q.α • (F.C w).QL) (w.2 j) - ∫ x, ωL FR (Q.α • (F.C w).QL) x ∂PR| ≤
      d' * Q.s⁻¹ := by rw [F.hQL w]; exact hqR
  have h := iid_value_fluct (F.H w) (F.RI w) (F.popFP w fp) hc₀ (hg0_of (Q := Q) hgL hgR) hd.le
    (goodL_of w hL) (goodR_of w hR) hqL' hqR' ht
  rw [F.CvE_eq, F.Kbc_eq, F.v0_eq, F.cstar_eq, F.KV_eq, F.M4_eq] at h
  exact h

end Joint

end FrozenCGMT.Bridge
