/-
**Exchangeability of the rows** (the permutation symmetry used in `cor:chaos`).

For a family `F` of row-separable models (`IIDFam`), permuting the rows of `L` by `σ` and of `R` by `τ` commutes with
the saddle point at `s = 1`: if the row inputs are permuted, `w' = (ξ ∘ σ, ς ∘ τ)`, and the Gaussian coordinates of
`X` are permuted, `X'_ij = X_{σi, τj}`, then `x₁(w', X') = P_{σ,τ} x₁(w, X)` (`X_perm`), with
`(P_{σ,τ} z)_r = z_{(σ ⊕ τ) r}`. This is uniqueness of the saddle point plus the equivariance of `∇Ω`. The map
`(w, g) ↦ (w', g')` preserves the law `(P_L^{⊗n} ⊗ P_R^{⊗p}) ⊗ γ` (`mp_permΩ`). Hence the rows `(ℓ_i(x₁))_i`, the
rows `(ρ_j(x₁))_j`, and indeed all rows jointly, are exchangeable (`exch_rows`, `exch_L`, `exch_R`).
-/
import FrozenCGMT.W2.Chaos
import FrozenCGMT.Frozen.Construct

open MeasureTheory Filter Topology Finset Matrix RealInnerProductSpace FrozenCGMT.Gauss

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Frozen.Model

open FrozenCGMT.Frozen.Core FrozenCGMT.Frozen.Data

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {N : ℕ}

/-- **Uniqueness of the saddle point**: any zero of `∇Ω_θ` is `x(θ)`. -/
lemma X_eq_of_gradΩ (m : Model E N) (θ : Par N) {y : E} (h : m.gradΩ θ y = 0) : m.X θ = y := by
  have hd := strongMono_dist_le m.hμ (strongMono_slice (m.contDiff_Gmap.differentiable (by norm_num))
    m.Gmap_pos θ) (m.Gmap_X θ) y
  have h0 : m.Gmap (θ, y) = 0 := by simp [Gmap, h]
  rw [h0, norm_zero, zero_div] at hd
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hd)

end FrozenCGMT.Frozen.Model

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Consts Emat)

/-- Permuting the coordinates of an i.i.d. vector preserves its law. -/
lemma mp_comp_perm {α X : Type*} [Fintype α] [MeasurableSpace X] (P : Measure X) [SigmaFinite P]
    (σ : Equiv.Perm α) :
    MeasurePreserving (fun x : α → X => x ∘ σ) (Measure.pi fun _ => P) (Measure.pi fun _ => P) := by
  convert measurePreserving_arrowCongr' (fun _ : α => P) (fun _ : α => P) σ.symm (MeasurableEquiv.refl X)
    (fun _ => MeasurePreserving.id P) using 1
  ext x i
  simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr']

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "pR" => (Fintype.card κ : ℝ)

/-! ### Row permutations and the `X`-coupling -/

/-- `(P_{σ,τ} z)_r = z_{(σ ⊕ τ) r}`. -/
noncomputable def permSp (σ : Equiv.Perm ι) (τ : Equiv.Perm κ) (z : EuclideanSpace ℝ ((ι ⊕ κ) × K)) :
    EuclideanSpace ℝ ((ι ⊕ κ) × K) :=
  ∑ r, embL r (rowL (Sum.map σ τ r) z)

lemma rowL_permSp (σ : Equiv.Perm ι) (τ : Equiv.Perm κ) (z : Sp) (r : ι ⊕ κ) :
    rowL r (permSp σ τ z) = rowL (Sum.map σ τ r) z := rowL_sum_embL _ r

/-- `𝒳(a) z = p^{-1/2} Σ_ij a_ij E_ij z`. -/
noncomputable def Xop (a : ι × κ → ℝ) (z : EuclideanSpace ℝ ((ι ⊕ κ) × K)) :
    EuclideanSpace ℝ ((ι ⊕ κ) × K) :=
  ∑ ij : ι × κ, a ij • clm ((Real.sqrt pR)⁻¹ • Emat (K := K) ij.1 ij.2) z

lemma rowL_Xop_inl (a : ι × κ → ℝ) (z : Sp) (i : ι) :
    rowL (Sum.inl i) (Xop a z) = (Real.sqrt pR)⁻¹ • ∑ j, a (i, j) • rowL (Sum.inr j) z := by
  unfold Xop
  rw [map_sum]
  simp_rw [map_smul, RowData.clm_smul', ContinuousLinearMap.smul_apply, map_smul, rowL_clm_E]
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  simp only [Sum.inl.injEq, reduceCtorEq, if_false, smul_ite, smul_zero]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [if_true]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]

lemma rowL_Xop_inr (a : ι × κ → ℝ) (z : Sp) (j : κ) :
    rowL (Sum.inr j) (Xop a z) = (Real.sqrt pR)⁻¹ • ∑ i, a (i, j) • rowL (Sum.inl i) z := by
  unfold Xop
  rw [map_sum]
  simp_rw [map_smul, RowData.clm_smul', ContinuousLinearMap.smul_apply, map_smul, rowL_clm_E]
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  simp only [Sum.inr.injEq, reduceCtorEq, if_false, smul_ite, smul_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [if_true]
  rw [smul_comm]

/-- **Equivariance of the `X`-coupling.** -/
lemma rowL_Xop_perm (σ : Equiv.Perm ι) (τ : Equiv.Perm κ) (a : ι × κ → ℝ) (z : Sp) (r : ι ⊕ κ) :
    rowL r (Xop (a ∘ Prod.map σ τ) (permSp σ τ z)) = rowL (Sum.map σ τ r) (Xop a z) := by
  rcases r with i | j
  · simp only [Sum.map_inl, rowL_Xop_inl, rowL_permSp, Function.comp, Prod.map]
    congr 1
    exact Equiv.sum_comp τ (fun j => a (σ i, j) • rowL (Sum.inr j) z)
  · simp only [Sum.map_inr, rowL_Xop_inr, rowL_permSp, Function.comp, Prod.map]
    congr 1
    exact Equiv.sum_comp σ (fun i => a (i, τ j) • rowL (Sum.inl i) z)

/-! ### The family: equivariance of the saddle point -/

section Fam

local notation "θs" => Frozen.Core.thS

variable {N : ℕ} {Λ : Type*} [Fintype Λ] {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR]
  {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K} (F : IIDFam Q FL FR Λ N)

/-- The joint law `(P_L^{⊗n} ⊗ P_R^{⊗p}) ⊗ γ` of the row inputs and the Gaussian variables. -/
noncomputable abbrev PP (ι κ : Type*) [Fintype ι] [Fintype κ] (N : ℕ) {ΞL ΞR : Type*} [MeasurableSpace ΞL]
    [MeasurableSpace ΞR] (PL : Measure ΞL) (PR : Measure ΞR) :
    Measure (((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ)) :=
  ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod (gaussPi (N + 1))

/-- Permuted row inputs `(ξ ∘ σ, ς ∘ τ)`. -/
def permW (σ : Equiv.Perm ι) (τ : Equiv.Perm κ) (w : (ι → ΞL) × (κ → ΞR)) : (ι → ΞL) × (κ → ΞR) :=
  (w.1 ∘ σ, w.2 ∘ τ)

namespace IIDFam

/-- The permutation of the Gaussian coordinates: `(i, j) ↦ (σ i, τ j)` on the `X`-coordinates. -/
noncomputable def permC (σ : Equiv.Perm ι) (τ : Equiv.Perm κ) : Equiv.Perm (Fin (N + 1)) :=
  (F.C₀.e.trans (Equiv.sumCongr (Equiv.prodCongr σ τ) (Equiv.refl Λ))).trans F.C₀.e.symm

/-- The coefficients of `X`: `X_ij = g_{e⁻¹(i,j)}`. -/
def coefX (g : Fin (N + 1) → ℝ) : ι × κ → ℝ := fun ij => g (F.C₀.e.symm (Sum.inl ij))

lemma coefX_perm (σ : Equiv.Perm ι) (τ : Equiv.Perm κ) (g : Fin (N + 1) → ℝ) :
    F.coefX (g ∘ F.permC σ τ) = F.coefX g ∘ Prod.map σ τ := by
  funext ij
  simp [coefX, permC, Prod.map]

/-- `∇Ω` at `s = 1`: `𝒳 x + ∇f(x)`. -/
lemma gradΩ_one (w : (ι → ΞL) × (κ → ΞR)) (g : Fin (N + 1) → ℝ) (x : Sp) :
    (F.m w).gradΩ (θs 1 g) x = Xop (F.coefX g) x + (F.m w).gf x := by
  rw [F.lin.gradΩ_eq]
  simp only [Frozen.Core.thS, Frozen.Core.th, Real.sqrt_one, sub_self, Real.sqrt_zero, one_mul,
    zero_mul, zero_smul, Finset.sum_const_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  congr 1
  rw [← Equiv.sum_comp F.C₀.e.symm, Fintype.sum_sum_type]
  simp [F.C₀.hMX, F.C₀.hMψ, Xop, coefX]

lemma rowG_perm (σ : Equiv.Perm ι) (τ : Equiv.Perm κ) (w : (ι → ΞL) × (κ → ΞR)) (r : ι ⊕ κ) :
    rowG FL FR (permW σ τ w) r = rowG FL FR w (Sum.map σ τ r) := by
  rcases r with i | j <;> rfl

lemma rowL_gf_perm (σ : Equiv.Perm ι) (τ : Equiv.Perm κ) (w : (ι → ΞL) × (κ → ΞR)) (z : Sp) (r : ι ⊕ κ) :
    rowL r ((F.m (permW σ τ w)).gf (permSp σ τ z)) = rowL (Sum.map σ τ r) ((F.m w).gf z) := by
  rw [(F.R _).rowL_gf, (F.R _).rowL_gf, F.gr_eq, F.gr_eq, rowL_permSp, rowG_perm]

/-- **Equivariance of the saddle point**: `x₁(w', X') = P_{σ,τ} x₁(w, X)`. -/
theorem X_perm (σ : Equiv.Perm ι) (τ : Equiv.Perm κ) (w : (ι → ΞL) × (κ → ΞR)) (g : Fin (N + 1) → ℝ) :
    (F.m (permW σ τ w)).X (θs 1 (g ∘ F.permC σ τ)) = permSp σ τ ((F.m w).X (θs 1 g)) := by
  apply Frozen.Model.X_eq_of_gradΩ
  have h0 := ((F.m w).X_spec (θs 1 g)).1
  rw [F.gradΩ_one] at h0 ⊢
  refine eq_of_rows fun r => ?_
  rw [map_add, F.coefX_perm, rowL_Xop_perm, F.rowL_gf_perm, ← map_add, h0, map_zero, map_zero]

/-- The permutation of the sample space. -/
noncomputable def permΩ (σ : Equiv.Perm ι) (τ : Equiv.Perm κ)
    (ω : ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ)) : ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ) :=
  (permW σ τ ω.1, ω.2 ∘ F.permC σ τ)

/-- All rows `r ↦ x₁(w, X)_r`. -/
noncomputable def rowAll (ω : ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ)) : ι ⊕ κ → EK :=
  fun r => rowL r ((F.m ω.1).X (θs 1 ω.2))

lemma rowAll_perm (σ : Equiv.Perm ι) (τ : Equiv.Perm κ) (ω : ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ)) :
    F.rowAll (F.permΩ σ τ ω) = F.rowAll ω ∘ Sum.map σ τ := by
  funext r
  simp only [rowAll, permΩ, X_perm, rowL_permSp, Function.comp]

variable [MeasurableSpace ΞL] [MeasurableSpace ΞR]

lemma mp_permΩ (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (σ : Equiv.Perm ι) (τ : Equiv.Perm κ) :
    MeasurePreserving (F.permΩ σ τ) (PP ι κ N PL PR) (PP ι κ N PL PR) :=
  ((mp_comp_perm PL σ).prod (mp_comp_perm PR τ)).prod (mp_comp_perm _ (F.permC σ τ))

end IIDFam

/-- A measure-preserving `T` with `Y ∘ T = Y(·) ∘ σ` makes `Y` exchangeable under `σ`. -/
lemma map_comp_eq_of_mp {Ω α S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T P P) {Y : Ω → α → S} (hY : Measurable Y) (σ : α → α)
    (hYT : ∀ ω, Y (T ω) = Y ω ∘ σ) : P.map (fun ω => Y ω ∘ σ) = P.map Y := by
  have e : (fun ω => Y ω ∘ σ) = Y ∘ T := funext fun ω => (hYT ω).symm
  rw [e, ← Measure.map_map hY hT.measurable, hT.map_eq]

variable [MeasurableSpace ΞL] [MeasurableSpace ΞR] [BorelSpace ΞL] [BorelSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

namespace IIDFam

lemma measurable_rowAll : Measurable F.rowAll :=
  measurable_pi_iff.2 fun r => ((rowL r).continuous.comp (F.continuous_X.comp
    (continuous_fst.prodMk ((continuous_thS 1).comp continuous_snd)))).measurable

variable (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]


/-- **Exchangeability of all rows jointly**: the law of `(x₁)_{(σ ⊕ τ) r}` is that of `(x₁)_r`. -/
theorem exch_rows (σ : Equiv.Perm ι) (τ : Equiv.Perm κ) :
    (PP ι κ N PL PR).map (fun ω => F.rowAll ω ∘ Sum.map σ τ) = (PP ι κ N PL PR).map F.rowAll :=
  map_comp_eq_of_mp (F.mp_permΩ PL PR σ τ) F.measurable_rowAll _ (F.rowAll_perm σ τ)

/-- **Exchangeability of the rows of `L`.** -/
theorem exch_L : W2.Exch (PP ι κ N PL PR) (fun ω (i : ι) => rowL (Sum.inl i) ((F.m ω.1).X (θs 1 ω.2))) := fun σ =>
  map_comp_eq_of_mp (F.mp_permΩ PL PR σ 1)
    (measurable_pi_iff.2 fun i => (measurable_pi_apply (Sum.inl i)).comp F.measurable_rowAll) σ
    fun ω => funext fun i => congrFun (F.rowAll_perm σ 1 ω) (Sum.inl i)

/-- **Exchangeability of the rows of `R`.** -/
theorem exch_R : W2.Exch (PP ι κ N PL PR) (fun ω (j : κ) => rowL (Sum.inr j) ((F.m ω.1).X (θs 1 ω.2))) := fun τ =>
  map_comp_eq_of_mp (F.mp_permΩ PL PR 1 τ)
    (measurable_pi_iff.2 fun j => (measurable_pi_apply (Sum.inr j)).comp F.measurable_rowAll) τ
    fun ω => funext fun j => congrFun (F.rowAll_perm 1 τ ω) (Sum.inr j)

end IIDFam

end Fam

/-! ### `cor:chaos` along the sequence, unconditionally -/

section SeqChaos

variable {K' : Type*} [Fintype K'] [DecidableEq K'] [Nonempty K']
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [BorelSpace ΞL] [BorelSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K'} {FR : RowSide ΞR K'}
  {ι' κ' Λ : ℕ → Type*} [∀ n, Fintype (ι' n)] [∀ n, Fintype (κ' n)] [∀ n, Fintype (Λ n)]
  [∀ n, DecidableEq (ι' n)] [∀ n, DecidableEq (κ' n)] [∀ n, Nonempty (ι' n)] [∀ n, Nonempty (κ' n)]
  {N : ℕ → ℕ} {Q : ∀ n, Consts (ι' n) (κ' n)}
  {F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)} {PL : Measure ΞL} {PR : Measure ΞR}
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

lemma seq_exch_L (n : ℕ) : W2.Exch (Pn PL PR n) (rowv F n) := (F n).exch_L PL PR

lemma seq_exch_R (n : ℕ) : W2.Exch (Pn PL PR n) (rowvR F n) := (F n).exch_R PL PR

/-- **`cor:chaos` along the sequence, `L`-rows, product test functions** (exchangeability now proved). -/
theorem seq_chaos_prod (S : SeqHyp F PL PR)
    {m : ℕ} (φ : Fin m → EuclideanSpace ℝ K' → ℝ) (hφ : ∀ j, Measurable (φ j)) {M : ℝ}
    (hM : ∀ j x, |φ j x| ≤ M) (hc : ∀ j, ∀ᵐ x ∂(rowLaw FL (F 0).C₀.QR PL), ContinuousAt (φ j) x)
    (e : ∀ n, Fin m → ι' n) (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => ∫ ω, ∏ j, φ j (rowv F n ω (e n j)) ∂(Pn PL PR n)) atTop
      (𝓝 (∏ j, ∫ x, φ j x ∂(rowLaw FL (F 0).C₀.QR PL))) :=
  seq_chaos S seq_exch_L φ hφ hM hc e he

/-- **`cor:chaos` along the sequence, `R`-rows, product test functions.** -/
theorem seq_chaosR_prod (S : SeqHyp F PL PR)
    {m : ℕ} (φ : Fin m → EuclideanSpace ℝ K' → ℝ) (hφ : ∀ j, Measurable (φ j)) {M : ℝ}
    (hM : ∀ j x, |φ j x| ≤ M)
    (hc : ∀ j, ∀ᵐ x ∂(rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR), ContinuousAt (φ j) x)
    (e : ∀ n, Fin m → κ' n) (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => ∫ ω, ∏ j, φ j (rowvR F n ω (e n j)) ∂(Pn PL PR n)) atTop
      (𝓝 (∏ j, ∫ x, φ j x ∂(rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR))) :=
  seq_chaosR S seq_exch_R φ hφ hM hc e he

end SeqChaos

end FrozenCGMT.Bridge
