/-
**One probability space for all Galerkin dimensions.** The frozen model at Galerkin dimension `K` uses its own Gaussian
space `ℝ^{NC+1}` (the entries of `X` and the sources). At `s = 1` the saddle point only depends on the row inputs and
on the entries of `X`, so it is a function on the common space `Ωc = ℝ^ι × ℝ^{ι×κ}` of labels and Gaussian matrices.

* `mp_comp`: forgetting coordinates preserves products of Gaussian laws; `mp_T`: `T(w, g) = (ξ, G)` is measure preserving.
* `X_block`: the saddle at `s = 1` only depends on the `X`-coordinates; `transfer`: events transfer to `Ωc`.
* `crit_model`: the saddle at `s = 1` solves the row equations with `X_ij = G_ij/√p`.
* `opB_tendsto`: `‖X‖ ≤ √α + 2` with probability `→ 1` on `Ωc`.
-/
import FrozenCGMT.BEN.Full
import FrozenCGMT.BEN.GradFlow
import FrozenCGMT.Gaussian.OpNorm

open MeasureTheory RealInnerProductSpace Filter Topology ProbabilityTheory FrozenCGMT.Bridge FrozenCGMT.Gauss

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.BENRow

/-! ### Forgetting coordinates -/

/-- Forgetting coordinates preserves the standard Gaussian law. -/
theorem mp_comp {D : ℕ} {τ : Type*} [Fintype τ] {e : τ → Fin D} (he : Function.Injective e) :
    MeasurePreserving (fun (g : Fin D → ℝ) (t : τ) => g (e t)) (gaussPi D)
      (Measure.pi fun _ : τ => gaussianReal 0 1) := by
  refine ⟨measurable_pi_iff.2 fun t => measurable_pi_apply (e t), ?_⟩
  have h0 : iIndepFun (fun (c : Fin D) (g : Fin D → ℝ) => g c) (gaussPi D) :=
    iIndepFun_pi (μ := fun _ : Fin D => gaussianReal 0 1) (X := fun _ x => x) fun _ => aemeasurable_id
  have h1 : iIndepFun (fun (t : τ) (g : Fin D → ℝ) => g (e t)) (gaussPi D) := h0.precomp he
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun t => (measurable_pi_apply (e t)).aemeasurable).1 h1
  rw [h2]
  congr 1
  funext t
  exact (measurePreserving_eval (fun _ : Fin D => gaussianReal 0 1) (e t)).map_eq

variable (ι κ : Type*) [Fintype ι] [Fintype κ]

/-- Labels in a space `Y` and Gaussian matrix. -/
abbrev ΩcY (Y : Type*) := (ι → Y) × (ι × κ → ℝ)

/-- Real labels and Gaussian matrix. -/
abbrev Ωc := ΩcY ι κ ℝ

/-- Their law. -/
noncomputable abbrev Pc {Y : Type*} [MeasurableSpace Y] (PL : Measure Y) : Measure (ΩcY ι κ Y) :=
  (Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : ι × κ => gaussianReal 0 1)

variable {ι κ} {Y : Type*}

/-- `X = G/√p`. -/
noncomputable def Xm (ω : ΩcY ι κ Y) (i : ι) (j : κ) : ℝ := (Real.sqrt (Fintype.card κ))⁻¹ * ω.2 (i, j)

section Space

variable {K : Type*} [Fintype K] [DecidableEq K] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

/-- The labels and the matrix of a point of the Gaussian space of the model. -/
noncomputable def Tm (ω : ((ι → Y) × (κ → Unit)) × (Fin (NC ι κ K + 1) → ℝ)) : ΩcY ι κ Y :=
  (ω.1.1, fun ij => ω.2 (eC.symm (Sum.inl ij)))

/-- A section of `Tm`: the source coordinates are `0`. -/
noncomputable def Sm (ω : ΩcY ι κ Y) : ((ι → Y) × (κ → Unit)) × (Fin (NC ι κ K + 1) → ℝ) :=
  ((ω.1, fun _ => ()), fun c => Sum.elim ω.2 (fun _ => 0) (eC c))

lemma continuous_Sm : Continuous (Sm (ι := ι) (κ := κ) (K := K) (Y := Y)) := by
  refine (continuous_fst.prodMk continuous_const).prodMk (continuous_pi fun c => ?_)
  rcases h : (eC (ι := ι) (κ := κ) (K := K) c) with ij | l
  · simp only [Sum.elim_inl]; exact (continuous_apply ij).comp continuous_snd
  · simp only [Sum.elim_inr]; exact continuous_const

theorem mp_T (PL : Measure Y) [IsProbabilityMeasure PL] :
    MeasurePreserving (Tm (ι := ι) (κ := κ) (K := K) (Y := Y))
      (((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => Measure.dirac ())).prod
        (gaussPi (NC ι κ K + 1))) (Pc ι κ PL) := by
  have h1 : MeasurePreserving (Prod.fst : (ι → Y) × (κ → Unit) → (ι → Y))
      ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => Measure.dirac ()))
      (Measure.pi fun _ : ι => PL) := measurePreserving_fst
  have h2 := mp_comp (e := fun ij : ι × κ => (eC (ι := ι) (κ := κ) (K := K)).symm (Sum.inl ij))
    (fun a b h => Sum.inl_injective ((eC (ι := ι) (κ := κ) (K := K)).symm.injective h))
  exact h1.prod h2

/-- **Transfer of events**: for a continuous `Z` that only depends on the labels and the matrix. -/
theorem transfer (PL : Measure Y) [IsProbabilityMeasure PL]
    {Z : ((ι → Y) × (κ → Unit)) × (Fin (NC ι κ K + 1) → ℝ) → ℝ} (hZ : Continuous Z)
    (hinv : ∀ ω, Z (Sm (Tm ω)) = Z ω) (c t : ℝ) :
    Pc ι κ PL {ω | t ≤ |Z (Sm ω) - c|} =
      (((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => Measure.dirac ())).prod
        (gaussPi (NC ι κ K + 1))) {ω | t ≤ |Z ω - c|} := by
  have hm : MeasurableSet {ω : ΩcY ι κ Y | t ≤ |Z (Sm ω) - c|} :=
    (isClosed_le continuous_const ((hZ.comp continuous_Sm).sub continuous_const).abs).measurableSet
  rw [← (mp_T (K := K) PL).measure_preimage hm.nullMeasurableSet]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hinv]

end Space

/-! ### The saddle at `s = 1` -/

lemma th1 {N : ℕ} (g : Fin (N + 1) → ℝ) : Frozen.Core.thS 1 g = (1, 0, g) := by
  simp [Frozen.Core.thS, Frozen.Core.th]

/-- **The saddle at `s = 1` only depends on the coordinates with a coupling.** -/
lemma X_block {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {N : ℕ}
    (m : Frozen.Model E N) (g g' : Fin (N + 1) → ℝ) (h : ∀ c, m.M c = 0 ∨ g c = g' c) :
    m.X (Frozen.Core.thS 1 g) = m.X (Frozen.Core.thS 1 g') := by
  have hG : ∀ x, m.gradΩ (Frozen.Core.thS 1 g) x = m.gradΩ (Frozen.Core.thS 1 g') x := fun x => by
    simp only [Frozen.Data.gradΩ, th1]
    congr 3
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases h c with h | h
    · simp [h]
    · rw [h]
    · simp
  have e : ∀ x, m.Gmap (Frozen.Core.thS 1 g, x) = m.Gmap (Frozen.Core.thS 1 g', x) := fun x => by
    show m.J (m.gradΩ _ x) = m.J (m.gradΩ _ x)
    rw [hG]
  refine (saddle_existsUnique m.hμ (m.contDiff_Gmap.differentiable (by norm_num)) m.Gmap_pos
    (Frozen.Core.thS 1 g)).unique ⟨m.Gmap_X _, (m.X_spec _).2⟩ ⟨(e _).trans (m.Gmap_X _), ?_⟩
  rw [e]; exact (m.X_spec _).2

section Model

variable [DecidableEq ι] [DecidableEq κ] {Kg : ℕ}

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

variable [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  {Q : Est.Consts ι κ} {FL : RowSide Y (Fin Kg ⊕ Fin Kg)} {FR : RowSide Unit (Fin Kg ⊕ Fin Kg)}
  {PL : Measure Y} {PR : Measure Unit} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)

/-- The saddle of the model at `s = 1`. -/
noncomputable def sad (ω : ((ι → Y) × (κ → Unit)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ)) :
    EuclideanSpace ℝ ((ι ⊕ κ) × (Fin Kg ⊕ Fin Kg)) :=
  (S.mdl H ω.1.1 ω.1.2).X (Frozen.Core.thS 1 ω.2)

lemma sad_inv (ω : ((ι → Y) × (κ → Unit)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ)) :
    sad S H (Sm (Tm ω)) = sad S H ω := by
  have e1 : (Sm (Tm ω)).1 = ω.1 := Prod.ext rfl (funext fun _ => rfl)
  unfold sad
  rw [e1]
  refine X_block (S.mdl H ω.1.1 ω.1.2) _ _ fun c => ?_
  rcases h : (eC (ι := ι) (κ := κ) (K := Fin Kg ⊕ Fin Kg) c) with ij | l
  · right
    have : eC.symm (Sum.inl ij) = c := by rw [← h, Equiv.symm_apply_apply]
    simp only [Sm, Tm, h, Sum.elim_inl, this]
  · left
    show RowData.Mc c = 0
    simp [RowData.Mc, h]

/-- **The saddle at `s = 1` solves the row equations of the Galerkin problem.** -/
theorem crit_model (ω : ((ι → Y) × (κ → Unit)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ)) :
    Crit (Xm (Tm ω)) (fun i => FL.g (ω.1.1 i)) (FR.g ()) (fun i => rowL (Sum.inl i) (sad S H ω))
      (fun j => rowL (Sum.inr j) (sad S H ω)) := by
  set z := sad S H ω
  have h := ((S.mdl H ω.1.1 ω.1.2).X_spec (Frozen.Core.thS 1 ω.2)).1
  have h' : (∑ c, ω.2 c • RowData.Mc c z) + (H.rowData ω.1.1 ω.1.2).gf z = 0 := by
    have : (S.mdl H ω.1.1 ω.1.2).gradΩ (Frozen.Core.thS 1 ω.2) z =
        (∑ c, ω.2 c • RowData.Mc c z) + (H.rowData ω.1.1 ω.1.2).gf z := by
      simp only [Frozen.Data.gradΩ, th1]
      simp only [one_mul, zero_mul, zero_smul, Finset.sum_const_zero, add_zero]
      norm_num
      rfl
    rw [← this]; exact h
  have hsum : ∑ c, ω.2 c • RowData.Mc c z =
      ∑ ij : ι × κ, (Xm (Tm ω) ij.1 ij.2) • clm (Est.Emat (K := Fin Kg ⊕ Fin Kg) ij.1 ij.2) z := by
    rw [← (eC (ι := ι) (κ := κ) (K := Fin Kg ⊕ Fin Kg)).symm.sum_comp, Fintype.sum_sum_type]
    have z2 : ∀ l, ω.2 (eC.symm (Sum.inr l)) • RowData.Mc (eC.symm (Sum.inr l)) z = 0 := fun l => by
      simp [RowData.Mc]
    rw [Finset.sum_eq_zero fun l _ => z2 l, add_zero]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp only [RowData.Mc, Equiv.apply_symm_apply, Sum.elim_inl, RowData.clm_smul',
      ContinuousLinearMap.smul_apply, smul_smul, Xm, Tm]
    congr 1
    ring
  rw [hsum] at h'
  constructor
  · intro i
    have hr := congrArg (rowL (Sum.inl i)) h'
    rw [map_add, map_sum, map_zero, RowBase.rowL_gf, Fintype.sum_prod_type] at hr
    simp only [map_smul, rowL_clm_E] at hr
    rw [Finset.sum_eq_single i (fun i' _ hi => by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (by simpa using Ne.symm hi), if_neg Sum.inl_ne_inr, smul_zero]) (by simp)] at hr
    simp at hr
    exact hr
  · intro j
    have hr := congrArg (rowL (Sum.inr j)) h'
    rw [map_add, map_sum, map_zero, RowBase.rowL_gf, Fintype.sum_prod_type] at hr
    simp only [map_smul, rowL_clm_E] at hr
    have e : ∀ i : ι, (∑ j' : κ, Xm (Tm ω) i j' • (if (Sum.inr j : ι ⊕ κ) = Sum.inl i then rowL (Sum.inr j') z
        else if (Sum.inr j : ι ⊕ κ) = Sum.inr j' then rowL (Sum.inl i) z else 0)) =
        Xm (Tm ω) i j • rowL (Sum.inl i) z := fun i => by
      rw [Finset.sum_eq_single j (fun j' _ hj => by
        rw [if_neg Sum.inr_ne_inl, if_neg (by simpa using Ne.symm hj), smul_zero]) (by simp)]
      simp
    simp only [e] at hr
    exact hr

end Model

/-! ### The operator norm -/

/-- A bound on unit vectors gives `OpB`. -/
lemma opB_of_unit {n p : ℕ} (X : Fin n → Fin p → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ v ∈ Sph p, enrm (fun i => ∑ j, X i j * v j) ≤ s) : OpB X s := by
  intro u x
  have hcs : BENP.bil X u x ^ 2 ≤ (∑ i, u i ^ 2) * ∑ i, (∑ j, X i j * x j) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hXx : ∑ i, (∑ j, X i j * x j) ^ 2 ≤ s ^ 2 * ∑ j, x j ^ 2 := by
    have hx0 : 0 ≤ ∑ j, x j ^ 2 := by positivity
    rcases hx0.eq_or_lt with h0 | h0
    · have hz : ∀ j, x j = 0 := fun j => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (x j)).1 h0.symm j (Finset.mem_univ j)
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      simp [hz]
    · set r := enrm x
      have hr : 0 < r := Real.sqrt_pos.2 h0
      have hr2 : r ^ 2 = ∑ j, x j ^ 2 := Real.sq_sqrt hx0
      have hv : (fun j => r⁻¹ * x j) ∈ Sph p := by
        show enrm _ = 1
        have : ∑ j, (r⁻¹ * x j) ^ 2 = 1 := by
          simp_rw [mul_pow]
          rw [← Finset.mul_sum, ← hr2, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
        rw [enrm, this, Real.sqrt_one]
      have h1 := h _ hv
      have e : ∑ i, (∑ j, X i j * (r⁻¹ * x j)) ^ 2 = (r ^ 2)⁻¹ * ∑ i, (∑ j, X i j * x j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : ∑ j, X i j * (r⁻¹ * x j) = r⁻¹ * ∑ j, X i j * x j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [this, mul_pow, inv_pow]
      have h2 : ∑ i, (∑ j, X i j * (r⁻¹ * x j)) ^ 2 ≤ s ^ 2 := by
        have := pow_le_pow_left₀ (enrm_nonneg _) h1 2
        rwa [enrm, Real.sq_sqrt (by positivity)] at this
      rw [e, inv_mul_le_iff₀ (by positivity)] at h2
      rw [← hr2]; linarith
  calc BENP.bil X u x ^ 2 ≤ _ := hcs
    _ ≤ (∑ i, u i ^ 2) * (s ^ 2 * ∑ j, x j ^ 2) := mul_le_mul_of_nonneg_left hXx (by positivity)
    _ = _ := by ring

/-- **`‖X‖ ≤ √α + 2` with probability `→ 1`** along sizes `N n = α M n`, `M n → ∞`. -/
theorem opB_tendsto {α : ℝ} (hα : 0 < α) (N M : ℕ → ℕ) (hNM : ∀ n, (N n : ℝ) = α * M n)
    (hM : Tendsto M atTop atTop) {Y : Type*} [MeasurableSpace Y] (PL : Measure Y) [IsProbabilityMeasure PL] :
    Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real {ω | ¬ OpB (Xm ω) (Real.sqrt α + 2)}) atTop (𝓝 0) := by
  set f : ℕ → ℕ := fun p => ⌊α * p⌋₊
  have hf : ∀ n, f (M n) = N n := fun n => by simp only [f]; rw [← hNM]; exact Nat.floor_natCast _
  have hr : Tendsto (fun p : ℕ => (f p : ℝ) / p) atTop (𝓝 α) :=
    (tendsto_nat_floor_mul_div_atTop hα.le).comp tendsto_natCast_atTop_atTop
  have hop := (opnorm_tail f hα hr one_pos).comp hM
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hop
  simp only [Function.comp]
  rw [hf n]
  set p := M n
  set m := N n
  set bad : Set (Fin m × Fin p → ℝ) :=
    {G | ∃ v ∈ Sph p, (Real.sqrt α + 1 + 1) * √p < enrm (fun i => ∑ j, G (i, j) * v j)}
  have hbad : IsOpen bad := by
    have : bad = ⋃ v ∈ Sph p, {G | (Real.sqrt α + 1 + 1) * √p < enrm (fun i => ∑ j, G (i, j) * v j)} := by
      ext G; simp [bad]
    rw [this]
    refine isOpen_biUnion fun v _ => isOpen_lt continuous_const ?_
    unfold enrm
    fun_prop
  have hinj : Function.Injective fun ij : Fin m × Fin p => iG ij.1 ij.2 := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [iG, Fin.castSucc_inj, Fin.castAdd_inj, EmbeddingLike.apply_eq_iff_eq] at h
    exact h
  have hmp := mp_comp hinj
  have hsub : {ω : ΩcY (Fin m) (Fin p) Y | ¬ OpB (Xm ω) (Real.sqrt α + 2)} ⊆ Set.univ ×ˢ bad := by
    intro ω hω
    refine ⟨Set.mem_univ _, ?_⟩
    by_contra hb
    refine hω (opB_of_unit _ (by positivity) fun v hv => ?_)
    have h1 : enrm (fun i => ∑ j, ω.2 (i, j) * v j) ≤ (Real.sqrt α + 1 + 1) * √p := by
      by_contra hc
      exact hb ⟨v, hv, not_le.1 hc⟩
    have e : (fun i => ∑ j, Xm ω i j * v j) = fun i => (√(p:ℝ))⁻¹ * ∑ j, ω.2 (i, j) * v j := by
      funext i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [Xm, Fintype.card_fin]; ring
    have e2 : enrm (fun i => (√(p:ℝ))⁻¹ * ∑ j, ω.2 (i, j) * v j) =
        (√(p:ℝ))⁻¹ * enrm (fun i => ∑ j, ω.2 (i, j) * v j) := by
      have hi : 0 ≤ (√(p:ℝ))⁻¹ := by positivity
      unfold enrm
      simp_rw [mul_pow]
      rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hi]
    rw [e, e2]
    rcases (Real.sqrt_nonneg (p:ℝ)).eq_or_lt with h0 | h0
    · rw [← h0, inv_zero, zero_mul]; positivity
    · rw [inv_mul_le_iff₀ h0]; linarith
  refine (measureReal_mono hsub).trans (le_of_eq ?_)
  rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← hmp.measure_preimage hbad.measurableSet.nullMeasurableSet]
  rfl

end FrozenCGMT.BENRow
