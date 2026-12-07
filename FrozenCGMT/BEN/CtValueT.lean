/-
**The continuous-time BEN value identity with a linear teacher** (`thm:ben-ct` / `thm:reg` / `rem:ridge-noreg`
with `y = Xθ + ε`).

Extends `BEN/CtValue` to `GalFamT` (`BEN/ContinuousT`, `BEN/CtTeach`):
* `galValT_eq_act`: the model objective at `s = 1` for the teacher-shifted Galerkin problem equals the
  unshifted BEN functional `act` with labels `labT ω = ε + Xθ` evaluated at `(y^L, y^R − θ c_L)` —
  exact cancellation with no extra terms, because `∑_{i,j} X_{ij} ⟪y^L_i, θ_j c_L⟫ + ∑_i f^L(ε_i; y^L_i)
  = ∑_i f^L(ε_i + (Xθ)_i; y^L_i)`.
* `GalFamT.val_tendsto_prob`: for each fixed `K`, `V_K(1; ω) / N n → v₀(K) + c⋆(K)` in probability on `Ωt`.
* **`GalFamT.ct_value`**: **`lim_{K → ∞} (v₀(K) + c⋆(K)) = 0`**.
* **`reg_ct_value_teach`**: continuous-time value identity for `thm:reg` with a linear teacher.
* **`ridge_ct_value_teach`**: continuous-time value identity for ridge regression with a linear teacher.
-/
import FrozenCGMT.BEN.CtValue
import FrozenCGMT.BEN.CtTeach

open MeasureTheory intervalIntegral RealInnerProductSpace Filter Topology ProbabilityTheory Set
  FrozenCGMT.Bridge FrozenCGMT.Gauss FrozenCGMT.BENP

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

/-! ### Teacher-shifted Galerkin model value at `s = 1` -/

section ModelValueT

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {Kg : ℕ}

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

variable {Q : Est.Consts ι κ} {FL : RowSide ℝ (Fin Kg ⊕ Fin Kg)} {FR : RowSide ℝ (Fin Kg ⊕ Fin Kg)}
  {PL PR : Measure ℝ}

/-- The model objective `Ω_1(x_1)` at `s = 1` for a teacher-shifted model. -/
noncomputable def galValT (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (ω : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ)) : ℝ :=
  (S.mdl H ω.1.1 ω.1.2).Ω (fsum (S.rsp H ω.1.1 ω.1.2)) (Frozen.Core.thS 1 ω.2) (sadT S H ω)

lemma galValT_eq (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (ω : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ)) :
    galValT S H ω =
      (∑ i, ∑ j, Xm (TmT ω) i j * ⟪rowL (Sum.inl i) (sadT S H ω), rowL (Sum.inr j) (sadT S H ω)⟫)
      + ∑ i, FL.f (ω.1.1 i) (rowL (Sum.inl i) (sadT S H ω))
      + ∑ j, FR.f (ω.1.2 j) (rowL (Sum.inr j) (sadT S H ω)) := by
  set z := sadT S H ω
  unfold galValT Frozen.Core.Ω
  simp only [th1, one_mul, zero_mul, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
  have hsum : ∑ c, ω.2 c * (⟪(S.mdl H ω.1.1 ω.1.2).M c z, z⟫ / 2) =
      ∑ i, ∑ j, Xm (TmT ω) i j * ⟪rowL (Sum.inl i) z, rowL (Sum.inr j) z⟫ := by
    rw [← (eC (ι := ι) (κ := κ) (K := Fin Kg ⊕ Fin Kg)).symm.sum_comp, Fintype.sum_sum_type]
    have z2 : ∀ l, ω.2 (eC.symm (Sum.inr l)) *
        (⟪(S.mdl H ω.1.1 ω.1.2).M (eC.symm (Sum.inr l)) z, z⟫ / 2) = 0 := fun l => by
      have : (S.mdl H ω.1.1 ω.1.2).M (eC.symm (Sum.inr l)) = 0 := by
        show RowData.Mc (eC.symm (Sum.inr l)) = 0; simp [RowData.Mc]
      simp [this]
    rw [Finset.sum_eq_zero fun l _ => z2 l, add_zero, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hM : (S.mdl H ω.1.1 ω.1.2).M (eC.symm (Sum.inl (i, j))) =
        (Real.sqrt (Fintype.card κ))⁻¹ • clm (Est.Emat (K := Fin Kg ⊕ Fin Kg) i j) := by
      show RowData.Mc (eC.symm (Sum.inl (i, j))) = _
      simp [RowData.Mc, RowData.clm_smul']
    rw [hM, ContinuousLinearMap.smul_apply, real_inner_smul_left, mul_div_assoc,
      inner_clm_Emat_half, Xm, TmT]
    ring
  have hf : fsum (S.rsp H ω.1.1 ω.1.2) z =
      (∑ i, FL.f (ω.1.1 i) (rowL (Sum.inl i) z)) + ∑ j, FR.f (ω.1.2 j) (rowL (Sum.inr j) z) := by
    unfold fsum; rw [Fintype.sum_sum_type]; rfl
  rw [hsum, hf, add_assoc]

lemma galValT_inv (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (ω : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ)) :
    galValT S H (SmT (TT (K := Fin Kg ⊕ Fin Kg) ω)) = galValT S H ω := by
  rw [galValT_eq, galValT_eq, sadT_inv]
  have eT : TmT (K := Fin Kg ⊕ Fin Kg) (SmT (TT (K := Fin Kg ⊕ Fin Kg) ω)) = TmT (K := Fin Kg ⊕ Fin Kg) ω := by
    rw [TmT_eq, TT_SmT]; rfl
  rw [eT]; rfl

lemma continuous_galValT {Kg : ℕ} {Q : Est.Consts ι κ} {FL : RowSide ℝ (Fin Kg ⊕ Fin Kg)}
    {FR : RowSide ℝ (Fin Kg ⊕ Fin Kg)} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR) :
    Continuous (galValT S H) := by
  have h_eq : galValT S H = fun ω =>
      (∑ i, ∑ j, Xm (TmT ω) i j * ⟪rowL (Sum.inl i) (sadT S H ω), rowL (Sum.inr j) (sadT S H ω)⟫) +
      (∑ i, FL.f (ω.1.1 i) (rowL (Sum.inl i) (sadT S H ω))) +
      (∑ j, FR.f (ω.1.2 j) (rowL (Sum.inr j) (sadT S H ω))) := funext (galValT_eq S H)
  rw [h_eq]
  have hc := continuous_sadT S H
  have h1 : Continuous fun ω : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ) =>
      ∑ i, ∑ j, Xm (TmT ω) i j * ⟪rowL (Sum.inl i) (sadT S H ω), rowL (Sum.inr j) (sadT S H ω)⟫ := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hX : Continuous fun ω : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ) => Xm (TmT ω) i j := by
      unfold Xm TmT
      exact continuous_const.mul ((continuous_apply _).comp continuous_snd)
    exact hX.mul (((rowL (Sum.inl i)).continuous.comp hc).inner ((rowL (Sum.inr j)).continuous.comp hc))
  have h2 : Continuous fun ω : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ) =>
      ∑ i, FL.f (ω.1.1 i) (rowL (Sum.inl i) (sadT S H ω)) :=
    continuous_finsetSum _ fun i _ => FL.hfcont.comp
      (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).prodMk ((rowL (Sum.inl i)).continuous.comp hc))
  have h3 : Continuous fun ω : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ) =>
      ∑ j, FR.f (ω.1.2 j) (rowL (Sum.inr j) (sadT S H ω)) :=
    continuous_finsetSum _ fun j _ => FR.hfcont.comp
      (((continuous_apply j).comp (continuous_snd.comp continuous_fst)).prodMk ((rowL (Sum.inr j)).continuous.comp hc))
  exact (h1.add h2).add h3

/-- **Exact identity for the teacher-shifted Galerkin value**: `galValT S H (SmT ω)` equals the unshifted
BEN functional `act` with labels `labT ω = ε + Xθ` evaluated at `(y^L, y^R − θ c_L)`. -/
theorem galValT_eq_act {ψ r : ℝ → ℝ} {T : ℝ} (hψ : Continuous ψ) (hr : Continuous r) (hT : 0 < T)
    (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hfL : FL.f = fL ψ T)
    (hfR : ∀ θ y, FR.f θ y = (∫ t in (0:ℝ)..T, (r (wpath T (Ac T (y - θ • cL T)) t)
      - r (-ser T (Rc (y - θ • cL T)) t) + ser T (Rc (y - θ • cL T)) t * ser T (Ac T (y - θ • cL T)) t))
      + wpath T (Ac T (y - θ • cL T)) T ^ 2 / 2)
    (ω : Ωt ι κ) :
    let yL : ι → EB := fun i => rowL (Sum.inl i) (sadT S H (SmT ω))
    let yR : κ → EB := fun j => rowL (Sum.inr j) (sadT S H (SmT ω)) - ω.1.2 j • cL T
    galValT S H (SmT ω) = act (Xm (prC ω)) (fun i v => ψ v + labT ω i * v) r T (cpath T yL yR) := by
  intro yL yR
  set yRs : κ → EB := fun j => rowL (Sum.inr j) (sadT S H (SmT ω))
  set zK := cpath T yL yR
  have h1 := galValT_eq S H (SmT ω)
  have eTm : TmT (K := Ib) (SmT ω) = prC ω := by rw [TmT_eq, TT_SmT]
  rw [eTm] at h1
  -- Split `yRs j = yR j + ω.1.2 j • cL T` in the bilinear coupling
  have hsplit : (∑ i, ∑ j, Xm (prC ω) i j * ⟪yL i, yRs j⟫) + ∑ i, FL.f (ω.1.1 i) (yL i) =
      (∑ i, ∑ j, Xm (prC ω) i j * ⟪yL i, yR j⟫) + ∑ i, fL ψ T (labT ω i) (yL i) := by
    have he : ∀ i, (∑ j, Xm (prC ω) i j * ⟪yL i, yRs j⟫) + FL.f (ω.1.1 i) (yL i) =
        (∑ j, Xm (prC ω) i j * ⟪yL i, yR j⟫) + fL ψ T (labT ω i) (yL i) := fun i => by
      have hsub : ∀ j, ⟪yL i, yRs j⟫ = ⟪yL i, yR j⟫ + ω.1.2 j * ⟪cL T, yL i⟫ := fun j => by
        have : yRs j = yR j + ω.1.2 j • cL T := by simp only [yRs, yR, sub_add_cancel]
        rw [this, inner_add_right, real_inner_smul_right, real_inner_comm (yL i) (cL T)]
      simp_rw [hsub, mul_add, Finset.sum_add_distrib]
      have hfac : ∑ j, Xm (prC ω) i j * (ω.1.2 j * ⟪cL T, yL i⟫) =
          (∑ j, Xm (prC ω) i j * ω.1.2 j) * ⟪cL T, yL i⟫ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hfac, hfL]
      unfold fL labT
      ring
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => he i
  change galValT S H (SmT ω) = (∑ i, ∑ j, Xm (prC ω) i j * ⟪yL i, yRs j⟫) +
      (∑ i, FL.f (ω.1.1 i) (yL i)) + ∑ j, FR.f (ω.1.2 j) (yRs j) at h1
  rw [hsplit] at h1
  have h2 := coupling_eq hT (Xm (prC ω)) yL yR
  have h3 : ∀ i, fL ψ T (labT ω i) (yL i) =
      ∫ t in (0:ℝ)..T, (ψ (zK.v2 i t) + labT ω i * zK.v2 i t - (ψ (zK.v1 i t) + labT ω i * zK.v1 i t)) := fun i => by
    rw [fL_eq hψ hT]
    refine integral_congr fun t _ => ?_
    change ψ (ser T (Rc (yL i)) t) - ψ (ser T (Lc (yL i)) t) -
      labT ω i * (ser T (Lc (yL i)) t - ser T (Rc (yL i)) t) =
      ψ (ser T (Rc (yL i)) t) + labT ω i * ser T (Rc (yL i)) t -
      (ψ (ser T (Lc (yL i)) t) + labT ω i * ser T (Lc (yL i)) t)
    ring
  have h4 : ∀ j, FR.f (ω.1.2 j) (yRs j) =
      (∫ t in (0:ℝ)..T, (r (zK.w j t) - r (-zK.ρ j t) + zK.ρ j t * zK.a j t)) + zK.w j T ^ 2 / 2 := fun j => by
    rw [hfR (ω.1.2 j) (yRs j)]; rfl
  rw [h1, h2,
    show (∑ i, fL ψ T (labT ω i) (yL i)) =
      ∑ i, ∫ t in (0:ℝ)..T, (ψ (zK.v2 i t) + labT ω i * zK.v2 i t - (ψ (zK.v1 i t) + labT ω i * zK.v1 i t))
      from Finset.sum_congr rfl fun i _ => h3 i,
    show (∑ j, FR.f (ω.1.2 j) (yRs j)) =
      ∑ j, ((∫ t in (0:ℝ)..T, (r (zK.w j t) - r (-zK.ρ j t) + zK.ρ j t * zK.a j t)) + zK.w j T ^ 2 / 2)
      from Finset.sum_congr rfl fun j _ => h4 j]
  have cs := fun c : Fin Kg → ℝ => continuous_ser T c
  have cw := fun c : Fin Kg → ℝ => continuous_wpath hT c
  have ic1 : IntervalIntegrable (fun t => BENP.bil (Xm (prC ω)) (fun i => zK.v1 i t) (fun j => zK.w j t) +
      BENP.bil (Xm (prC ω)) (fun i => zK.v2 i t) (fun j => zK.ρ j t)) volume 0 T :=
    ((cont_bil (Xm (prC ω)) (fun i => cs (Lc (yL i))) (fun j => cw (Ac T (yR j)))).add
      (cont_bil (Xm (prC ω)) (fun i => cs (Rc (yL i))) (fun j => cs (Rc (yR j))))).intervalIntegrable _ _
  have ic2 : ∀ i, IntervalIntegrable (fun t => ψ (zK.v2 i t) + labT ω i * zK.v2 i t -
      (ψ (zK.v1 i t) + labT ω i * zK.v1 i t)) volume 0 T := fun i =>
    (((hψ.comp (cs (Rc (yL i)))).add (continuous_const.mul (cs (Rc (yL i))))).sub
      ((hψ.comp (cs (Lc (yL i)))).add (continuous_const.mul (cs (Lc (yL i)))))).intervalIntegrable _ _
  have ic3 : ∀ j, IntervalIntegrable (fun t => r (zK.w j t) - r (-zK.ρ j t) + zK.ρ j t * zK.a j t) volume 0 T :=
    fun j => (((hr.comp (cw (Ac T (yR j)))).sub (hr.comp (cs (Rc (yR j))).neg)).add
      ((cs (Rc (yR j))).mul (cs (Ac T (yR j))))).intervalIntegrable _ _
  have hsum2 : ∑ i, ∫ t in (0:ℝ)..T, (ψ (zK.v2 i t) + labT ω i * zK.v2 i t - (ψ (zK.v1 i t) + labT ω i * zK.v1 i t)) =
      ∫ t in (0:ℝ)..T, ∑ i, (ψ (zK.v2 i t) + labT ω i * zK.v2 i t - (ψ (zK.v1 i t) + labT ω i * zK.v1 i t)) :=
    (intervalIntegral.integral_finsetSum (fun i _ => ic2 i)).symm
  have hsum3 : ∑ j, ∫ t in (0:ℝ)..T, (r (zK.w j t) - r (-zK.ρ j t) + zK.ρ j t * zK.a j t) =
      ∫ t in (0:ℝ)..T, ∑ j, (r (zK.w j t) - r (-zK.ρ j t) + zK.ρ j t * zK.a j t) :=
    (intervalIntegral.integral_finsetSum (fun j _ => ic3 j)).symm
  have ic2s : IntervalIntegrable (fun t => ∑ i, (ψ (zK.v2 i t) + labT ω i * zK.v2 i t -
      (ψ (zK.v1 i t) + labT ω i * zK.v1 i t))) volume 0 T :=
    (continuous_finsetSum _ fun i _ =>
      (((hψ.comp (cs (Rc (yL i)))).add (continuous_const.mul (cs (Rc (yL i))))).sub
        ((hψ.comp (cs (Lc (yL i)))).add (continuous_const.mul (cs (Lc (yL i))))))).intervalIntegrable _ _
  have ic3s : IntervalIntegrable (fun t => ∑ j, (r (zK.w j t) - r (-zK.ρ j t) + zK.ρ j t * zK.a j t)) volume 0 T :=
    (continuous_finsetSum _ fun j _ =>
      (((hr.comp (cw (Ac T (yR j)))).sub (hr.comp (cs (Rc (yR j))).neg)).add
        ((cs (Rc (yR j))).mul (cs (Ac T (yR j)))))).intervalIntegrable _ _
  rw [Finset.sum_add_distrib, hsum2, hsum3, ← add_assoc,
    ← intervalIntegral.integral_add ic1 ic2s,
    ← intervalIntegral.integral_add (ic1.add ic2s) ic3s]
  unfold act
  congr 1
  · refine integral_congr fun t _ => ?_
    simp only [lag, BENP.bil, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  · rw [← Finset.sum_div]; ring

end ModelValueT

/-! ### Fixed-`K` convergence in probability on `Ωt` -/

section FixedKT

/-- For each fixed `K`, `V_K(1; ω) / N n → (D.S K).valLim` in probability on `Ωt`. -/
theorem GalFamT.val_tendsto_prob {ψ r' : ℝ → ℝ} {T α : ℝ} {PL PR : Measure ℝ}
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] {N M : ℕ → ℕ}
    (D : GalFamT ψ r' T α PL PR N M) (hM : Tendsto M atTop atTop) (K : ℕ)
    (hfL : FGrowth (D.FL K) PL) (hfR : FGrowth (D.FR K) PR) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Pt (Fin (N n)) (Fin (M n)) PL PR).real
      {ω | ε ≤ |galValT ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (SmT ω) / N n -
        (D.S K).valLim|}) atTop (𝓝 0) := by
  have hNpos : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  have hMpos : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have : Nonempty (Fin (N 0)) := hNpos 0
  have : Nonempty (Fin (M 0)) := hMpos 0
  let w0 : (Fin (N 0) → ℝ) × (Fin (M 0) → ℝ) := (fun _ => 0, fun _ => 0)
  let F0 := (D.S K).family (D.H K) w0
  set sL : ℝ := ∑ a, ∑ b, (variance (YQ ((D.FL K).withT (D.S K).tL) F0.C₀.QR a b) PL +
      variance (Yχ ((D.FL K).withT (D.S K).tL) F0.C₀.QR a b) PL)
  set sR : ℝ := ∑ a, ∑ b, (D.Q K 0).α * (variance (YQ ((D.FR K).withT (D.S K).tR) ((D.Q K 0).α • F0.C₀.QL) a b) PR +
      variance (Yχ ((D.FR K).withT (D.S K).tR) ((D.Q K 0).α • F0.C₀.QL) a b) PR)
  set gL2 : ℝ := ∫ ξ, ‖(D.FL K).g ξ 0‖ ^ 2 ∂PL
  set gR2 : ℝ := ∫ θ, ‖(D.FR K).g θ 0‖ ^ 2 ∂PR
  set vL : ℝ := variance (ωL ((D.FL K).withT (D.S K).tL) F0.C₀.QR) PL
  set vR : ℝ := (D.Q K 0).α * variance (ωL ((D.FR K).withT (D.S K).tR) ((D.Q K 0).α • F0.C₀.QL)) PR
  have hsL : 0 ≤ sL := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (variance_nonneg _ _) (variance_nonneg _ _)
  have hsR : 0 ≤ sR := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (D.Q K 0).hα.le (add_nonneg (variance_nonneg _ _) (variance_nonneg _ _))
  have hgL2 : 0 ≤ gL2 := integral_nonneg fun _ => sq_nonneg _
  have hgR2 : 0 ≤ gR2 := integral_nonneg fun _ => sq_nonneg _
  have hvL : 0 ≤ vL := variance_nonneg _ _
  have hvR : 0 ≤ vR := mul_nonneg (D.Q K 0).hα.le (variance_nonneg _ _)
  rw [Metric.tendsto_atTop]
  intro η hη
  let d : ℝ := Real.sqrt (8 * (sL + sR + 1) / η)
  let cL : ℝ := Real.sqrt (8 * (gL2 + 1) / η)
  let cR : ℝ := Real.sqrt (8 * (gR2 + 1) / η)
  let d' : ℝ := Real.sqrt (8 * (vL + vR + 1) / η)
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hcL : 0 < cL := Real.sqrt_pos.2 (by positivity)
  have hcR : 0 < cR := Real.sqrt_pos.2 (by positivity)
  have hd' : 0 < d' := Real.sqrt_pos.2 (by positivity)
  set kv := KV F0.C₀ (D.Q K 0) (Frozen.Model.M4 F0.m₀.μ (c0of (D.Q K 0) cL cR)
      (Matrix.trace F0.C₀.QR + Matrix.trace F0.C₀.QL))
  have hkv : 0 ≤ kv := by
    have hM4 : 0 ≤ Frozen.Model.M4 F0.m₀.μ (c0of (D.Q K 0) cL cR)
        (Matrix.trace F0.C₀.QR + Matrix.trace F0.C₀.QL) := M4c_nonneg F0.C₀ (Real.sqrt_nonneg _)
    have hG0 : 0 ≤ Bridge.G0 F0.C₀ := by
      rw [G0_eq F0.C₀ (D.Q K 0)]
      unfold Est.fro
      exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (D.Q K 0).hα.le (Real.sqrt_nonneg _))
    exact mul_nonneg (by have := (D.Q K 0).hα; linarith) hM4
  let t : ℝ := Real.sqrt (8 * (kv + 1) / η)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  set Cv0 := CvE F0.C₀ (D.Q K 0) (Fin (K + 1) ⊕ Fin (K + 1)) (c0of (D.Q K 0) cL cR) (Ebof F0 d cL cR)
  set Bnum : ℝ := |Cv0| + (1 + (D.Q K 0).α⁻¹) * d' + t
  have hBnum : 0 < Bnum := by have := (D.Q K 0).hα; positivity
  have hs_tendsto : Tendsto (fun n => (D.Q K n).s) atTop atTop := by
    have h1 : Tendsto (fun n => Real.sqrt (Fintype.card (Fin (N n)) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (D.card_tendsto hM)
    exact h1.congr fun n => rfl
  have hev : ∀ᶠ n in atTop, Bnum / ε ≤ (D.Q K n).s := hs_tendsto.eventually_ge_atTop (Bnum / ε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have : Nonempty (Fin (N n)) := hNpos n
  have : Nonempty (Fin (M n)) := hMpos n
  set Sn := (D.S K).transfer (D.Q K n) (D.same K n)
  set Hn := (D.H K).transfer (D.same K n)
  let wn : (Fin (N n) → ℝ) × (Fin (M n) → ℝ) := (fun _ => 0, fun _ => 0)
  let Fn := Sn.family Hn wn
  have hsc : SameScalars (D.Q K n) (D.Q K 0) := D.same K n
  have hconcl : Concl Fn PL PR := Sn.concl Hn (D.h4L K) (D.h4R K) hfL hfR wn
  have hvfl := hconcl.valueFluct d cL cR d' t hd hcL hcR hd' ht
  have hc0_eq : c0of (D.Q K n) cL cR = c0of (D.Q K 0) cL cR := by simp [c0of, hsc.hα]
  have hKbc_eq : Kbc Fn.C₀ (D.Q K n) (Fin (K + 1) ⊕ Fin (K + 1)) (c0of (D.Q K n) cL cR) =
      Kbc F0.C₀ (D.Q K 0) (Fin (K + 1) ⊕ Fin (K + 1)) (c0of (D.Q K 0) cL cR) := by
    rw [hc0_eq]; exact Kbc_congr Fn.C₀ F0.C₀ hsc rfl rfl hsc.hμ _
  have hEb_eq : Ebof Fn d cL cR = Ebof F0 d cL cR := by simp [Ebof, hKbc_eq]
  have hCv_eq : CvE Fn.C₀ (D.Q K n) (Fin (K + 1) ⊕ Fin (K + 1)) (c0of (D.Q K n) cL cR) (Ebof Fn d cL cR) = Cv0 := by
    rw [hc0_eq, hEb_eq]; exact CvE_congr Fn.C₀ F0.C₀ hsc rfl rfl hsc.hμ _ _
  have hKV_eq : KV Fn.C₀ (D.Q K n) (Frozen.Model.M4 Fn.m₀.μ (c0of (D.Q K n) cL cR)
      (Matrix.trace Fn.C₀.QR + Matrix.trace Fn.C₀.QL)) = kv := by
    have hμm : Fn.m₀.μ = F0.m₀.μ := hsc.hμ
    rw [hc0_eq, hμm]; exact KV_congr Fn.C₀ F0.C₀ hsc rfl rfl _
  have herr0_eq : err0 Fn PL PR d cL cR = err0 F0 PL PR d cL cR :=
    err0_congr Fn F0 PL PR hsc rfl rfl d cL cR
  have hlim_eq : v0 Fn.C₀ (D.Q K n) ((D.FL K).withT Sn.tL) ((D.FR K).withT Sn.tR) PL PR +
      cstar Fn.C₀ = (D.S K).valLim := by
    rw [Sn.valLim_eq Hn wn, (D.S K).valLim_transfer (D.same K n)]
  have hs_ge1 : 1 ≤ (D.Q K n).s := by
    simp only [Est.Consts.s, Fintype.card_fin]
    exact Real.one_le_sqrt.2 (by exact_mod_cast D.N_pos n)
  have hs_pos : 0 < (D.Q K n).s := lt_of_lt_of_le zero_lt_one hs_ge1
  have hthresh : (CvE Fn.C₀ (D.Q K n) (Fin (K + 1) ⊕ Fin (K + 1)) (c0of (D.Q K n) cL cR) (Ebof Fn d cL cR) /
      (D.Q K n).s + (1 + (D.Q K n).α⁻¹) * d' + t) / (D.Q K n).s ≤ ε := by
    rw [hCv_eq, hsc.hα]
    have h1 : Cv0 / (D.Q K n).s ≤ |Cv0| := by
      calc Cv0 / (D.Q K n).s ≤ |Cv0| / (D.Q K n).s := div_le_div_of_nonneg_right (le_abs_self _) hs_pos.le
        _ ≤ |Cv0| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hs_ge1
        _ = |Cv0| := div_one _
    have h2 : (Cv0 / (D.Q K n).s + (1 + (D.Q K 0).α⁻¹) * d' + t) / (D.Q K n).s ≤ Bnum / (D.Q K n).s :=
      div_le_div_of_nonneg_right (by linarith) hs_pos.le
    have h3 : Bnum / (D.Q K n).s ≤ ε := (div_le_iff₀ hs_pos).2 (by
      have := (div_le_iff₀ hε).1 (hN₀ n hn); linarith)
    exact h2.trans h3
  let Z : ((Fin (N n) → ℝ) × (Fin (M n) → ℝ)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => galValT Sn Hn ω / N n
  have hZ : Continuous Z := (continuous_galValT Sn Hn).div_const _
  have htr := transferT PL PR hZ (fun ω => by simp only [Z, galValT_inv]) (D.S K).valLim ε
  rw [measureReal_def, htr]
  have hsub : {ω | ε ≤ |Z ω - (D.S K).valLim|} ⊆
      {p | (CvE Fn.C₀ (D.Q K n) (Fin (K + 1) ⊕ Fin (K + 1)) (c0of (D.Q K n) cL cR) (Ebof Fn d cL cR) /
          (D.Q K n).s + (1 + (D.Q K n).α⁻¹) * d' + t) / (D.Q K n).s ≤
        |(Fn.m p.1).Ω (fsum (Fn.R p.1)) (Frozen.Core.thS 1 p.2) ((Fn.m p.1).X (Frozen.Core.thS 1 p.2)) /
          (Fintype.card (Fin (N n)) : ℝ) -
          (v0 Fn.C₀ (D.Q K n) ((D.FL K).withT Sn.tL) ((D.FR K).withT Sn.tR) PL PR +
            cstar Fn.C₀)|} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    rw [hlim_eq, Fintype.card_fin]
    exact hthresh.trans hp
  have hle : PJ Fn PL PR {ω | ε ≤ |Z ω - (D.S K).valLim|} ≤
      ((err0 F0 PL PR d cL cR + ENNReal.ofReal (vL / d' ^ 2)) +
        ENNReal.ofReal (vR / d' ^ 2)) + ENNReal.ofReal (kv / t ^ 2) := by
    refine (measure_mono hsub).trans (hvfl.trans (le_of_eq ?_))
    rw [herr0_eq, hKV_eq, hsc.hα]; rfl
  have hfin : ((err0 F0 PL PR d cL cR + ENNReal.ofReal (vL / d' ^ 2)) +
      ENNReal.ofReal (vR / d' ^ 2)) + ENNReal.ofReal (kv / t ^ 2) ≠ ⊤ := by
    unfold err0; simp
  have hreal : (PJ Fn PL PR {ω | ε ≤ |Z ω - (D.S K).valLim|}).toReal ≤
      (sL / d ^ 2 + gL2 / cL ^ 2) + (sR / d ^ 2 + gR2 / cR ^ 2) + vL / d' ^ 2 + vR / d' ^ 2 + kv / t ^ 2 := by
    have h1 := ENNReal.toReal_mono hfin hle
    have hsum_d1 : ∑ a, ∑ b, (variance (YQ ((D.FL K).withT (D.S K).tL) F0.C₀.QR a b) PL +
        variance (Yχ ((D.FL K).withT (D.S K).tL) F0.C₀.QR a b) PL) / d ^ 2 = sL / d ^ 2 := by
      simp only [sL, Finset.sum_div]
    have hsum_d2 : ∑ a, ∑ b, (D.Q K 0).α * (variance (YQ ((D.FR K).withT (D.S K).tR) ((D.Q K 0).α • F0.C₀.QL) a b)
        PR + variance (Yχ ((D.FR K).withT (D.S K).tR) ((D.Q K 0).α • F0.C₀.QL) a b) PR) / d ^ 2 = sR / d ^ 2 := by
      simp only [sR, Finset.sum_div]
    unfold err0 at h1
    rw [hsum_d1, hsum_d2] at h1
    change (PJ Fn PL PR {ω | ε ≤ |Z ω - (D.S K).valLim|}).toReal ≤
      (((ENNReal.ofReal (sL / d ^ 2) + ENNReal.ofReal (gL2 / cL ^ 2)) +
        (ENNReal.ofReal (sR / d ^ 2) + ENNReal.ofReal (gR2 / cR ^ 2)) +
        ENNReal.ofReal (vL / d' ^ 2)) +
        ENNReal.ofReal (vR / d' ^ 2) + ENNReal.ofReal (kv / t ^ 2)).toReal at h1
    repeat rw [ENNReal.toReal_add (by simp) (by simp)] at h1
    rw [ENNReal.toReal_ofReal (div_nonneg hsL (sq_nonneg _)),
      ENNReal.toReal_ofReal (div_nonneg hgL2 (sq_nonneg _)),
      ENNReal.toReal_ofReal (div_nonneg hsR (sq_nonneg _)),
      ENNReal.toReal_ofReal (div_nonneg hgR2 (sq_nonneg _)),
      ENNReal.toReal_ofReal (div_nonneg hvL (sq_nonneg _)),
      ENNReal.toReal_ofReal (div_nonneg hvR (sq_nonneg _)),
      ENNReal.toReal_ofReal (div_nonneg hkv (sq_nonneg _))] at h1
    linarith
  have hd2 : d ^ 2 = 8 * (sL + sR + 1) / η := Real.sq_sqrt (by positivity)
  have hcL2 : cL ^ 2 = 8 * (gL2 + 1) / η := Real.sq_sqrt (by positivity)
  have hcR2 : cR ^ 2 = 8 * (gR2 + 1) / η := Real.sq_sqrt (by positivity)
  have hd'2 : d' ^ 2 = 8 * (vL + vR + 1) / η := Real.sq_sqrt (by positivity)
  have ht2 : t ^ 2 = 8 * (kv + 1) / η := Real.sq_sqrt (by positivity)
  have b1 : (sL + sR) / d ^ 2 ≤ η / 8 := by
    rw [hd2, div_le_iff₀ (by positivity)]
    have : η / 8 * (8 * (sL + sR + 1) / η) = sL + sR + 1 := by field_simp [hη.ne']
    linarith
  have b2 : gL2 / cL ^ 2 ≤ η / 8 := by
    rw [hcL2, div_le_iff₀ (by positivity)]
    have : η / 8 * (8 * (gL2 + 1) / η) = gL2 + 1 := by field_simp [hη.ne']
    linarith
  have b3 : gR2 / cR ^ 2 ≤ η / 8 := by
    rw [hcR2, div_le_iff₀ (by positivity)]
    have : η / 8 * (8 * (gR2 + 1) / η) = gR2 + 1 := by field_simp [hη.ne']
    linarith
  have b4 : (vL + vR) / d' ^ 2 ≤ η / 8 := by
    rw [hd'2, div_le_iff₀ (by positivity)]
    have : η / 8 * (8 * (vL + vR + 1) / η) = vL + vR + 1 := by field_simp [hη.ne']
    linarith
  have b5 : kv / t ^ 2 ≤ η / 8 := by
    rw [ht2, div_le_iff₀ (by positivity)]
    have : η / 8 * (8 * (kv + 1) / η) = kv + 1 := by field_simp [hη.ne']
    linarith
  have e_sr : sL / d ^ 2 + sR / d ^ 2 = (sL + sR) / d ^ 2 := (add_div _ _ _).symm
  have e_vr : vL / d' ^ 2 + vR / d' ^ 2 = (vL + vR) / d' ^ 2 := (add_div _ _ _).symm
  show (PJ Fn PL PR {ω | ε ≤ |Z ω - (D.S K).valLim|}).toReal < η
  linarith

end FixedKT

/-! ### Continuous-time value identity with a linear teacher -/

section MainTheoremT

/-- **General continuous-time BEN value theorem with a linear teacher**:
`lim_{K → ∞} (v₀(K) + c⋆(K)) = 0`. -/
theorem GalFamT.ct_value {ψ lp r r' : ℝ → ℝ} {T α A κ' B₃ B₄ μ L : ℝ} {PL PR : Measure ℝ}
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] {N M : ℕ → ℕ}
    (D : GalFamT ψ r' T α PL PR N M) (hM : Tendsto M atTop atTop) (hT : 0 < T)
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (hμ : 0 < μ) (hL : 0 < L)
    (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r')
    (hdr : ∀ u, HasDerivAt r (r' u) u) (hSCr : SC r r' μ)
    (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL) (hθ4 : Integrable (fun θ : ℝ => ‖θ‖ ^ 4) PR)
    (hfL : ∀ K, (D.FL K).f = fL ψ T)
    (hfR : ∀ K θ y, (D.FR K).f θ y = (∫ t in (0:ℝ)..T, (r (wpath T (Ac T (y - θ • cL T)) t)
      - r (-ser T (Rc (y - θ • cL T)) t) + ser T (Rc (y - θ • cL T)) t * ser T (Ac T (y - θ • cL T)) t))
      + wpath T (Ac T (y - θ • cL T)) T ^ 2 / 2)
    (hGL : ∀ K, FGrowth (D.FL K) PL) (hGR : ∀ K, FGrowth (D.FR K) PR) :
    Tendsto (fun K => (D.S K).valLim) atTop (𝓝 0) := by
  have hα := D.α_pos
  set s : ℝ := √α + 2
  have hs : 0 ≤ s := by positivity
  set mε : ℝ := (∫ ξ, ξ ^ 2 ∂PL) + 1
  set mθ : ℝ := (∫ θ, θ ^ 2 ∂PR) + 1
  set m : ℝ := 2 * mε + 2 * s ^ 2 * (mθ / α)
  have hmε : 0 ≤ mε := add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  have hmθ : 0 ≤ mθ := add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  have hm : 0 ≤ m := by positivity
  have hA := H.hA
  set B₀ : ℝ := B0c α m A (lp 0) s (r' 0)
  have hB₀ : 0 ≤ B₀ := by simp only [B₀]; unfold B0c V0c; positivity
  set B₁ : ℝ := B1c α m A (lp 0) s (r' 0) T
  have hB₁ : 0 ≤ B₁ := by simp only [B₁]; unfold B1c B0c V0c; positivity
  set cd : ℝ := T * (T ^ 2 * (A * s ^ 2 + L) ^ 2 + 2 * (A * s) ^ 2 + 1)
  have hcd : 0 ≤ cd := by positivity
  set dK : ℕ → ℝ := fun K => T ^ 2 * (cd * B₀) / ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1))
  have hden : ∀ K : ℕ, ((K : ℝ) + 1) ≤ (2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1) := fun K => by
    push_cast; nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hden0 : ∀ K : ℕ, (0 : ℝ) < (2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1) := fun K =>
    lt_of_lt_of_le (by positivity) (hden K)
  have hdK0 : ∀ K : ℕ, 0 ≤ dK K := fun K => div_nonneg (by positivity) (hden0 K).le
  have hdK : Tendsto dK atTop (𝓝 0) :=
    (tendsto_atTop_mono hden (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_div_atTop _
  set c1 : ℝ := 2 * ((L + s) ^ 2 / μ ^ 2) + 2
  set c2 : ℝ := (L + s) ^ 2 / (2 * μ)
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  set E0 : ℝ := 2 * T * (T ^ 2 * B₀) + 2 * T * B₁
  have hE0 : 0 ≤ E0 := by positivity
  set ET0 : ℝ := T ^ 2 * B₀
  have hET0 : 0 ≤ ET0 := by positivity
  let Bval : ℕ → ℝ := fun K =>
    α⁻¹ * (s * (Real.sqrt (c1 * dK K * (2 * (c1 * dK K) + 2 * E0)) + Real.sqrt (E0 * (c1 * dK K)))
      + 2 * (|iteratedDeriv 1 ψ 0| * Real.sqrt (T * α * (c1 * dK K))
          + L * Real.sqrt (4 * (2 * (c1 * dK K) + 2 * E0) * (c1 * dK K))
          + Real.sqrt (T * (m * α) * (c1 * dK K)))
      + 2 * (|r' 0| * Real.sqrt (T * (c1 * dK K))
          + L * Real.sqrt (4 * (2 * (c1 * dK K) + 2 * E0) * (c1 * dK K)))
      + (|r' 0| * Real.sqrt (T * (c1 * dK K))
          + L * Real.sqrt ((4 * (c1 * dK K) + 6 * E0) * (c1 * dK K)))
      + 1 / 2 * Real.sqrt ((2 * (c2 * dK K) + 8 * ET0) * (c2 * dK K)))
  have hBval_tendsto : Tendsto Bval atTop (𝓝 0) := by
    have h0 : Tendsto (fun K => c1 * dK K) atTop (𝓝 0) := by simpa using hdK.const_mul c1
    have h0' : Tendsto (fun K => c2 * dK K) atTop (𝓝 0) := by simpa using hdK.const_mul c2
    have hsq : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 0) → Tendsto (fun K => Real.sqrt (f K)) atTop (𝓝 0) := fun hf => by
      have h := (Real.continuous_sqrt.tendsto 0).comp hf
      rw [Real.sqrt_zero] at h; exact h
    have t1 : Tendsto (fun K => Real.sqrt (c1 * dK K * (2 * (c1 * dK K) + 2 * E0))) atTop (𝓝 0) :=
      hsq (by simpa using h0.mul ((h0.const_mul 2).add tendsto_const_nhds))
    have t2 : Tendsto (fun K => Real.sqrt (E0 * (c1 * dK K))) atTop (𝓝 0) :=
      hsq (by simpa using h0.const_mul E0)
    have t3 : Tendsto (fun K => Real.sqrt (T * α * (c1 * dK K))) atTop (𝓝 0) :=
      hsq (by simpa using h0.const_mul (T * α))
    have t4 : Tendsto (fun K => Real.sqrt (4 * (2 * (c1 * dK K) + 2 * E0) * (c1 * dK K))) atTop (𝓝 0) :=
      hsq (by simpa using (((h0.const_mul 2).add tendsto_const_nhds).const_mul 4).mul h0)
    have t5 : Tendsto (fun K => Real.sqrt (T * (m * α) * (c1 * dK K))) atTop (𝓝 0) :=
      hsq (by simpa using h0.const_mul (T * (m * α)))
    have t6 : Tendsto (fun K => Real.sqrt (T * (c1 * dK K))) atTop (𝓝 0) :=
      hsq (by simpa using h0.const_mul T)
    have t7 : Tendsto (fun K => Real.sqrt ((4 * (c1 * dK K) + 6 * E0) * (c1 * dK K))) atTop (𝓝 0) :=
      hsq (by simpa using ((h0.const_mul 4).add tendsto_const_nhds).mul h0)
    have t8 : Tendsto (fun K => Real.sqrt ((2 * (c2 * dK K) + 8 * ET0) * (c2 * dK K))) atTop (𝓝 0) :=
      hsq (by simpa using ((h0'.const_mul 2).add tendsto_const_nhds).mul h0')
    have hall := (((((t1.add t2).const_mul s).add
      ((((t3.const_mul |iteratedDeriv 1 ψ 0|).add (t4.const_mul L)).add t5).const_mul 2)).add
      (((t6.const_mul |r' 0|).add (t4.const_mul L)).const_mul 2)).add
      ((t6.const_mul |r' 0|).add (t7.const_mul L))).add (t8.const_mul (1 / 2))
    simpa [Bval] using hall.const_mul α⁻¹
  -- Uniform-in-`n` bound on `goodT`: `|galValT / N n| ≤ Bval K`
  have hunif : ∀ K n, ∀ ω ∈ goodT α PL PR (N n) (M n),
      |galValT ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (SmT ω) / N n| ≤
        Bval K := by
    intro K n ω hω
    have hX : OpB (Xm (prC ω)) s := hω.1.1
    have hnp : (Fintype.card (Fin (N n)) : ℝ) = α * Fintype.card (Fin (M n)) := by
      rw [Fintype.card_fin, Fintype.card_fin]; exact D.hNM n
    have hξ : ∑ i, labT ω i ^ 2 ≤ m * Fintype.card (Fin (N n)) := by
      rw [Fintype.card_fin]
      exact labT_sq hα hs (D.hNM n) hX hω.1.2 hω.2
    have hp_pos : (0 : ℝ) < M n := by exact_mod_cast D.M_pos n
    have hn_pos : (0 : ℝ) < N n := by exact_mod_cast D.N_pos n
    obtain ⟨γ, hγ⟩ := gf_exists' H hlp (X := Xm (prC ω)) (r' := r') (ξ := labT ω) hL.le hr hr1
    have hsm := gf_smooth H hlp (labT ω) hr1 hγ
    have hfl := gf_flow H hlp (labT ω) hr1 hγ hT
    obtain ⟨g1, g2⟩ := galerkin_rate_path (Kg := K + 1) hμ hL hs hT (by omega) hX (labT ω) hψ hr (D.hgR K)
      (D.crit K n ω) hfl hsm
    set z := gfPath (Xm (prC ω)) lp r' (labT ω) γ
    set d := gfD (Xm (prC ω)) lp r' (labT ω) γ
    set zK := cpath T (D.yL K n ω) (D.yR K n ω)
    have hDapp : Dapp (K + 1) T d ≤ dK K * M n := by
      have e1 := gf_dsq H hlp (labT ω) hs hX hμ.le hL.le hr hr1 hγ hT
      have e2 := mul_le_mul_of_nonneg_left (gradF0_le (r' := r') H hlp (labT ω) hs hX hnp hξ) hcd
      have e3 : dsq T d ≤ cd * B₀ * M n := by
        rw [Fintype.card_fin] at e2; refine e1.trans (e2.trans (le_of_eq ?_)); ring
      calc Dapp (K + 1) T d = T ^ 2 * dsq T d /
            ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) := rfl
        _ ≤ T ^ 2 * (cd * B₀ * M n) /
            ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e3 (sq_nonneg T)) (hden0 K).le
        _ = dK K * M n := by simp only [dK]; ring
    have hD : pathL2 T (zK.sub z) ≤ c1 * dK K * M n :=
      g1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hDapp hc1)
    have hDT : ∑ j, (zK.w j T - z.w j T) ^ 2 ≤ c2 * dK K * M n :=
      g2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hDapp hc2)
    have hE : pathL2 T z ≤ E0 * M n := by
      have hpt : ∀ t ∈ Icc 0 T, z.sq t ≤ (2 * (T ^ 2 * B₀) + 2 * B₁) * M n := fun t ht => by
        have hw1 : ∑ j, z.w j t ^ 2 ≤ T ^ 2 * B₀ * M n := by
          have := gf_sq_le H hlp (labT ω) hs hX hnp hξ hμ.le hr hγ ht
          rw [Fintype.card_fin] at this
          refine (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)).trans this
          rw [gf_w H hlp (labT ω) hr1 hγ j t]
        have hv1 : ∑ i, z.v2 i t ^ 2 ≤ B₁ * M n := by
          have := gf_v_sq_le H hlp (labT ω) hs hX hnp hξ hμ.le hr hγ ht
          rw [Fintype.card_fin] at this; exact this
        have hv2 : ∑ i, z.v1 i t ^ 2 = ∑ i, z.v2 i t ^ 2 := by rw [hfl.v12]
        have hρ1 : ∑ j, z.ρ j t ^ 2 = ∑ j, z.w j t ^ 2 :=
          Finset.sum_congr rfl fun j _ => by rw [hfl.ρw, neg_sq]
        simp only [Path.sq]; linarith
      have hm_int := intervalIntegral.integral_mono_on hT.le (ii_of hT (Path.int_sq hT hfl.adm))
        intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm_int
      exact hm_int.trans (le_of_eq (by simp only [E0]; ring))
    have hET : ∑ j, z.w j T ^ 2 ≤ ET0 * M n := by
      have := gf_sq_le H hlp (labT ω) hs hX hnp hξ hμ.le hr hγ (right_mem_Icc.2 hT.le)
      rw [Fintype.card_fin] at this
      refine (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)).trans this
      rw [gf_w H hlp (labT ω) hr1 hγ j T]
    have hSCψ : ∀ i, SC (fun v => ψ v + labT ω i * v) (fun v => iteratedDeriv 1 ψ v + labT ω i) (1 / A) :=
      fun i => H.sc (labT ω i)
    have hAdmK : zK.Adm T :=
      ⟨fun j => memLp_cont hT (continuous_ser T (Ac T (D.yR K n ω j))).continuousOn,
       fun i => memLp_cont hT (continuous_ser T (Rc (D.yL K n ω i))).continuousOn,
       fun i => memLp_cont hT (continuous_ser T (Lc (D.yL K n ω i))).continuousOn,
       fun j => memLp_cont hT (continuous_ser T (Rc (D.yR K n ω j))).continuousOn⟩
    have hval_act : galValT ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (SmT ω) =
        actRed (Xm (prC ω)) (fun i v => ψ v + labT ω i * v) r r' T zK := by
      have h1 := galValT_eq_act (H.cont 0 (by norm_num)) hSCr.cont hT
        ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (hfL K) (hfR K) ω
      have hdK_rho := dAct_cpath_rho (H.cont 1 (by norm_num)) hr.cont hT (D.hgR K) (labT ω) (D.crit K n ω)
      have h2 := act_eq_actRed (X := Xm (prC ω)) hT hSCψ hSCr hr.lip hAdmK hdK_rho
      exact h1.trans h2
    have hact0 : actRed (Xm (prC ω)) (fun i v => ψ v + labT ω i * v) r r' T z = 0 :=
      actRed_flow (X := Xm (prC ω)) hT hSCψ hSCr hr.lip hfl
    have hξ' : ∑ i, labT ω i ^ 2 ≤ m * α * M n := by
      have := hξ; rw [hnp, Fintype.card_fin] at this; linarith
    have hdKK : 0 ≤ dK K := hdK0 K
    have hbound := abs_actRed_le_of_flow hT hs hL.le hX (labT ω) H.hd0 hψ.lip hdr hr.lip
      hAdmK hfl.adm hfl.v12 hfl.ρw hact0 (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) hD hE hDT hET hξ'
    rw [Fintype.card_fin, Fintype.card_fin, D.hNM n] at hbound
    rw [hval_act, abs_div, abs_of_pos hn_pos, D.hNM n]
    have hpull : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        Real.sqrt ((a * M n) * (b * M n)) = Real.sqrt (a * b) * M n := fun a b ha hb => by
      have e : (a * M n) * (b * M n) = (a * b) * (M n) ^ 2 := by ring
      rw [e, Real.sqrt_mul (mul_nonneg ha hb), Real.sqrt_sq hp_pos.le]
    have e1 : Real.sqrt (c1 * dK K * M n * (2 * (c1 * dK K * M n) + 2 * (E0 * M n))) =
        Real.sqrt (c1 * dK K * (2 * (c1 * dK K) + 2 * E0)) * M n := by
      have : 2 * (c1 * dK K * M n) + 2 * (E0 * M n) = (2 * (c1 * dK K) + 2 * E0) * M n := by ring
      rw [this]; exact hpull _ _ (by positivity) (by positivity)
    have e2 : Real.sqrt (E0 * M n * (c1 * dK K * M n)) = Real.sqrt (E0 * (c1 * dK K)) * M n :=
      hpull _ _ hE0 (by positivity)
    have e3 : Real.sqrt (T * (α * M n) * (c1 * dK K * M n)) = Real.sqrt (T * α * (c1 * dK K)) * M n := by
      have : T * (α * M n) = (T * α) * M n := by ring
      rw [this]; exact hpull _ _ (by positivity) (by positivity)
    have e4 : Real.sqrt (4 * (2 * (c1 * dK K * M n) + 2 * (E0 * M n)) * (c1 * dK K * M n)) =
        Real.sqrt (4 * (2 * (c1 * dK K) + 2 * E0) * (c1 * dK K)) * M n := by
      have : 4 * (2 * (c1 * dK K * M n) + 2 * (E0 * M n)) = (4 * (2 * (c1 * dK K) + 2 * E0)) * M n := by ring
      rw [this]; exact hpull _ _ (by positivity) (by positivity)
    have e5 : Real.sqrt (T * (m * α * M n) * (c1 * dK K * M n)) = Real.sqrt (T * (m * α) * (c1 * dK K)) * M n := by
      have : T * (m * α * M n) = (T * (m * α)) * M n := by ring
      rw [this]; exact hpull _ _ (by positivity) (by positivity)
    have e6 : Real.sqrt (T * M n * (c1 * dK K * M n)) = Real.sqrt (T * (c1 * dK K)) * M n :=
      hpull _ _ hT.le (by positivity)
    have e7 : Real.sqrt ((4 * (c1 * dK K * M n) + 6 * (E0 * M n)) * (c1 * dK K * M n)) =
        Real.sqrt ((4 * (c1 * dK K) + 6 * E0) * (c1 * dK K)) * M n := by
      have : 4 * (c1 * dK K * M n) + 6 * (E0 * M n) = (4 * (c1 * dK K) + 6 * E0) * M n := by ring
      rw [this]; exact hpull _ _ (by positivity) (by positivity)
    have e8 : Real.sqrt ((2 * (c2 * dK K * M n) + 8 * (ET0 * M n)) * (c2 * dK K * M n)) =
        Real.sqrt ((2 * (c2 * dK K) + 8 * ET0) * (c2 * dK K)) * M n := by
      have : 2 * (c2 * dK K * M n) + 8 * (ET0 * M n) = (2 * (c2 * dK K) + 8 * ET0) * M n := by ring
      rw [this]; exact hpull _ _ (by positivity) (by positivity)
    rw [e1, e2, e3, e4, e5, e6, e7, e8] at hbound
    rw [div_le_iff₀ (mul_pos hα hp_pos)]
    have eB : Bval K * (α * M n) =
        (s * (Real.sqrt (c1 * dK K * (2 * (c1 * dK K) + 2 * E0)) + Real.sqrt (E0 * (c1 * dK K)))
        + 2 * (|iteratedDeriv 1 ψ 0| * Real.sqrt (T * α * (c1 * dK K))
            + L * Real.sqrt (4 * (2 * (c1 * dK K) + 2 * E0) * (c1 * dK K))
            + Real.sqrt (T * (m * α) * (c1 * dK K)))
        + 2 * (|r' 0| * Real.sqrt (T * (c1 * dK K))
            + L * Real.sqrt (4 * (2 * (c1 * dK K) + 2 * E0) * (c1 * dK K)))
        + (|r' 0| * Real.sqrt (T * (c1 * dK K))
            + L * Real.sqrt ((4 * (c1 * dK K) + 6 * E0) * (c1 * dK K)))
        + 1 / 2 * Real.sqrt ((2 * (c2 * dK K) + 8 * ET0) * (c2 * dK K))) * M n := by
      simp only [Bval]; field_simp [hα.ne']
    rw [eB]; linarith
  -- Deduce `|(D.S K).valLim| ≤ Bval K` for every `K`
  have hlim_le : ∀ K, |(D.S K).valLim| ≤ Bval K := by
    intro K
    by_contra hgt; push Not at hgt
    set ε : ℝ := (|(D.S K).valLim| - Bval K) / 2
    have hε_def : ε = (|(D.S K).valLim| - Bval K) / 2 := rfl
    have hε : 0 < ε := by linarith
    have h1 := goodT_tendsto hα D.hNM D.N_pos D.M_pos hM hm4 hθ4
    have h2 := D.val_tendsto_prob hM K (hGL K) (hGR K) hε
    have h1' : ∀ᶠ n in atTop, (Pt (Fin (N n)) (Fin (M n)) PL PR).real (goodT α PL PR (N n) (M n))ᶜ < 1 / 2 :=
      h1.eventually (gt_mem_nhds (by norm_num))
    have h2' : ∀ᶠ n in atTop, (Pt (Fin (N n)) (Fin (M n)) PL PR).real
        {ω | ε ≤ |galValT ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (SmT ω) / N n -
          (D.S K).valLim|} < 1 / 2 :=
      h2.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨n, hn1, hn2⟩ := (h1'.and h2').exists
    have huniv : (Set.univ : Set (Ωt (Fin (N n)) (Fin (M n)))) ⊆
        (goodT α PL PR (N n) (M n))ᶜ ∪
        {ω | ε ≤ |galValT ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (SmT ω) / N n -
          (D.S K).valLim|} := by
      intro ω _
      by_cases hg : ω ∈ goodT α PL PR (N n) (M n)
      · right
        simp only [Set.mem_ofPred_eq]
        have hu := hunif K n ω hg
        have htri := abs_sub_abs_le_abs_sub ((D.S K).valLim)
          (galValT ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (SmT ω) / N n)
        rw [abs_sub_comm] at htri
        linarith
      · exact Or.inl hg
    have hprob1 : (Pt (Fin (N n)) (Fin (M n)) PL PR).real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    have hle1 := (measureReal_mono huniv (measure_ne_top (Pt (Fin (N n)) (Fin (M n)) PL PR) _)).trans
      (measureReal_union_le _ _)
    rw [hprob1] at hle1
    linarith
  exact squeeze_zero_norm hlim_le hBval_tendsto

/-- **Continuous-time regularised BEN value identity with a linear teacher (`thm:reg` + `sec:convex`)**:
`lim_{K → ∞} (v₀(K) + c⋆(K)) = 0` for `y = Xθ + ε`. -/
theorem reg_ct_value_teach {ψ lp r : ℝ → ℝ} {A κ' B₃' B₄' Ar Mr B₃ B₄ : ℝ}
    (H : PsiHyp ψ A κ' B₃' B₄') (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u)
    (Hr : PsiHyp r Ar Mr B₃ B₄) {T α : ℝ} (hT : 0 < T)
    {N M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {PL PR : Measure ℝ}
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL) (hθ4 : Integrable (fun θ : ℝ => θ ^ 4) PR)
    (D : GalFamT ψ (iteratedDeriv 1 r) T α PL PR N M)
    (hFL : ∀ K, D.FL K = sideL H hT Hr.inv_pos (Kg := K + 1))
    (hFR : ∀ K, D.FR K = sideRT H hT Hr K) :
    Tendsto (fun K => (D.S K).valLim) atTop (𝓝 0) := by
  have hSCr : SC r (iteratedDeriv 1 r) (min (1 / Ar) (1 / A)) := by
    have h0 := Hr.sc 0
    simp only [zero_mul, add_zero] at h0
    exact { cont := h0.cont
            low := fun a b => by
              have h1 := h0.low a b
              have h2 : min (1 / Ar) (1 / A) ≤ 1 / Ar := min_le_left _ _
              nlinarith [sq_nonneg (b - a)]
            growth := h0.growth }
  exact D.ct_value hM hT H hlp (μ := min (1 / Ar) (1 / A)) (L := max Mr κ')
    (lt_min Hr.inv_pos (one_div_pos.2 H.hA)) (lt_max_of_lt_left Hr.κ_pos)
    (H.ml.weaken (min_le_right _ _) (le_max_right _ _))
    (Hr.ml.weaken (min_le_left _ _) (le_max_left _ _))
    (Hr.cd1.of_le (by norm_num))
    Hr.hd0 hSCr (norm4 hm4) (norm4 hθ4)
    (fun K => by rw [hFL K]; rfl)
    (fun K θ y => by
      rw [hFR K, sideRT, RowSide.reindex_f]
      simp only [sideRregT, RowSide.affine_f, eθ, inner_zero_left, add_zero, ← cL_eq hT (Nat.succ_pos K)]
      show fReg r T (y - θ • cL T) = _
      exact fReg_eq (Hr.cont 0 (by norm_num)) hT (y - θ • cL T))
    (fun K => by rw [hFL K]; exact growthL H hT Hr.inv_pos PL hm4)
    (fun K => by
      rw [hFR K, sideRT]
      exact (growthRregT Hr H hT (Nat.succ_pos K) (PR.map (eθ K))
        (int_map_eθ K 4 (norm4 hθ4))).reindex (continuous_eθ K))

/-- **Continuous-time ridge BEN value identity with a linear teacher (`rem:ridge-noreg`)**:
`lim_{K → ∞} (v₀(K) + c⋆(K)) = 0` for `r = λw²/2` and `y = Xθ + ε`. -/
theorem ridge_ct_value_teach {ψ lp : ℝ → ℝ} {A κ' B₃' B₄' : ℝ}
    (H : PsiHyp ψ A κ' B₃' B₄') (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u)
    {T α lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    {N M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {PL PR : Measure ℝ}
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL) (hθ4 : Integrable (fun θ : ℝ => θ ^ 4) PR)
    (D : GalFamT ψ (iteratedDeriv 1 fun w => lam * w ^ 2 / 2) T α PL PR N M)
    (hFL : ∀ K, D.FL K = sideL H hT (psiHyp_ridge hlam).inv_pos (Kg := K + 1))
    (hFR : ∀ K, D.FR K = sideRT H hT (psiHyp_ridge hlam) K) :
    Tendsto (fun K => (D.S K).valLim) atTop (𝓝 0) :=
  reg_ct_value_teach H hlp (psiHyp_ridge hlam) hT hM hm4 hθ4 D hFL hFR

end MainTheoremT

end FrozenCGMT.BENRow
