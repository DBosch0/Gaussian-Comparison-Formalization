/-
**The Efron–Stein inequality** for finite products of probability spaces, in the form

  `∫ (f − ∫ f)² ≤ Σ_i ∫ (f − c_i)²`,

where each `c_i` does not depend on the `i`-th coordinate. No assumption on the laws beyond being probability measures:
this replaces the Gaussian Poincaré inequality (`row_poincare`) when the row inputs are not Gaussian.

* `var_prod_le`: `Var_{ν⊗λ} F ≤ ∫_b Var_ν F(·, b) dλ + Var_λ(∫ F(a, ·) dν)` (law of total variance).
* `efron_stein_fin`, `efron_stein`: the inequality for `Measure.pi (fun _ : ι => ν)`.
* `efron_stein_two`: the inequality on `(ι → EL) × (κ → ER)` with `(pi PL).prod (pi PR)` (the row-input space).
-/
import Mathlib

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Annealed.ES

/-- `V μ f = ∫ (f − ∫ f)²`. -/
noncomputable def V {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ

section Basic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma V_nonneg (f : Ω → ℝ) : 0 ≤ V μ f := integral_nonneg fun _ => sq_nonneg _

/-- `∫ (G − c)² = ∫ (G − ∫ G)² + (∫ G − c)²`. -/
lemma integral_sub_const_sq {G : Ω → ℝ} (hG : MemLp G 2 μ) (c : ℝ) :
    ∫ x, (G x - c) ^ 2 ∂μ = V μ G + (∫ y, G y ∂μ - c) ^ 2 := by
  have hi : Integrable G μ := hG.integrable one_le_two
  have h2 : Integrable (fun x => G x ^ 2) μ := hG.integrable_sq
  unfold V
  set m := ∫ y, G y ∂μ
  have e1 : ∀ x, (G x - c) ^ 2 = G x ^ 2 - 2 * c * G x + c ^ 2 := fun x => by ring
  have e2 : ∀ x, (G x - m) ^ 2 = G x ^ 2 - 2 * m * G x + m ^ 2 := fun x => by ring
  simp_rw [e1, e2]
  have hq : ∀ a : ℝ, ∫ x, (G x ^ 2 - 2 * a * G x + a ^ 2) ∂μ = ∫ x, G x ^ 2 ∂μ - 2 * a * m + a ^ 2 := by
    intro a
    have i1 : Integrable (fun x => G x ^ 2 - 2 * a * G x) μ := h2.sub (hi.const_mul _)
    rw [integral_add i1 (integrable_const _), integral_sub h2 (hi.const_mul _), integral_const_mul,
      integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul, m]
  rw [hq, hq]; ring

lemma V_le_sub_const {G : Ω → ℝ} (hG : MemLp G 2 μ) (c : ℝ) : V μ G ≤ ∫ x, (G x - c) ^ 2 ∂μ := by
  rw [integral_sub_const_sq hG c]; nlinarith [sq_nonneg (∫ y, G y ∂μ - c)]

/-- Jensen: `(∫ G)² ≤ ∫ G²`. -/
lemma sq_integral_le {G : Ω → ℝ} (hG : MemLp G 2 μ) : (∫ x, G x ∂μ) ^ 2 ≤ ∫ x, G x ^ 2 ∂μ := by
  have h := integral_sub_const_sq hG 0
  simp only [sub_zero] at h
  rw [h]; linarith [V_nonneg (μ := μ) G]

lemma V_eq_zero_of_const (f : Ω → ℝ) (c : ℝ) (h : ∀ x, f x = c) : V μ f = 0 := by
  unfold V
  have : ∫ y, f y ∂μ = c := by simp_rw [h]; simp
  simp_rw [this, h]; simp

end Basic

section Prod

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {ν : Measure A} {lam : Measure B}
  [IsProbabilityMeasure ν] [IsProbabilityMeasure lam]

/-- `b ↦ ∫ F(a, b) dν` is in `L²(λ)` when `F ∈ L²(ν ⊗ λ)`, and `∫ (∫ F(·,b))² ≤ ∫ F²`. -/
lemma memLp_integral_fst {F : A × B → ℝ} (hF : MemLp F 2 (ν.prod lam)) :
    MemLp (fun b => ∫ a, F (a, b) ∂ν) 2 lam ∧
      ∫ b, (∫ a, F (a, b) ∂ν) ^ 2 ∂lam ≤ ∫ x, F x ^ 2 ∂(ν.prod lam) := by
  have hF2 : Integrable (fun x => F x ^ 2) (ν.prod lam) := hF.integrable_sq
  have hF1 : Integrable F (ν.prod lam) := hF.integrable one_le_two
  have hsm : AEStronglyMeasurable (fun b => ∫ a, F (a, b) ∂ν) lam :=
    hF.aestronglyMeasurable.prod_swap.integral_prod_right'
  have hsl : ∀ᵐ b ∂lam, MemLp (fun a => F (a, b)) 2 ν := by
    have h1 := (integrable_prod_iff' hF2.aestronglyMeasurable).1 hF2
    have h2 := hF.aestronglyMeasurable.prodMk_right (μ := ν) (ν := lam)
    filter_upwards [h1.1, (hF.aestronglyMeasurable.prod_swap).prodMk_left] with b hb hb'
    exact (memLp_two_iff_integrable_sq hb').2 hb
  have hdom : Integrable (fun b => ∫ a, F (a, b) ^ 2 ∂ν) lam := hF2.integral_prod_right
  have hpt : ∀ᵐ b ∂lam, (∫ a, F (a, b) ∂ν) ^ 2 ≤ ∫ a, F (a, b) ^ 2 ∂ν := by
    filter_upwards [hsl] with b hb using sq_integral_le hb
  have hint : Integrable (fun b => (∫ a, F (a, b) ∂ν) ^ 2) lam :=
    hdom.mono' (hsm.pow 2) (by filter_upwards [hpt] with b hb; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb)
  refine ⟨(memLp_two_iff_integrable_sq hsm).2 hint, ?_⟩
  rw [integral_prod_symm _ hF2]
  exact integral_mono_ae hint hdom hpt

/-- **Law of total variance** (inequality form). -/
lemma var_prod_le {F : A × B → ℝ} (hF : MemLp F 2 (ν.prod lam)) :
    V (ν.prod lam) F ≤ ∫ b, V ν (fun a => F (a, b)) ∂lam + V lam (fun b => ∫ a, F (a, b) ∂ν) := by
  obtain ⟨hφ, -⟩ := memLp_integral_fst hF
  set φ : B → ℝ := fun b => ∫ a, F (a, b) ∂ν
  set m := ∫ x, F x ∂(ν.prod lam)
  have hm : m = ∫ b, φ b ∂lam := integral_prod_symm F (hF.integrable one_le_two)
  have hG : MemLp (fun x => F x - m) 2 (ν.prod lam) := hF.sub (memLp_const m)
  have hsl : ∀ᵐ b ∂lam, MemLp (fun a => F (a, b)) 2 ν := by
    have hF2 : Integrable (fun x => F x ^ 2) (ν.prod lam) := hF.integrable_sq
    have h1 := (integrable_prod_iff' hF2.aestronglyMeasurable).1 hF2
    filter_upwards [h1.1, (hF.aestronglyMeasurable.prod_swap).prodMk_left] with b hb hb'
    exact (memLp_two_iff_integrable_sq hb').2 hb
  have hG2 : Integrable (fun x => (F x - m) ^ 2) (ν.prod lam) := hG.integrable_sq
  unfold V
  rw [integral_prod_symm _ hG2]
  have hpt : ∀ᵐ b ∂lam, ∫ a, (F (a, b) - m) ^ 2 ∂ν = V ν (fun a => F (a, b)) + (φ b - m) ^ 2 := by
    filter_upwards [hsl] with b hb using integral_sub_const_sq hb m
  rw [integral_congr_ae hpt]
  have hVi : Integrable (fun b => V ν (fun a => F (a, b))) lam := by
    have hA : Integrable (fun b => ∫ a, (F (a, b) - m) ^ 2 ∂ν) lam := hG2.integral_prod_right
    have hB : Integrable (fun b => (φ b - m) ^ 2) lam := (hφ.sub (memLp_const m)).integrable_sq
    refine (hA.sub hB).congr ?_
    filter_upwards [hpt] with b hb
    simp only [Pi.sub_apply]; rw [hb]; ring
  have hB : Integrable (fun b => (φ b - m) ^ 2) lam := (hφ.sub (memLp_const m)).integrable_sq
  rw [integral_add hVi hB, ← hm]
  rfl

/-- Jensen for the partial integral: `∫_b (∫_a G(a,b))² ≤ ∫ G²`, used with `G = F − C`. -/
lemma integral_sq_partial_le {G : A × B → ℝ} (hG : MemLp G 2 (ν.prod lam)) :
    ∫ b, (∫ a, G (a, b) ∂ν) ^ 2 ∂lam ≤ ∫ x, G x ^ 2 ∂(ν.prod lam) := (memLp_integral_fst hG).2

/-- A.e. slice integrability of an `L²(ν ⊗ λ)` function. -/
lemma ae_memLp_slice {F : A × B → ℝ} (hF : MemLp F 2 (ν.prod lam)) :
    ∀ᵐ b ∂lam, MemLp (fun a => F (a, b)) 2 ν := by
  have hF2 : Integrable (fun x => F x ^ 2) (ν.prod lam) := hF.integrable_sq
  have h1 := (integrable_prod_iff' hF2.aestronglyMeasurable).1 hF2
  filter_upwards [h1.1, (hF.aestronglyMeasurable.prod_swap).prodMk_left] with b hb hb'
  exact (memLp_two_iff_integrable_sq hb').2 hb

end Prod

section Pi

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]

/-- **Efron–Stein on `Fin n → E`.** -/
theorem efron_stein_fin : ∀ (n : ℕ) (f : (Fin n → E) → ℝ) (c : Fin n → (Fin n → E) → ℝ),
    MemLp f 2 (Measure.pi fun _ => ν) → (∀ i, MemLp (c i) 2 (Measure.pi fun _ => ν)) →
    (∀ i w t, c i (Function.update w i t) = c i w) →
    V (Measure.pi fun _ => ν) f ≤ ∑ i, ∫ w, (f w - c i w) ^ 2 ∂(Measure.pi fun _ => ν)
  | 0, f, c, _, _, _ => by
    rw [V_eq_zero_of_const f (f default) fun w => by rw [Subsingleton.elim w default]]
    simp
  | n + 1, f, c, hf, hc, hci => by
    have : Inhabited E := ⟨(nonempty_of_isProbabilityMeasure ν).some⟩
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0
    have mp : MeasurePreserving e (Measure.pi fun _ => ν) (ν.prod (Measure.pi fun _ : Fin n => ν)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
    have mps : MeasurePreserving e.symm (ν.prod (Measure.pi fun _ : Fin n => ν)) (Measure.pi fun _ => ν) :=
      mp.symm
    have hes : ∀ a y, e.symm (a, y) = Fin.cons a y := fun a y => by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    set F : E × (Fin n → E) → ℝ := fun x => f (e.symm x)
    set C : Fin (n + 1) → E × (Fin n → E) → ℝ := fun i x => c i (e.symm x)
    have hF : MemLp F 2 (ν.prod (Measure.pi fun _ : Fin n => ν)) := hf.comp_measurePreserving mps
    have hC : ∀ i, MemLp (C i) 2 (ν.prod (Measure.pi fun _ : Fin n => ν)) := fun i =>
      (hc i).comp_measurePreserving mps
    -- transfer integrals
    have tr : ∀ g : (Fin (n + 1) → E) → ℝ,
        ∫ w, g w ∂(Measure.pi fun _ => ν) = ∫ x, g (e.symm x) ∂(ν.prod (Measure.pi fun _ : Fin n => ν)) :=
      fun g => (mps.integral_comp' (f := e.symm) g).symm
    have hV : V (Measure.pi fun _ => ν) f = V (ν.prod (Measure.pi fun _ : Fin n => ν)) F := by
      unfold V; rw [tr, tr f]
    rw [hV, Fin.sum_univ_succ]
    simp_rw [tr (fun w => (f w - c _ w) ^ 2)]
    -- step 1: total variance
    refine (var_prod_le hF).trans ?_
    -- coordinate 0
    have h0 : ∫ b, V ν (fun a => F (a, b)) ∂(Measure.pi fun _ : Fin n => ν) ≤
        ∫ x, (F x - C 0 x) ^ 2 ∂(ν.prod (Measure.pi fun _ : Fin n => ν)) := by
      have hFC : MemLp (fun x => F x - C 0 x) 2 (ν.prod (Measure.pi fun _ : Fin n => ν)) := hF.sub (hC 0)
      rw [integral_prod_symm _ hFC.integrable_sq]
      have hconst : ∀ a a' y, C 0 (a, y) = C 0 (a', y) := fun a a' y => by
        simp only [C, hes]
        have := hci 0 (Fin.cons a' y) a
        rwa [Fin.update_cons_zero] at this
      have hVi : Integrable (fun b => V ν (fun a => F (a, b))) (Measure.pi fun _ : Fin n => ν) := by
        have hA := hFC.integrable_sq.integral_prod_right
        refine hA.mono' ?_ ?_
        · -- measurability of the slice variance
          have hF2 := hF.integrable_sq.integral_prod_right
          have hφ := (memLp_integral_fst hF).1
          have : (fun b => V ν (fun a => F (a, b))) =ᵐ[Measure.pi fun _ : Fin n => ν]
              fun b => ∫ a, F (a, b) ^ 2 ∂ν - (∫ a, F (a, b) ∂ν) ^ 2 := by
            filter_upwards [ae_memLp_slice hF] with b hb
            have := integral_sub_const_sq hb 0
            simp only [sub_zero] at this; linarith
          exact (hF2.aestronglyMeasurable.sub (hφ.aestronglyMeasurable.pow 2)).congr this.symm
        · filter_upwards [ae_memLp_slice hF] with b hb
          rw [Real.norm_eq_abs, abs_of_nonneg (V_nonneg _)]
          have := V_le_sub_const hb (C 0 (default, b))
          refine this.trans (le_of_eq ?_)
          congr 1; funext a; rw [hconst a default b]
      refine integral_mono_ae hVi hFC.integrable_sq.integral_prod_right ?_
      filter_upwards [ae_memLp_slice hF] with b hb
      have := V_le_sub_const hb (C 0 (default, b))
      refine this.trans (le_of_eq ?_)
      congr 1; funext a; rw [hconst a default b]
    -- coordinates `succ j`: induction hypothesis
    set φ : (Fin n → E) → ℝ := fun b => ∫ a, F (a, b) ∂ν
    set c' : Fin n → (Fin n → E) → ℝ := fun j b => ∫ a, C j.succ (a, b) ∂ν
    have hφ : MemLp φ 2 (Measure.pi fun _ : Fin n => ν) := (memLp_integral_fst hF).1
    have hc' : ∀ j, MemLp (c' j) 2 (Measure.pi fun _ : Fin n => ν) := fun j => (memLp_integral_fst (hC j.succ)).1
    have hci' : ∀ j w t, c' j (Function.update w j t) = c' j w := fun j w t => by
      simp only [c', C, hes]
      congr 1; funext a
      rw [Fin.cons_update, hci]
    have ih := efron_stein_fin n φ c' hφ hc' hci'
    have hj : ∀ j : Fin n, ∫ b, (φ b - c' j b) ^ 2 ∂(Measure.pi fun _ : Fin n => ν) ≤
        ∫ x, (F x - C j.succ x) ^ 2 ∂(ν.prod (Measure.pi fun _ : Fin n => ν)) := fun j => by
      have hFC : MemLp (fun x => F x - C j.succ x) 2 (ν.prod (Measure.pi fun _ : Fin n => ν)) := hF.sub (hC j.succ)
      refine le_trans (le_of_eq ?_) (integral_sq_partial_le hFC)
      refine integral_congr_ae ?_
      filter_upwards [ae_memLp_slice hF, ae_memLp_slice (hC j.succ)] with b hb hb'
      simp only [φ, c']
      rw [integral_sub (hb.integrable one_le_two) (hb'.integrable one_le_two)]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => hj j
    simp only [F, C] at h0 hsum ⊢
    linarith

/-- **Efron–Stein on `ι → E`** for a finite index type. -/
theorem efron_stein {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → E) → ℝ) (c : ι → (ι → E) → ℝ)
    (hf : MemLp f 2 (Measure.pi fun _ => ν)) (hc : ∀ i, MemLp (c i) 2 (Measure.pi fun _ => ν))
    (hci : ∀ i w t, c i (Function.update w i t) = c i w) :
    V (Measure.pi fun _ => ν) f ≤ ∑ i, ∫ w, (f w - c i w) ^ 2 ∂(Measure.pi fun _ => ν) := by
  set n := Fintype.card ι
  set σ : Fin n ≃ ι := (Fintype.equivFin ι).symm
  set e := MeasurableEquiv.piCongrLeft (fun _ : ι => E) σ
  have mp : MeasurePreserving e (Measure.pi fun _ : Fin n => ν) (Measure.pi fun _ : ι => ν) :=
    measurePreserving_piCongrLeft (fun _ : ι => ν) σ
  have he : ∀ (w : Fin n → E) (i : ι), e w i = w (σ.symm i) := fun w i => by
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have tr : ∀ g : (ι → E) → ℝ, ∫ w, g w ∂(Measure.pi fun _ : ι => ν) = ∫ w, g (e w) ∂(Measure.pi fun _ : Fin n => ν) :=
    fun g => (mp.integral_comp' (f := e) g).symm
  have hupd : ∀ (w : Fin n → E) (k : Fin n) t, e (Function.update w k t) = Function.update (e w) (σ k) t := by
    intro w k t; funext i
    rw [he]
    by_cases h : i = σ k
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne, he]
      intro h'; apply h; rw [← h']; simp
  have key := efron_stein_fin ν n (fun w => f (e w)) (fun k w => c (σ k) (e w))
    (hf.comp_measurePreserving mp) (fun k => (hc (σ k)).comp_measurePreserving mp)
    (fun k w t => by rw [hupd, hci])
  have hV : V (Measure.pi fun _ : ι => ν) f = V (Measure.pi fun _ : Fin n => ν) (fun w => f (e w)) := by
    unfold V; rw [tr, tr f]
  rw [hV]
  refine key.trans (le_of_eq ?_)
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tr (fun w => (f w - c (σ k) w) ^ 2)]

end Pi

section Two

variable {EL ER : Type*} [MeasurableSpace EL] [MeasurableSpace ER] (PL : Measure EL) (PR : Measure ER)
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


/-- **Efron–Stein on the row-input space** `(ι → EL) × (κ → ER)`. -/
theorem efron_stein_two (f : (ι → EL) × (κ → ER) → ℝ)
    (cL : ι → (ι → EL) × (κ → ER) → ℝ) (cR : κ → (ι → EL) × (κ → ER) → ℝ)
    (hf : MemLp f 2 ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR))) (hcL : ∀ i, MemLp (cL i) 2 ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR))) (hcR : ∀ j, MemLp (cR j) 2 ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)))
    (hcLi : ∀ i w t, cL i (Function.update w.1 i t, w.2) = cL i w)
    (hcRi : ∀ j w t, cR j (w.1, Function.update w.2 j t) = cR j w) :
    V ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) f ≤ (∑ i, ∫ w, (f w - cL i w) ^ 2 ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR))) + ∑ j, ∫ w, (f w - cR j w) ^ 2 ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) := by
  refine (var_prod_le hf).trans ?_
  -- the `L`-block, slice by slice
  have hL : ∫ b, V (Measure.pi fun _ : ι => PL) (fun a => f (a, b)) ∂(Measure.pi fun _ : κ => PR) ≤
      ∑ i, ∫ w, (f w - cL i w) ^ 2 ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) := by
    have hint : ∀ i, Integrable (fun w => (f w - cL i w) ^ 2) ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) := fun i => (hf.sub (hcL i)).integrable_sq
    rw [← integral_finsetSum _ fun i _ => hint i]
    rw [integral_prod_symm _ (integrable_finsetSum _ fun i _ => hint i)]
    have hVi : Integrable (fun b => V (Measure.pi fun _ : ι => PL) (fun a => f (a, b)))
        (Measure.pi fun _ : κ => PR) := by
      have hF2 := hf.integrable_sq.integral_prod_right
      have hφ := (memLp_integral_fst hf).1
      have hmeas : (fun b => V (Measure.pi fun _ : ι => PL) (fun a => f (a, b))) =ᵐ[Measure.pi fun _ : κ => PR]
          fun b => ∫ a, f (a, b) ^ 2 ∂(Measure.pi fun _ : ι => PL) - (∫ a, f (a, b) ∂(Measure.pi fun _ : ι => PL)) ^ 2 := by
        filter_upwards [ae_memLp_slice hf] with b hb
        have := integral_sub_const_sq hb 0
        simp only [sub_zero] at this; linarith
      refine (hF2.sub (hφ.integrable_sq)).congr ?_
      filter_upwards [hmeas] with b hb; rw [hb]; rfl
    refine integral_mono_ae hVi (integrable_finsetSum _ fun i _ => hint i).integral_prod_right ?_
    have hsl : ∀ i, ∀ᵐ b ∂(Measure.pi fun _ : κ => PR), MemLp (fun a => cL i (a, b)) 2 (Measure.pi fun _ : ι => PL) :=
      fun i => ae_memLp_slice (hcL i)
    have hsl' : ∀ᵐ b ∂(Measure.pi fun _ : κ => PR), ∀ i, MemLp (fun a => cL i (a, b)) 2 (Measure.pi fun _ : ι => PL) :=
      ae_all_iff.2 hsl
    filter_upwards [ae_memLp_slice hf, hsl'] with b hb hb'
    have h := efron_stein PL (fun a => f (a, b)) (fun i a => cL i (a, b)) hb hb'
      (fun i a t => hcLi i (a, b) t)
    refine h.trans (le_of_eq ?_)
    have hi : ∀ i ∈ (univ : Finset ι), Integrable (fun a => (f (a, b) - cL i (a, b)) ^ 2) (Measure.pi fun _ : ι => PL) :=
      fun i _ => (hb.sub (hb' i)).integrable_sq
    exact (integral_finsetSum _ hi).symm
  -- the `R`-block, through the partial integral
  have hR : V (Measure.pi fun _ : κ => PR) (fun b => ∫ a, f (a, b) ∂(Measure.pi fun _ : ι => PL)) ≤
      ∑ j, ∫ w, (f w - cR j w) ^ 2 ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) := by
    have hφ := (memLp_integral_fst hf).1
    have hc' : ∀ j, MemLp (fun b => ∫ a, cR j (a, b) ∂(Measure.pi fun _ : ι => PL)) 2 (Measure.pi fun _ : κ => PR) :=
      fun j => (memLp_integral_fst (hcR j)).1
    have h := efron_stein PR (fun b => ∫ a, f (a, b) ∂(Measure.pi fun _ : ι => PL))
      (fun j b => ∫ a, cR j (a, b) ∂(Measure.pi fun _ : ι => PL)) hφ hc'
      (fun j b t => by congr 1; funext a; exact hcRi j (a, b) t)
    refine h.trans (Finset.sum_le_sum fun j _ => ?_)
    refine le_trans (le_of_eq ?_) (integral_sq_partial_le (hf.sub (hcR j)))
    refine integral_congr_ae ?_
    filter_upwards [ae_memLp_slice hf, ae_memLp_slice (hcR j)] with b hb hb'
    rw [integral_sub (hb.integrable one_le_two) (hb'.integrable one_le_two)]
  linarith

end Two

end FrozenCGMT.Annealed.ES
