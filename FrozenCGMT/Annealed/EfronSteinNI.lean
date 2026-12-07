/-
**The Efron–Stein inequality for products of different laws** `⊗_i ν_i` (independent, not identically distributed
coordinates): `efron_stein_fin_ni`, `efron_stein_ni`, `efron_stein_two_ni` (on `(ι → EL) × (κ → ER)`). The proofs are those
of `Annealed/EfronStein` with the measure depending on the coordinate.
-/
import FrozenCGMT.Annealed.EfronStein

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Annealed.ES

section PiNI

variable {E : Type*} [MeasurableSpace E]

/-- **Efron–Stein on `Fin n → E`.** -/
theorem efron_stein_fin_ni : ∀ (n : ℕ) (ν : Fin n → Measure E) (_ : ∀ i, IsProbabilityMeasure (ν i))
    (f : (Fin n → E) → ℝ) (c : Fin n → (Fin n → E) → ℝ),
    MemLp f 2 (Measure.pi ν) → (∀ i, MemLp (c i) 2 (Measure.pi ν)) →
    (∀ i w t, c i (Function.update w i t) = c i w) →
    V (Measure.pi ν) f ≤ ∑ i, ∫ w, (f w - c i w) ^ 2 ∂(Measure.pi ν)
  | 0, ν, _, f, c, _, _, _ => by
    rw [V_eq_zero_of_const f (f default) fun w => by rw [Subsingleton.elim w default]]
    simp
  | n + 1, ν, hν, f, c, hf, hc, hci => by
    have : IsProbabilityMeasure (ν 0) := hν 0
    have : ∀ j : Fin n, IsProbabilityMeasure (ν j.succ) := fun j => hν j.succ
    have : Inhabited E := ⟨(nonempty_of_isProbabilityMeasure (ν 0)).some⟩
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0
    have mp : MeasurePreserving e (Measure.pi ν) ((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) := by
      have h := measurePreserving_piFinSuccAbove ν 0
      simpa only [Fin.succAbove_zero] using h
    have mps : MeasurePreserving e.symm ((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) (Measure.pi ν) :=
      mp.symm
    have hes : ∀ a y, e.symm (a, y) = Fin.cons a y := fun a y => by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    set F : E × (Fin n → E) → ℝ := fun x => f (e.symm x)
    set C : Fin (n + 1) → E × (Fin n → E) → ℝ := fun i x => c i (e.symm x)
    have hF : MemLp F 2 ((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) := hf.comp_measurePreserving mps
    have hC : ∀ i, MemLp (C i) 2 ((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) := fun i =>
      (hc i).comp_measurePreserving mps
    -- transfer integrals
    have tr : ∀ g : (Fin (n + 1) → E) → ℝ,
        ∫ w, g w ∂(Measure.pi ν) = ∫ x, g (e.symm x) ∂((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) :=
      fun g => (mps.integral_comp' (f := e.symm) g).symm
    have hV : V (Measure.pi ν) f = V ((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) F := by
      unfold V; rw [tr, tr f]
    rw [hV, Fin.sum_univ_succ]
    simp_rw [tr (fun w => (f w - c _ w) ^ 2)]
    -- step 1: total variance
    refine (var_prod_le hF).trans ?_
    -- coordinate 0
    have h0 : ∫ b, V (ν 0) (fun a => F (a, b)) ∂(Measure.pi fun j : Fin n => ν j.succ) ≤
        ∫ x, (F x - C 0 x) ^ 2 ∂((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) := by
      have hFC : MemLp (fun x => F x - C 0 x) 2 ((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) := hF.sub (hC 0)
      rw [integral_prod_symm _ hFC.integrable_sq]
      have hconst : ∀ a a' y, C 0 (a, y) = C 0 (a', y) := fun a a' y => by
        simp only [C, hes]
        have := hci 0 (Fin.cons a' y) a
        rwa [Fin.update_cons_zero] at this
      have hVi : Integrable (fun b => V (ν 0) (fun a => F (a, b))) (Measure.pi fun j : Fin n => ν j.succ) := by
        have hA := hFC.integrable_sq.integral_prod_right
        refine hA.mono' ?_ ?_
        · -- measurability of the slice variance
          have hF2 := hF.integrable_sq.integral_prod_right
          have hφ := (memLp_integral_fst hF).1
          have : (fun b => V (ν 0) (fun a => F (a, b))) =ᵐ[Measure.pi fun j : Fin n => ν j.succ]
              fun b => ∫ a, F (a, b) ^ 2 ∂(ν 0) - (∫ a, F (a, b) ∂(ν 0)) ^ 2 := by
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
    set φ : (Fin n → E) → ℝ := fun b => ∫ a, F (a, b) ∂(ν 0)
    set c' : Fin n → (Fin n → E) → ℝ := fun j b => ∫ a, C j.succ (a, b) ∂(ν 0)
    have hφ : MemLp φ 2 (Measure.pi fun j : Fin n => ν j.succ) := (memLp_integral_fst hF).1
    have hc' : ∀ j, MemLp (c' j) 2 (Measure.pi fun j : Fin n => ν j.succ) := fun j => (memLp_integral_fst (hC j.succ)).1
    have hci' : ∀ j w t, c' j (Function.update w j t) = c' j w := fun j w t => by
      simp only [c', C, hes]
      congr 1; funext a
      rw [Fin.cons_update, hci]
    have ih := efron_stein_fin_ni n (fun j => ν j.succ) (fun j => hν j.succ) φ c' hφ hc' hci'
    have hj : ∀ j : Fin n, ∫ b, (φ b - c' j b) ^ 2 ∂(Measure.pi fun j : Fin n => ν j.succ) ≤
        ∫ x, (F x - C j.succ x) ^ 2 ∂((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) := fun j => by
      have hFC : MemLp (fun x => F x - C j.succ x) 2 ((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) := hF.sub (hC j.succ)
      refine le_trans (le_of_eq ?_) (integral_sq_partial_le hFC)
      refine integral_congr_ae ?_
      filter_upwards [ae_memLp_slice hF, ae_memLp_slice (hC j.succ)] with b hb hb'
      simp only [φ, c']
      rw [integral_sub (hb.integrable one_le_two) (hb'.integrable one_le_two)]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => hj j
    simp only [F, C] at h0 hsum ⊢
    linarith

/-- **Efron–Stein on `ι → E`** for a finite index type. -/
theorem efron_stein_ni {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ι → Measure E) [hν : ∀ i, IsProbabilityMeasure (ν i)]
    (f : (ι → E) → ℝ) (c : ι → (ι → E) → ℝ)
    (hf : MemLp f 2 (Measure.pi ν)) (hc : ∀ i, MemLp (c i) 2 (Measure.pi ν))
    (hci : ∀ i w t, c i (Function.update w i t) = c i w) :
    V (Measure.pi ν) f ≤ ∑ i, ∫ w, (f w - c i w) ^ 2 ∂(Measure.pi ν) := by
  set n := Fintype.card ι
  set σ : Fin n ≃ ι := (Fintype.equivFin ι).symm
  set e := MeasurableEquiv.piCongrLeft (fun _ : ι => E) σ
  have mp : MeasurePreserving e (Measure.pi fun k : Fin n => ν (σ k)) (Measure.pi ν) :=
    measurePreserving_piCongrLeft ν σ
  have he : ∀ (w : Fin n → E) (i : ι), e w i = w (σ.symm i) := fun w i => by
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have tr : ∀ g : (ι → E) → ℝ, ∫ w, g w ∂(Measure.pi ν) = ∫ w, g (e w) ∂(Measure.pi fun k : Fin n => ν (σ k)) :=
    fun g => (mp.integral_comp' (f := e) g).symm
  have hupd : ∀ (w : Fin n → E) (k : Fin n) t, e (Function.update w k t) = Function.update (e w) (σ k) t := by
    intro w k t; funext i
    rw [he]
    by_cases h : i = σ k
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne, he]
      intro h'; apply h; rw [← h']; simp
  have key := efron_stein_fin_ni n (fun k => ν (σ k)) (fun k => hν (σ k)) (fun w => f (e w)) (fun k w => c (σ k) (e w))
    (hf.comp_measurePreserving mp) (fun k => (hc (σ k)).comp_measurePreserving mp)
    (fun k w t => by rw [hupd, hci])
  have hV : V (Measure.pi ν) f = V (Measure.pi fun k : Fin n => ν (σ k)) (fun w => f (e w)) := by
    unfold V; rw [tr, tr f]
  rw [hV]
  refine key.trans (le_of_eq ?_)
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tr (fun w => (f w - c (σ k) w) ^ 2)]

end PiNI

section TwoNI

variable {EL ER : Type*} [MeasurableSpace EL] [MeasurableSpace ER]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (PL : ι → Measure EL) (PR : κ → Measure ER) [∀ i, IsProbabilityMeasure (PL i)] [∀ j, IsProbabilityMeasure (PR j)]

/-- **Efron–Stein on the row-input space** `(ι → EL) × (κ → ER)`. -/
theorem efron_stein_two_ni (f : (ι → EL) × (κ → ER) → ℝ)
    (cL : ι → (ι → EL) × (κ → ER) → ℝ) (cR : κ → (ι → EL) × (κ → ER) → ℝ)
    (hf : MemLp f 2 ((Measure.pi PL).prod (Measure.pi PR))) (hcL : ∀ i, MemLp (cL i) 2 ((Measure.pi PL).prod (Measure.pi PR))) (hcR : ∀ j, MemLp (cR j) 2 ((Measure.pi PL).prod (Measure.pi PR)))
    (hcLi : ∀ i w t, cL i (Function.update w.1 i t, w.2) = cL i w)
    (hcRi : ∀ j w t, cR j (w.1, Function.update w.2 j t) = cR j w) :
    V ((Measure.pi PL).prod (Measure.pi PR)) f ≤ (∑ i, ∫ w, (f w - cL i w) ^ 2 ∂((Measure.pi PL).prod (Measure.pi PR))) + ∑ j, ∫ w, (f w - cR j w) ^ 2 ∂((Measure.pi PL).prod (Measure.pi PR)) := by
  refine (var_prod_le hf).trans ?_
  -- the `L`-block, slice by slice
  have hL : ∫ b, V (Measure.pi PL) (fun a => f (a, b)) ∂(Measure.pi PR) ≤
      ∑ i, ∫ w, (f w - cL i w) ^ 2 ∂((Measure.pi PL).prod (Measure.pi PR)) := by
    have hint : ∀ i, Integrable (fun w => (f w - cL i w) ^ 2) ((Measure.pi PL).prod (Measure.pi PR)) := fun i => (hf.sub (hcL i)).integrable_sq
    rw [← integral_finsetSum _ fun i _ => hint i]
    rw [integral_prod_symm _ (integrable_finsetSum _ fun i _ => hint i)]
    have hVi : Integrable (fun b => V (Measure.pi PL) (fun a => f (a, b)))
        (Measure.pi PR) := by
      have hF2 := hf.integrable_sq.integral_prod_right
      have hφ := (memLp_integral_fst hf).1
      have hmeas : (fun b => V (Measure.pi PL) (fun a => f (a, b))) =ᵐ[Measure.pi PR]
          fun b => ∫ a, f (a, b) ^ 2 ∂(Measure.pi PL) - (∫ a, f (a, b) ∂(Measure.pi PL)) ^ 2 := by
        filter_upwards [ae_memLp_slice hf] with b hb
        have := integral_sub_const_sq hb 0
        simp only [sub_zero] at this; linarith
      refine (hF2.sub (hφ.integrable_sq)).congr ?_
      filter_upwards [hmeas] with b hb; rw [hb]; rfl
    refine integral_mono_ae hVi (integrable_finsetSum _ fun i _ => hint i).integral_prod_right ?_
    have hsl : ∀ i, ∀ᵐ b ∂(Measure.pi PR), MemLp (fun a => cL i (a, b)) 2 (Measure.pi PL) :=
      fun i => ae_memLp_slice (hcL i)
    have hsl' : ∀ᵐ b ∂(Measure.pi PR), ∀ i, MemLp (fun a => cL i (a, b)) 2 (Measure.pi PL) :=
      ae_all_iff.2 hsl
    filter_upwards [ae_memLp_slice hf, hsl'] with b hb hb'
    have h := efron_stein_ni PL (fun a => f (a, b)) (fun i a => cL i (a, b)) hb hb'
      (fun i a t => hcLi i (a, b) t)
    refine h.trans (le_of_eq ?_)
    have hi : ∀ i ∈ (univ : Finset ι), Integrable (fun a => (f (a, b) - cL i (a, b)) ^ 2) (Measure.pi PL) :=
      fun i _ => (hb.sub (hb' i)).integrable_sq
    exact (integral_finsetSum _ hi).symm
  -- the `R`-block, through the partial integral
  have hR : V (Measure.pi PR) (fun b => ∫ a, f (a, b) ∂(Measure.pi PL)) ≤
      ∑ j, ∫ w, (f w - cR j w) ^ 2 ∂((Measure.pi PL).prod (Measure.pi PR)) := by
    have hφ := (memLp_integral_fst hf).1
    have hc' : ∀ j, MemLp (fun b => ∫ a, cR j (a, b) ∂(Measure.pi PL)) 2 (Measure.pi PR) :=
      fun j => (memLp_integral_fst (hcR j)).1
    have h := efron_stein_ni PR (fun b => ∫ a, f (a, b) ∂(Measure.pi PL))
      (fun j b => ∫ a, cR j (a, b) ∂(Measure.pi PL)) hφ hc'
      (fun j b t => by congr 1; funext a; exact hcRi j (a, b) t)
    refine h.trans (Finset.sum_le_sum fun j _ => ?_)
    refine le_trans (le_of_eq ?_) (integral_sq_partial_le (hf.sub (hcR j)))
    refine integral_congr_ae ?_
    filter_upwards [ae_memLp_slice hf, ae_memLp_slice (hcR j)] with b hb hb'
    rw [integral_sub (hb.integrable one_le_two) (hb'.integrable one_le_two)]
  linarith

end TwoNI

end FrozenCGMT.Annealed.ES
