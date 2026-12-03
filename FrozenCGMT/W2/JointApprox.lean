/-
**Test functions of `(ξ, y)`: reduction to products.** The tents `ψ_c` of the partition of unity are Lipschitz
(`lipschitz_pou`), and a bounded `h(ξ, y)`, Lipschitz in `y` uniformly in `ξ`, is within `Lδ + M(1 − Σ_c ψ_c(y))`
of `Σ_c ψ_c(y) h(ξ, c)` (`joint_approx`, stated for any two probability measures).
-/
import FrozenCGMT.W2.Wasserstein

open MeasureTheory Filter Topology Finset

set_option linter.unusedSectionVars false

namespace FrozenCGMT.W2

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma tent_lip {δ : ℝ} (hδ : 0 < δ) (c x y : E) : |tent δ c x - tent δ c y| ≤ 2 / δ * dist x y := by
  unfold tent
  rw [abs_sub_comm]
  calc |max 0 (min 1 (2 - 2 * dist y c / δ)) - max 0 (min 1 (2 - 2 * dist x c / δ))| ≤
        max |0 - 0| |min 1 (2 - 2 * dist y c / δ) - min 1 (2 - 2 * dist x c / δ)| :=
        abs_max_sub_max_le_max _ _ _ _
    _ ≤ |(2 - 2 * dist y c / δ) - (2 - 2 * dist x c / δ)| := by
        simp only [sub_self, abs_zero]
        refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ le_rfl))
        simp
    _ = 2 / δ * |dist x c - dist y c| := by
        rw [show (2 - 2 * dist y c / δ) - (2 - 2 * dist x c / δ) = 2 / δ * (dist x c - dist y c) by ring,
          abs_mul, abs_of_pos (by positivity)]
    _ ≤ 2 / δ * dist x y := mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) (by positivity)

lemma div_lip {a b A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hb0 : 0 ≤ b) (hbB : b ≤ B) :
    |a / A - b / B| ≤ |a - b| + |A - B| := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have e : a / A - b / B = (a - b) / A + (b / B) * (B - A) / A := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hA0]; exact div_le_self (abs_nonneg _) hA
  · rw [abs_div, abs_of_pos hA0, abs_mul, abs_of_nonneg (div_nonneg hb0 hB0.le), abs_sub_comm]
    have : b / B ≤ 1 := (div_le_one hB0).2 hbB
    calc b / B * |A - B| / A ≤ 1 * |A - B| / A := by gcongr
      _ ≤ |A - B| := by rw [one_mul]; exact div_le_self (abs_nonneg _) hA

lemma pou_lip (t : Finset E) {δ : ℝ} (hδ : 0 < δ) (c : t) (x y : E) :
    |pou t δ c x - pou t δ c y| ≤ ((t.card + 1) * (2 / δ)) * dist x y := by
  unfold pou
  have hS : |max 1 (∑ c' : t, tent δ (c' : E) x) - max 1 (∑ c' : t, tent δ (c' : E) y)| ≤
      t.card * (2 / δ * dist x y) := by
    calc _ ≤ max |1 - 1| |∑ c' : t, tent δ (c' : E) x - ∑ c' : t, tent δ (c' : E) y| :=
          abs_max_sub_max_le_max _ _ _ _
      _ ≤ |∑ c' : t, tent δ (c' : E) x - ∑ c' : t, tent δ (c' : E) y| := by simp
      _ = |∑ c' : t, (tent δ (c' : E) x - tent δ (c' : E) y)| := by rw [sum_sub_distrib]
      _ ≤ ∑ c' : t, |tent δ (c' : E) x - tent δ (c' : E) y| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c' : t, 2 / δ * dist x y := sum_le_sum fun c' _ => tent_lip hδ _ _ _
      _ = _ := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hb : tent δ (c : E) y ≤ max 1 (∑ c' : t, tent δ (c' : E) y) :=
    (tent_le_one _ _ _).trans (le_max_left _ _)
  refine (div_lip (le_max_left _ _) (le_max_left _ _) (tent_nonneg _ _ _) hb).trans ?_
  have := tent_lip hδ (c : E) x y
  nlinarith

lemma lipschitz_pou (t : Finset E) {δ : ℝ} (hδ : 0 < δ) (c : t) :
    LipschitzWith (Real.toNNReal ((t.card + 1) * (2 / δ))) (pou t δ c) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]; exact pou_lip t hδ c x y


section JointApprox

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- **Approximation of a test function of `(ξ, y)` by products** `b_c(ξ)ψ_c(y)`. -/
theorem joint_approx (ν J : Measure (Ξ × E)) [IsProbabilityMeasure ν] [IsProbabilityMeasure J]
    (t : Finset E) {δ : ℝ} (hδ : 0 < δ) {h : Ξ × E → ℝ} (hm : Measurable h) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ q, |h q| ≤ M) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x y y', |h (x, y) - h (x, y')| ≤ L * dist y y') :
    |∫ q, h q ∂ν - ∫ q, h q ∂J| ≤ 2 * (L * δ) + 2 * M * ∫ q, (1 - ∑ c : t, pou t δ c q.2) ∂J +
      2 * M * ∑ c : t, (|∫ q, pou t δ c q.2 ∂ν - ∫ q, pou t δ c q.2 ∂J| +
        |∫ q, (h (q.1, (c : E)) + M) / (2 * M) * pou t δ c q.2 ∂ν -
          ∫ q, (h (q.1, (c : E)) + M) / (2 * M) * pou t δ c q.2 ∂J|) := by
  set S : E → ℝ := fun y => ∑ c : t, pou t δ c y with hSdef
  set b : t → Ξ → ℝ := fun c x => (h (x, (c : E)) + M) / (2 * M) with hbdef
  have hpm : ∀ c : t, Measurable fun q : Ξ × E => pou t δ c q.2 := fun c =>
    (continuous_pou t δ c).measurable.comp measurable_snd
  have hbm : ∀ c : t, Measurable fun q : Ξ × E => b c q.1 := fun c =>
    ((hm.comp (measurable_fst.prodMk measurable_const)).add_const _).div_const _
  have hbp : ∀ c : t, Measurable fun q : Ξ × E => b c q.1 * pou t δ c q.2 := fun c => (hbm c).mul (hpm c)
  have hSm : Measurable fun q : Ξ × E => 1 - S q.2 :=
    measurable_const.sub (Finset.measurable_sum _ fun c _ => hpm c)
  have hb01 : ∀ c x, |b c x| ≤ 1 := fun c x => by
    have := abs_le.1 (hM (x, (c : E)))
    rw [abs_le]; constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  have hpb : ∀ c y, |pou t δ c y| ≤ 1 := fun c y => by
    rw [abs_of_nonneg (pou_nonneg t δ c y)]; exact pou_le_one t δ c y
  have hS01 : ∀ y, 0 ≤ 1 - S y ∧ 1 - S y ≤ 1 := fun y =>
    ⟨sub_nonneg.2 (sum_pou_le_one t δ y), by linarith [sum_nonneg fun c (_ : c ∈ univ) => pou_nonneg t δ c y]⟩
  set r : Ξ × E → ℝ := fun q => h q - ∑ c : t, (2 * M * (b c q.1 * pou t δ c q.2) - M * pou t δ c q.2)
    with hrdef
  have hrm : Measurable r := hm.sub (Finset.measurable_sum _ fun c _ =>
    ((hbp c).const_mul _).sub ((hpm c).const_mul _))
  have hr : ∀ q, |r q| ≤ L * δ + M * (1 - S q.2) := fun q => by
    have e : r q = h q * (1 - S q.2) + ∑ c : t, pou t δ c q.2 * (h q - h (q.1, (c : E))) := by
      simp only [hrdef, hSdef, hbdef, mul_sub, Finset.mul_sum, mul_one]
      have e1 : ∀ c : t, 2 * M * ((h (q.1, (c : E)) + M) / (2 * M) * pou t δ c q.2) - M * pou t δ c q.2 =
          pou t δ c q.2 * h (q.1, (c : E)) := fun c => by field_simp; ring
      simp_rw [e1, Finset.sum_sub_distrib]
      simp_rw [mul_comm (h q)]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 : |h q * (1 - S q.2)| ≤ M * (1 - S q.2) := by
      rw [abs_mul, abs_of_nonneg (hS01 q.2).1]
      exact mul_le_mul_of_nonneg_right (hM q) (hS01 q.2).1
    have h2 : |∑ c : t, pou t δ c q.2 * (h q - h (q.1, (c : E)))| ≤ L * δ := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ c : t, |pou t δ c q.2 * (h q - h (q.1, (c : E)))| ≤ ∑ c : t, pou t δ c q.2 * (L * δ) :=
            sum_le_sum fun c _ => by
              rw [abs_mul, abs_of_nonneg (pou_nonneg t δ c q.2)]
              by_cases hc : pou t δ c q.2 = 0
              · simp [hc]
              · refine mul_le_mul_of_nonneg_left ?_ (pou_nonneg t δ c q.2)
                have hd := dist_lt_of_pou_ne t hδ hc
                calc |h q - h (q.1, (c : E))| = |h (q.1, q.2) - h (q.1, (c : E))| := rfl
                  _ ≤ L * dist q.2 (c : E) := hL _ _ _
                  _ ≤ L * δ := mul_le_mul_of_nonneg_left hd.le hL0
        _ = S q.2 * (L * δ) := by rw [← Finset.sum_mul]
        _ ≤ 1 * (L * δ) := mul_le_mul_of_nonneg_right (sum_pou_le_one t δ q.2) (by positivity)
        _ = L * δ := one_mul _
    linarith
  have hint : ∀ (ρ : Measure (Ξ × E)) [IsProbabilityMeasure ρ] (f : Ξ × E → ℝ), Measurable f →
      ∀ C, (∀ q, |f q| ≤ C) → Integrable f ρ := fun ρ _ f hf C hC =>
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs]; exact hC q)
  have hbpi : ∀ (ρ : Measure (Ξ × E)) [IsProbabilityMeasure ρ] (c : t),
      Integrable (fun q => b c q.1 * pou t δ c q.2) ρ := fun ρ _ c =>
    hint ρ _ (hbp c) 1 fun q => by
      rw [abs_mul]
      calc |b c q.1| * |pou t δ c q.2| ≤ 1 * 1 :=
            mul_le_mul (hb01 c q.1) (hpb c q.2) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hpi : ∀ (ρ : Measure (Ξ × E)) [IsProbabilityMeasure ρ] (c : t),
      Integrable (fun q : Ξ × E => pou t δ c q.2) ρ := fun ρ _ c => hint ρ _ (hpm c) 1 fun q => hpb c q.2
  have hSi : ∀ (ρ : Measure (Ξ × E)) [IsProbabilityMeasure ρ],
      Integrable (fun q : Ξ × E => 1 - S q.2) ρ := fun ρ _ => hint ρ _ hSm 1 fun q => by
    rw [abs_of_nonneg (hS01 q.2).1]; exact (hS01 q.2).2
  have hri : ∀ (ρ : Measure (Ξ × E)) [IsProbabilityMeasure ρ], Integrable r ρ := fun ρ _ =>
    hint ρ _ hrm (L * δ + M) fun q => (hr q).trans (by nlinarith [(hS01 q.2).2])
  have hdec : ∀ (ρ : Measure (Ξ × E)) [IsProbabilityMeasure ρ], ∫ q, h q ∂ρ = ∫ q, r q ∂ρ +
      ∑ c : t, (2 * M * ∫ q, b c q.1 * pou t δ c q.2 ∂ρ - M * ∫ q, pou t δ c q.2 ∂ρ) := fun ρ _ => by
    have hA : ∀ c : t, Integrable (fun q => 2 * M * (b c q.1 * pou t δ c q.2) - M * pou t δ c q.2) ρ :=
      fun c => ((hbpi ρ c).const_mul _).sub ((hpi ρ c).const_mul _)
    have e : (fun q => h q) = fun q => r q +
        ∑ c : t, (2 * M * (b c q.1 * pou t δ c q.2) - M * pou t δ c q.2) := by
      funext q; simp only [hrdef]; ring
    rw [e, integral_add (hri ρ) (integrable_finsetSum _ fun c _ => hA c), integral_finsetSum _ fun c _ => hA c]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_sub ((hbpi ρ c).const_mul _) ((hpi ρ c).const_mul _), integral_const_mul, integral_const_mul]
  have hrb : ∀ (ρ : Measure (Ξ × E)) [IsProbabilityMeasure ρ],
      |∫ q, r q ∂ρ| ≤ L * δ + M * ∫ q, (1 - S q.2) ∂ρ := fun ρ _ => by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ q, |r q| ∂ρ ≤ ∫ q, (L * δ + M * (1 - S q.2)) ∂ρ :=
          integral_mono (hri ρ).abs ((integrable_const _).add ((hSi ρ).const_mul _)) hr
      _ = L * δ + M * ∫ q, (1 - S q.2) ∂ρ := by
          rw [integral_add (integrable_const _) ((hSi ρ).const_mul _)]
          congr 1
          · simp
          · exact integral_const_mul _ _
  have hSint : ∀ (ρ : Measure (Ξ × E)) [IsProbabilityMeasure ρ],
      ∫ q, (1 - S q.2) ∂ρ = 1 - ∑ c : t, ∫ q, pou t δ c q.2 ∂ρ := fun ρ _ => by
    rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun c _ => hpi ρ c),
      integral_finsetSum _ fun c _ => hpi ρ c]
    simp
  set Dp : t → ℝ := fun c => ∫ q, pou t δ c q.2 ∂ν - ∫ q, pou t δ c q.2 ∂J
  set Db : t → ℝ := fun c => ∫ q, b c q.1 * pou t δ c q.2 ∂ν - ∫ q, b c q.1 * pou t δ c q.2 ∂J
  have hsum1 : |∑ c : t, ((2 * M * ∫ q, b c q.1 * pou t δ c q.2 ∂ν - M * ∫ q, pou t δ c q.2 ∂ν) -
      (2 * M * ∫ q, b c q.1 * pou t δ c q.2 ∂J - M * ∫ q, pou t δ c q.2 ∂J))| ≤
      2 * M * ∑ c : t, |Db c| + M * ∑ c : t, |Dp c| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    have e : (2 * M * ∫ q, b c q.1 * pou t δ c q.2 ∂ν - M * ∫ q, pou t δ c q.2 ∂ν) -
        (2 * M * ∫ q, b c q.1 * pou t δ c q.2 ∂J - M * ∫ q, pou t δ c q.2 ∂J) =
        2 * M * Db c - M * Dp c := by simp only [Db, Dp]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hM0]
  have hsum2 : -∑ c : t, |Dp c| ≤ ∑ c : t, Dp c := neg_le_of_abs_le (abs_sum_le_sum_abs _ _)
  have hSD : ∫ q, (1 - S q.2) ∂ν = ∫ q, (1 - S q.2) ∂J - ∑ c : t, Dp c := by
    rw [hSint ν, hSint J]; simp only [Dp, Finset.sum_sub_distrib]; ring
  have hν := hrb ν
  have hJ := hrb J
  have hdiff : ∫ q, h q ∂ν - ∫ q, h q ∂J = (∫ q, r q ∂ν - ∫ q, r q ∂J) +
      ∑ c : t, ((2 * M * ∫ q, b c q.1 * pou t δ c q.2 ∂ν - M * ∫ q, pou t δ c q.2 ∂ν) -
        (2 * M * ∫ q, b c q.1 * pou t δ c q.2 ∂J - M * ∫ q, pou t δ c q.2 ∂J)) := by
    rw [hdec ν, hdec J]; simp only [Finset.sum_sub_distrib]; ring
  have hfin : 2 * M * ∑ c : t, (|Dp c| + |Db c|) = 2 * M * ∑ c : t, |Dp c| + 2 * M * ∑ c : t, |Db c| := by
    rw [Finset.sum_add_distrib, mul_add]
  show |∫ q, h q ∂ν - ∫ q, h q ∂J| ≤ 2 * (L * δ) + 2 * M * ∫ q, (1 - S q.2) ∂J +
    2 * M * ∑ c : t, (|Dp c| + |Db c|)
  rw [hfin, hdiff]
  have hpos : 0 ≤ ∑ c : t, |Dp c| := sum_nonneg fun c _ => abs_nonneg _
  have h3 := abs_add_le (∫ q, r q ∂ν - ∫ q, r q ∂J) (∑ c : t, ((2 * M * ∫ q, b c q.1 * pou t δ c q.2 ∂ν -
    M * ∫ q, pou t δ c q.2 ∂ν) - (2 * M * ∫ q, b c q.1 * pou t δ c q.2 ∂J - M * ∫ q, pou t δ c q.2 ∂J)))
  have h4 := abs_sub (∫ q, r q ∂ν) (∫ q, r q ∂J)
  rw [hSD] at hν
  nlinarith

end JointApprox

end FrozenCGMT.W2
