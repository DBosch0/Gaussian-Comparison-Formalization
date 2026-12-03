/-
**Propagation of chaos for two exchangeable families** (`cor:chaos`, jointly for `L`- and `R`-rows).

`Y_n = (Y_i)_{i ∈ ι_n}` and `Z_n = (Z_j)_{j ∈ κ_n}` are jointly exchangeable: the law of `(Y ∘ σ, Z ∘ τ)` is that of
`(Y, Z)` for all permutations `σ, τ` (`Exch2`). If the empirical laws of `Y` and of `Z` converge in probability on the
test functions, then `E Π_j φ_j(Y_{e j}) Π_k ψ_k(Z_{e' k}) → Π_j ∫φ_j dμ · Π_k ∫ψ_k dν` (`chaos2`). The proof is that of
`chaos` for each family (averages over injective tuples), with the products of empirical averages of both families
handled together as one vector indexed by `Fin (m + m')`. With complex exponentials (`chaos2C`) and Lévy's continuity
theorem, the joint law of `(Y_{e 1}, …, Y_{e m}, Z_{e' 1}, …, Z_{e' m'})` converges weakly to `μ^{⊗m} ⊗ ν^{⊗m'}`
(`chaos2_weak`), and `chaos2_aecont` extends this to bounded a.e.-continuous test functions.
-/
import FrozenCGMT.W2.ChaosGen

open MeasureTheory Filter Topology Finset Complex WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.W2

section Exch2

variable {α β S T Ω : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Ω]

/-- **Joint exchangeability of two families.** -/
def Exch2 (P : Measure Ω) (Y : Ω → α → S) (Z : Ω → β → T) : Prop :=
  ∀ (σ : Equiv.Perm α) (τ : Equiv.Perm β),
    P.map (fun ω => (Y ω ∘ σ, Z ω ∘ τ)) = P.map (fun ω => (Y ω, Z ω))

theorem exch2_integral {P : Measure Ω} {Y : Ω → α → S} {Z : Ω → β → T} (hY : ∀ i, Measurable fun ω => Y ω i)
    (hZ : ∀ j, Measurable fun ω => Z ω j) (hex : Exch2 P Y Z) {m m' : ℕ} (φ : Fin m → S → ℝ)
    (ψ : Fin m' → T → ℝ) (hφ : ∀ j, Measurable (φ j)) (hψ : ∀ k, Measurable (ψ k))
    {f g : Fin m → α} {f' g' : Fin m' → β} (hf : Function.Injective f) (hg : Function.Injective g)
    (hf' : Function.Injective f') (hg' : Function.Injective g') :
    ∫ ω, (∏ j, φ j (Y ω (f j))) * ∏ k, ψ k (Z ω (f' k)) ∂P =
      ∫ ω, (∏ j, φ j (Y ω (g j))) * ∏ k, ψ k (Z ω (g' k)) ∂P := by
  obtain ⟨σ, hσ⟩ := exists_perm_comp hf hg
  obtain ⟨τ, hτ⟩ := exists_perm_comp hf' hg'
  have hYZ : Measurable fun ω => (Y ω, Z ω) := (measurable_pi_iff.2 hY).prodMk (measurable_pi_iff.2 hZ)
  have hYZσ : Measurable fun ω => (Y ω ∘ σ, Z ω ∘ τ) :=
    (measurable_pi_iff.2 fun i => hY (σ i)).prodMk (measurable_pi_iff.2 fun j => hZ (τ j))
  set Fn : (α → S) × (β → T) → ℝ := fun yz => (∏ j, φ j (yz.1 (f j))) * ∏ k, ψ k (yz.2 (f' k))
  have hF : Measurable Fn :=
    (Finset.measurable_prod _ fun j _ => (hφ j).comp ((measurable_pi_apply _).comp measurable_fst)).mul
      (Finset.measurable_prod _ fun k _ => (hψ k).comp ((measurable_pi_apply _).comp measurable_snd))
  have h1 : ∫ ω, Fn (Y ω ∘ σ, Z ω ∘ τ) ∂P = ∫ ω, Fn (Y ω, Z ω) ∂P := by
    rw [← integral_map hYZσ.aemeasurable hF.aestronglyMeasurable, hex σ τ,
      integral_map hYZ.aemeasurable hF.aestronglyMeasurable]
  simp only [Fn, Function.comp, hσ, hτ] at h1
  exact h1.symm

end Exch2

section Chaos2

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}

/-- Products of coordinates converging in probability converge in probability. -/
lemma tendstoP_prod (hP : ∀ n, IsProbabilityMeasure (P n)) {m : ℕ} (a : ∀ n, Ω n → Fin m → ℝ)
    (b : Fin m → ℝ) {M : ℝ} (hM : 1 ≤ M) (hab : ∀ n ω j, |a n ω j| ≤ M) (hbb : ∀ j, |b j| ≤ M)
    (hj : ∀ j, ∀ t : ℝ, 0 < t → Tendsto (fun n => P n {ω | t ≤ |a n ω j - b j|}) atTop (𝓝 0)) :
    ∀ t : ℝ, 0 < t → Tendsto (fun n => P n {ω | t ≤ |∏ j, a n ω j - ∏ j, b j|}) atTop (𝓝 0) := by
  intro t ht
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, sub_self, abs_zero]
    have : ∀ n, {ω : Ω n | t ≤ (0:ℝ)} = ∅ := fun n =>
      Set.eq_empty_of_forall_notMem fun ω h => absurd h (not_le.2 ht)
    simp [this]
  set τ := t / (m * M ^ m)
  have hτ : 0 < τ := by have : (0:ℝ) < M := by linarith
                        positivity
  have hsub : ∀ n, {ω | t ≤ |∏ j, a n ω j - ∏ j, b j|} ⊆ ⋃ j, {ω | τ ≤ |a n ω j - b j|} := fun n ω hω => by
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hc
    have hs : ∑ j, |a n ω j - b j| < ∑ _j : Fin m, τ :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, mem_univ _⟩ fun j _ => hc j
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hp := abs_prod_sub_prod_le (a n ω) b hM (hab n ω) hbb
    have hMp : 0 < M ^ m := pow_pos (by linarith) m
    have : (m : ℝ) * τ * M ^ m = t := by simp only [τ]; field_simp
    nlinarith
  have hsum : Tendsto (fun n => ∑ j, P n {ω | τ ≤ |a n ω j - b j|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (univ : Finset (Fin m)) fun j _ => hj j τ hτ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
    fun n => (measure_mono (hsub n)).trans (measure_iUnion_fintype_le _ _)

lemma abs_integral_le_of_bound {X : Type*} [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
    {h : X → ℝ} (hm : Measurable h) {M : ℝ} (hb : ∀ x, |h x| ≤ M) : |∫ x, h x ∂ρ| ≤ M := by
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ x, |h x| ∂ρ ≤ ∫ _x, M ∂ρ :=
        integral_mono ((integrable_const M).mono' hm.aestronglyMeasurable
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)).abs (integrable_const _) hb
    _ = M := by simp

lemma abs_avg_inj_le {α S : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : m ≤ Fintype.card α)
    (y : α → S) (φ : Fin m → S → ℝ) {M : ℝ} (hM : ∀ j x, |φ j x| ≤ M) :
    |((Fintype.card α).descFactorial m : ℝ)⁻¹ * ∑ f ∈ injF m, ∏ j, φ j (y (f j))| ≤ M ^ m := by
  have hD : (0:ℝ) < (Fintype.card α).descFactorial m := by exact_mod_cast Nat.descFactorial_pos.2 hm
  rw [abs_mul, abs_of_pos (inv_pos.2 hD)]
  have : |∑ f ∈ injF m, ∏ j, φ j (y (f j))| ≤ ((Fintype.card α).descFactorial m : ℝ) * M ^ m := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ f ∈ injF m, |∏ j, φ j (y (f j))| ≤ ∑ _f ∈ injF (α := α) m, M ^ m :=
          sum_le_sum fun f _ => abs_prod_le _ fun j => hM j _
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_injF]
  rw [inv_mul_le_iff₀ hD]; exact this

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSingletonClass S] [MeasurableSingletonClass T]
  {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
  [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (κ n)]

/-- **Product chaos for two jointly exchangeable families.** -/
theorem chaos2 (hP : ∀ n, IsProbabilityMeasure (P n)) (Y : ∀ n, Ω n → ι n → S) (Z : ∀ n, Ω n → κ n → T)
    (hY : ∀ n i, Measurable fun ω => Y n ω i) (hZ : ∀ n j, Measurable fun ω => Z n ω j)
    (hex : ∀ n, Exch2 (P n) (Y n) (Z n))
    (hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop)
    (hp : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) atTop atTop)
    {μ : Measure S} [IsProbabilityMeasure μ] {ν : Measure T} [IsProbabilityMeasure ν] {m m' : ℕ}
    (φ : Fin m → S → ℝ) (ψ : Fin m' → T → ℝ) (hφ : ∀ j, Measurable (φ j)) (hψ : ∀ k, Measurable (ψ k))
    {M : ℝ} (hMφ : ∀ j x, |φ j x| ≤ M) (hMψ : ∀ k x, |ψ k x| ≤ M)
    (hcφ : ∀ j, ConvP P (fun n ω => Bridge.empM (Y n ω)) μ (φ j))
    (hcψ : ∀ k, ConvP P (fun n ω => Bridge.empM (Z n ω)) ν (ψ k))
    (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n)) :
    Tendsto (fun n => ∫ ω, (∏ j, φ j (Y n ω (e n j))) * ∏ k, ψ k (Z n ω (e' n k)) ∂(P n)) atTop
      (𝓝 ((∏ j, ∫ x, φ j x ∂μ) * ∏ k, ∫ x, ψ k x ∂ν)) := by
  set M' := max M 1
  have hM' : 1 ≤ M' := le_max_right _ _
  have hM'0 : 0 ≤ M' := by linarith
  have hφ' : ∀ j x, |φ j x| ≤ M' := fun j x => (hMφ j x).trans (le_max_left _ _)
  have hψ' : ∀ k x, |ψ k x| ≤ M' := fun k x => (hMψ k x).trans (le_max_left _ _)
  set b : Fin m → ℝ := fun j => ∫ x, φ j x ∂μ
  set d : Fin m' → ℝ := fun k => ∫ x, ψ k x ∂ν
  set nn : ℕ → ℕ := fun n => Fintype.card (ι n)
  set pp : ℕ → ℕ := fun n => Fintype.card (κ n)
  set a : ∀ n, Ω n → Fin m → ℝ := fun n ω j => (nn n : ℝ)⁻¹ * ∑ i, φ j (Y n ω i)
  set c : ∀ n, Ω n → Fin m' → ℝ := fun n ω k => (pp n : ℝ)⁻¹ * ∑ i, ψ k (Z n ω i)
  have ha_eq : ∀ n ω j, a n ω j = ∫ x, φ j x ∂(Bridge.empM (Y n ω)) := fun n ω j => by
    rw [Bridge.integral_empM]
  have hc_eq : ∀ n ω k, c n ω k = ∫ x, ψ k x ∂(Bridge.empM (Z n ω)) := fun n ω k => by
    rw [Bridge.integral_empM]
  have hab : ∀ n ω j, |a n ω j| ≤ M' := fun n ω j => by
    rw [ha_eq]; haveI := Bridge.empM_prob (Y n ω); exact abs_integral_le_of_bound _ (hφ j) (hφ' j)
  have hcb : ∀ n ω k, |c n ω k| ≤ M' := fun n ω k => by
    rw [hc_eq]; haveI := Bridge.empM_prob (Z n ω); exact abs_integral_le_of_bound _ (hψ k) (hψ' k)
  have hbb : ∀ j, |b j| ≤ M' := fun j => abs_integral_le_of_bound μ (hφ j) (hφ' j)
  have hdb : ∀ k, |d k| ≤ M' := fun k => abs_integral_le_of_bound ν (hψ k) (hψ' k)
  have ham : ∀ n j, Measurable fun ω => a n ω j := fun n j =>
    (Finset.measurable_sum _ fun i _ => (hφ j).comp (hY n i)).const_mul _
  have hcm : ∀ n k, Measurable fun ω => c n ω k := fun n k =>
    (Finset.measurable_sum _ fun i _ => (hψ k).comp (hZ n i)).const_mul _
  -- the combined vector of empirical averages
  set u : ∀ n, Ω n → Fin (m + m') → ℝ := fun n ω => Fin.append (a n ω) (c n ω)
  set u0 : Fin (m + m') → ℝ := Fin.append b d
  have hub : ∀ n ω r, |u n ω r| ≤ M' := fun n ω r => by
    refine Fin.addCases (fun j => ?_) (fun k => ?_) r
    · simp only [u, Fin.append_left]; exact hab n ω j
    · simp only [u, Fin.append_right]; exact hcb n ω k
  have hu0b : ∀ r, |u0 r| ≤ M' := fun r => by
    refine Fin.addCases (fun j => ?_) (fun k => ?_) r
    · simp only [u0, Fin.append_left]; exact hbb j
    · simp only [u0, Fin.append_right]; exact hdb k
  have huj : ∀ r, ∀ t : ℝ, 0 < t → Tendsto (fun n => P n {ω | t ≤ |u n ω r - u0 r|}) atTop (𝓝 0) := by
    intro r
    refine Fin.addCases (fun j => ?_) (fun k => ?_) r
    · intro t ht
      simp only [u, u0, Fin.append_left]
      have := hcφ j t ht
      simpa only [← ha_eq] using this
    · intro t ht
      simp only [u, u0, Fin.append_right]
      have := hcψ k t ht
      simpa only [← hc_eq] using this
  have hprod : ∀ n ω, ∏ r, u n ω r = (∏ j, a n ω j) * ∏ k, c n ω k := fun n ω => by
    rw [Fin.prod_univ_add]; simp [u]
  have hprod0 : ∏ r, u0 r = (∏ j, b j) * ∏ k, d k := by
    rw [Fin.prod_univ_add]; simp [u0]
  set W : ∀ n, Ω n → ℝ := fun n ω => (∏ j, a n ω j) * (∏ k, c n ω k) - (∏ j, b j) * ∏ k, d k
  have hWm : ∀ n, Measurable (W n) := fun n =>
    ((Finset.measurable_prod _ fun j _ => ham n j).mul (Finset.measurable_prod _ fun k _ => hcm n k)).sub_const _
  have hWb : ∀ n ω, |W n ω| ≤ 2 * M' ^ (m + m') := fun n ω => by
    have h1 := abs_prod_le (u n ω) (hub n ω)
    have h2 := abs_prod_le u0 hu0b
    rw [hprod] at h1; rw [hprod0] at h2
    exact (abs_sub _ _).trans (by linarith)
  have hWp : ∀ t : ℝ, 0 < t → Tendsto (fun n => P n {ω | t ≤ |W n ω|}) atTop (𝓝 0) := by
    intro t ht
    have := tendstoP_prod hP u u0 hM' hub hu0b huj t ht
    simpa only [hprod, hprod0] using this
  have hL1 := tendsto_integral_abs hP W hWm hWb hWp
  -- averages over injective tuples
  set GY : ∀ n, Ω n → ℝ := fun n ω =>
    ((nn n).descFactorial m : ℝ)⁻¹ * ∑ f ∈ injF m, ∏ j, φ j (Y n ω (f j))
  set GZ : ∀ n, Ω n → ℝ := fun n ω =>
    ((pp n).descFactorial m' : ℝ)⁻¹ * ∑ f ∈ injF m', ∏ k, ψ k (Z n ω (f k))
  have hTi : ∀ n (f : Fin m → ι n) (f' : Fin m' → κ n),
      Integrable (fun ω => (∏ j, φ j (Y n ω (f j))) * ∏ k, ψ k (Z n ω (f' k))) (P n) := fun n f f' => by
    haveI := hP n
    refine (integrable_const (M' ^ m * M' ^ m')).mono'
      ((Finset.measurable_prod _ fun j _ => (hφ j).comp (hY n (f j))).mul
        (Finset.measurable_prod _ fun k _ => (hψ k).comp (hZ n (f' k)))).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_prod_le _ fun j => hφ' j _) (abs_prod_le _ fun k => hψ' k _) (abs_nonneg _)
      (pow_nonneg hM'0 _)
  have hG : ∀ n, m ≤ nn n → m' ≤ pp n → ∫ ω, GY n ω * GZ n ω ∂(P n) =
      ∫ ω, (∏ j, φ j (Y n ω (e n j))) * ∏ k, ψ k (Z n ω (e' n k)) ∂(P n) := fun n hmn hmp => by
    have hD : ((nn n).descFactorial m : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.2 hmn).ne'
    have hD' : ((pp n).descFactorial m' : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.2 hmp).ne'
    have hexp : ∀ ω, GY n ω * GZ n ω = (((nn n).descFactorial m : ℝ)⁻¹ * ((pp n).descFactorial m' : ℝ)⁻¹) *
        ∑ f ∈ injF m, ∑ f' ∈ injF m', (∏ j, φ j (Y n ω (f j))) * ∏ k, ψ k (Z n ω (f' k)) := fun ω => by
      simp only [GY, GZ]; rw [← Finset.sum_mul_sum]; ring
    simp_rw [hexp]
    rw [integral_const_mul, integral_finsetSum _ fun f _ => integrable_finsetSum _ fun f' _ => hTi n f f']
    have hc : ∀ f ∈ injF (α := ι n) m, ∫ ω, ∑ f' ∈ injF m', (∏ j, φ j (Y n ω (f j))) *
        ∏ k, ψ k (Z n ω (f' k)) ∂(P n) = ∑ _f' ∈ injF (α := κ n) m',
          ∫ ω, (∏ j, φ j (Y n ω (e n j))) * ∏ k, ψ k (Z n ω (e' n k)) ∂(P n) := fun f hf => by
      rw [integral_finsetSum _ fun f' _ => hTi n f f']
      exact sum_congr rfl fun f' hf' => exch2_integral (hY n) (hZ n) (hex n) φ ψ hφ hψ
        (Finset.mem_filter.1 hf).2 (he n) (Finset.mem_filter.1 hf').2 (he' n)
    rw [sum_congr rfl hc, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_injF, card_injF]
    field_simp
    rfl
  have hgap : ∀ n, m ≤ nn n → m' ≤ pp n → ∀ ω, |GY n ω * GZ n ω - (∏ j, a n ω j) * ∏ k, c n ω k| ≤
      M' ^ m * (2 * M' ^ m' * (1 - ((pp n).descFactorial m' : ℝ) / (pp n : ℝ) ^ m')) +
        2 * M' ^ m * (1 - ((nn n).descFactorial m : ℝ) / (nn n : ℝ) ^ m) * M' ^ m' := by
    intro n hmn hmp ω
    have g1 := avg_inj_close hmn (Y n ω) φ hM'0 hφ'
    have g2 := avg_inj_close hmp (Z n ω) ψ hM'0 hψ'
    have b1 := abs_avg_inj_le hmn (Y n ω) φ hφ'
    have b2 := abs_prod_le (c n ω) (hcb n ω)
    have e : GY n ω * GZ n ω - (∏ j, a n ω j) * ∏ k, c n ω k =
        GY n ω * (GZ n ω - ∏ k, c n ω k) + (GY n ω - ∏ j, a n ω j) * ∏ k, c n ω k := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul b1 g2 (abs_nonneg _) (pow_nonneg hM'0 _)
    · rw [abs_mul]; exact mul_le_mul g1 b2 (abs_nonneg _) (by have := abs_nonneg (GY n ω - ∏ j, a n ω j); linarith)
  have hrat := tendsto_descFactorial_ratio m (n := nn) hn
  have hrat' := tendsto_descFactorial_ratio m' (n := pp) hp
  have hgap0 : Tendsto (fun n => M' ^ m * (2 * M' ^ m' * (1 - ((pp n).descFactorial m' : ℝ) / (pp n : ℝ) ^ m')) +
        2 * M' ^ m * (1 - ((nn n).descFactorial m : ℝ) / (nn n : ℝ) ^ m) * M' ^ m') atTop (𝓝 0) := by
    have t1 := ((tendsto_const_nhds (x := (1:ℝ))).sub hrat').const_mul (2 * M' ^ m')
    have t2 := ((tendsto_const_nhds (x := (1:ℝ))).sub hrat).const_mul (2 * M' ^ m)
    have := (t1.const_mul (M' ^ m)).add (t2.mul_const (M' ^ m'))
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (by simpa using hgap0.add hL1)
  filter_upwards [hn.eventually_ge_atTop (m : ℝ), hp.eventually_ge_atTop (m' : ℝ)] with n hmn' hmp'
  have hmn : m ≤ nn n := by exact_mod_cast hmn'
  have hmp : m' ≤ pp n := by exact_mod_cast hmp'
  haveI := hP n
  rw [← hG n hmn hmp, Real.norm_eq_abs]
  have iG : Integrable (fun ω => GY n ω * GZ n ω) (P n) := by
    refine (integrable_const (M' ^ m * M' ^ m')).mono'
      (((Finset.measurable_sum _ fun f _ => Finset.measurable_prod _ fun j _ =>
        (hφ j).comp (hY n (f j))).const_mul _).mul ((Finset.measurable_sum _ fun f _ =>
          Finset.measurable_prod _ fun k _ => (hψ k).comp (hZ n (f k))).const_mul _)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_avg_inj_le hmn _ φ hφ') (abs_avg_inj_le hmp _ ψ hψ') (abs_nonneg _)
      (pow_nonneg hM'0 _)
  have iA : Integrable (fun ω => (∏ j, a n ω j) * ∏ k, c n ω k) (P n) := by
    refine (integrable_const (M' ^ m * M' ^ m')).mono'
      ((Finset.measurable_prod _ fun j _ => ham n j).mul
        (Finset.measurable_prod _ fun k _ => hcm n k)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_prod_le _ (hab n ω)) (abs_prod_le _ (hcb n ω)) (abs_nonneg _) (pow_nonneg hM'0 _)
  have e1 : ∫ ω, GY n ω * GZ n ω ∂(P n) - (∏ j, b j) * ∏ k, d k =
      ∫ ω, (GY n ω * GZ n ω - (∏ j, a n ω j) * ∏ k, c n ω k) ∂(P n) + ∫ ω, W n ω ∂(P n) := by
    rw [integral_sub iG iA, integral_sub iA (integrable_const _)]
    simp
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_integral_le_integral_abs))
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |GY n ω * GZ n ω - (∏ j, a n ω j) * ∏ k, c n ω k| ∂(P n) ≤
        ∫ _ω, (M' ^ m * (2 * M' ^ m' * (1 - ((pp n).descFactorial m' : ℝ) / (pp n : ℝ) ^ m')) +
          2 * M' ^ m * (1 - ((nn n).descFactorial m : ℝ) / (nn n : ℝ) ^ m) * M' ^ m') ∂(P n) :=
        integral_mono (iG.sub iA).abs (integrable_const _) (hgap n hmn hmp)
    _ = _ := by simp

end Chaos2

/-! ### Complex test functions and Lévy's theorem -/

section Chaos2C

lemma measurable_phiA {X : Type*} [MeasurableSpace X] {r : ℕ} (A : Finset (Fin r)) {h : Fin r → X → ℂ}
    (hh : ∀ j, Measurable (h j)) (j : Fin r) : Measurable (phiA A h j) := by
  by_cases hj : j ∈ A
  · rw [phiA_mem hj]; exact Complex.measurable_im.comp (hh j)
  · rw [phiA_nmem hj]; exact Complex.measurable_re.comp (hh j)

lemma abs_phiA_le {X : Type*} {r : ℕ} (A : Finset (Fin r)) {h : Fin r → X → ℂ} {M : ℝ}
    (hh : ∀ j x, ‖h j x‖ ≤ M) (j : Fin r) (x : X) : |phiA A h j x| ≤ M := by
  by_cases hj : j ∈ A
  · rw [phiA_mem hj]; exact (abs_im_le_norm _).trans (hh j x)
  · rw [phiA_nmem hj]; exact (abs_re_le_norm _).trans (hh j x)

lemma convP_phiA {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {X : Type*}
    [MeasurableSpace X] {ν : ∀ n, Ω n → Measure X} {μ : Measure X} {r : ℕ} (A : Finset (Fin r))
    {h : Fin r → X → ℂ} (hre : ∀ j, ConvP P ν μ (fun x => (h j x).re))
    (him : ∀ j, ConvP P ν μ (fun x => (h j x).im)) (j : Fin r) : ConvP P ν μ (phiA A h j) := by
  by_cases hj : j ∈ A
  · rw [phiA_mem hj]; exact him j
  · rw [phiA_nmem hj]; exact hre j

lemma prod_int_phiA {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {m : ℕ}
    (f : Fin m → X → ℂ) (hf : ∀ j, Measurable (f j)) {M : ℝ} (hM : ∀ j x, ‖f j x‖ ≤ M) :
    ∏ j, ∫ x, f j x ∂μ = ∑ A ∈ (univ : Finset (Fin m)).powerset, I ^ A.card *
      ((∏ j, ∫ x, phiA A f j x ∂μ : ℝ) : ℂ) := by
  have hfi : ∀ j, Integrable (f j) μ := fun j =>
    (integrable_const M).mono' (hf j).aestronglyMeasurable (ae_of_all _ fun x => hM j x)
  rw [prod_reIm]
  refine sum_congr rfl fun A _ => ?_
  congr 2
  refine Complex.ofReal_injective ?_
  congr 1
  refine prod_congr rfl fun j _ => ?_
  by_cases h : j ∈ A
  · rw [phiA_mem h, if_pos h]; exact (integral_im (hfi j)).symm
  · rw [phiA_nmem h, if_neg h]; exact (integral_re (hfi j)).symm

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSingletonClass S] [MeasurableSingletonClass T]
  {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
  [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (κ n)]

/-- **Product chaos for two families, complex test functions.** -/
theorem chaos2C (hP : ∀ n, IsProbabilityMeasure (P n)) (Y : ∀ n, Ω n → ι n → S) (Z : ∀ n, Ω n → κ n → T)
    (hY : ∀ n i, Measurable fun ω => Y n ω i) (hZ : ∀ n j, Measurable fun ω => Z n ω j)
    (hex : ∀ n, Exch2 (P n) (Y n) (Z n))
    (hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop)
    (hp : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) atTop atTop)
    {μ : Measure S} [IsProbabilityMeasure μ] {ν : Measure T} [IsProbabilityMeasure ν] {m m' : ℕ}
    (f : Fin m → S → ℂ) (g : Fin m' → T → ℂ) (hf : ∀ j, Measurable (f j)) (hg : ∀ k, Measurable (g k))
    {M : ℝ} (hMf : ∀ j x, ‖f j x‖ ≤ M) (hMg : ∀ k x, ‖g k x‖ ≤ M)
    (hfre : ∀ j, ConvP P (fun n ω => Bridge.empM (Y n ω)) μ (fun x => (f j x).re))
    (hfim : ∀ j, ConvP P (fun n ω => Bridge.empM (Y n ω)) μ (fun x => (f j x).im))
    (hgre : ∀ k, ConvP P (fun n ω => Bridge.empM (Z n ω)) ν (fun x => (g k x).re))
    (hgim : ∀ k, ConvP P (fun n ω => Bridge.empM (Z n ω)) ν (fun x => (g k x).im))
    (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n)) :
    Tendsto (fun n => ∫ ω, (∏ j, f j (Y n ω (e n j))) * ∏ k, g k (Z n ω (e' n k)) ∂(P n)) atTop
      (𝓝 ((∏ j, ∫ x, f j x ∂μ) * ∏ k, ∫ x, g k x ∂ν)) := by
  set M' := max M 1
  have hM'0 : 0 ≤ M' := by have := le_max_right M 1; linarith
  have hMf' : ∀ j x, ‖f j x‖ ≤ M' := fun j x => (hMf j x).trans (le_max_left _ _)
  have hMg' : ∀ k x, ‖g k x‖ ≤ M' := fun k x => (hMg k x).trans (le_max_left _ _)
  have hT : ∀ A B, Tendsto (fun n => ∫ ω, (∏ j, phiA A f j (Y n ω (e n j))) *
      ∏ k, phiA B g k (Z n ω (e' n k)) ∂(P n)) atTop
      (𝓝 ((∏ j, ∫ x, phiA A f j x ∂μ) * ∏ k, ∫ x, phiA B g k x ∂ν)) := fun A B =>
    chaos2 hP Y Z hY hZ hex hn hp (phiA A f) (phiA B g) (measurable_phiA A hf) (measurable_phiA B hg)
      (abs_phiA_le A hMf') (abs_phiA_le B hMg') (convP_phiA A hfre hfim) (convP_phiA B hgre hgim)
      e he e' he'
  have hTi : ∀ n (A : Finset (Fin m)) (B : Finset (Fin m')), Integrable (fun ω =>
      (∏ j, phiA A f j (Y n ω (e n j))) * ∏ k, phiA B g k (Z n ω (e' n k))) (P n) := fun n A B => by
    haveI := hP n
    refine (integrable_const (M' ^ m * M' ^ m')).mono'
      ((Finset.measurable_prod _ fun j _ => (measurable_phiA A hf j).comp (hY n (e n j))).mul
        (Finset.measurable_prod _ fun k _ => (measurable_phiA B hg k).comp (hZ n (e' n k)))).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_prod_le _ fun j => abs_phiA_le A hMf' j _)
      (abs_prod_le _ fun k => abs_phiA_le B hMg' k _) (abs_nonneg _) (pow_nonneg hM'0 _)
  have hlhs : ∀ n, ∫ ω, (∏ j, f j (Y n ω (e n j))) * ∏ k, g k (Z n ω (e' n k)) ∂(P n) =
      ∑ A ∈ (univ : Finset (Fin m)).powerset, ∑ B ∈ (univ : Finset (Fin m')).powerset,
        I ^ A.card * I ^ B.card * ((∫ ω, (∏ j, phiA A f j (Y n ω (e n j))) *
          ∏ k, phiA B g k (Z n ω (e' n k)) ∂(P n) : ℝ) : ℂ) := fun n => by
    have hpt : ∀ ω, (∏ j, f j (Y n ω (e n j))) * ∏ k, g k (Z n ω (e' n k)) =
        ∑ A ∈ (univ : Finset (Fin m)).powerset, ∑ B ∈ (univ : Finset (Fin m')).powerset,
          I ^ A.card * I ^ B.card * (((∏ j, phiA A f j (Y n ω (e n j))) *
            ∏ k, phiA B g k (Z n ω (e' n k)) : ℝ) : ℂ) := fun ω => by
      rw [prod_phiA f (fun j => Y n ω (e n j)), prod_phiA g (fun k => Z n ω (e' n k)), Finset.sum_mul_sum]
      refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
      push_cast; ring
    have hi : ∀ (A : Finset (Fin m)) (B : Finset (Fin m')), Integrable (fun ω => I ^ A.card * I ^ B.card *
        (((∏ j, phiA A f j (Y n ω (e n j))) * ∏ k, phiA B g k (Z n ω (e' n k)) : ℝ) : ℂ)) (P n) :=
      fun A B => ((hTi n A B).ofReal (𝕜 := ℂ)).const_mul _
    rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ fun A _ =>
      integrable_finsetSum _ fun B _ => hi A B]
    refine sum_congr rfl fun A _ => ?_
    rw [integral_finsetSum _ fun B _ => hi A B]
    refine sum_congr rfl fun B _ => ?_
    rw [integral_const_mul, integral_complex_ofReal]
  have hrhs : (∏ j, ∫ x, f j x ∂μ) * ∏ k, ∫ x, g k x ∂ν =
      ∑ A ∈ (univ : Finset (Fin m)).powerset, ∑ B ∈ (univ : Finset (Fin m')).powerset,
        I ^ A.card * I ^ B.card * (((∏ j, ∫ x, phiA A f j x ∂μ) * ∏ k, ∫ x, phiA B g k x ∂ν : ℝ) : ℂ) := by
    rw [prod_int_phiA f hf hMf', prod_int_phiA g hg hMg', Finset.sum_mul_sum]
    refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
    push_cast; ring
  rw [hrhs]
  refine Tendsto.congr (fun n => (hlhs n).symm) ?_
  exact tendsto_finsetSum _ fun A _ => tendsto_finsetSum _ fun B _ =>
    ((Complex.continuous_ofReal.tendsto _).comp (hT A B)).const_mul _

end Chaos2C

/-! ### The joint law of `m` rows of each family -/

section Levy2

variable {EL ER : Type*} [NormedAddCommGroup EL] [InnerProductSpace ℝ EL] [FiniteDimensional ℝ EL]
  [MeasurableSpace EL] [BorelSpace EL] [NormedAddCommGroup ER] [InnerProductSpace ℝ ER]
  [FiniteDimensional ℝ ER] [MeasurableSpace ER] [BorelSpace ER]

local notation "TT" m "," m' => WithLp 2 ((PiLp 2 fun _ : Fin m => EL) × (PiLp 2 fun _ : Fin m' => ER))

/-- The joint law of `(y_1, …, y_m, z_1, …, z_{m'})`. -/
noncomputable def tup2Law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m m' : ℕ} (y : Ω → Fin m → EL)
    (z : Ω → Fin m' → ER) : Measure (TT m, m') :=
  P.map fun ω => toLp 2 (toLp 2 (y ω), toLp 2 (z ω))

/-- `μ^{⊗m} ⊗ ν^{⊗m'}`. -/
noncomputable def pi2Law (μ : Measure EL) (ν : Measure ER) (m m' : ℕ) : Measure (TT m, m') :=
  ((piLaw μ m).prod (piLaw ν m')).map (toLp 2)

lemma measurable_tup2 {Ω : Type*} [MeasurableSpace Ω] {m m' : ℕ} {y : Ω → Fin m → EL}
    {z : Ω → Fin m' → ER} (hy : Measurable y) (hz : Measurable z) :
    Measurable fun ω => (toLp 2 (toLp 2 (y ω), toLp 2 (z ω)) : TT m, m') :=
  (WithLp.measurable_toLp 2 _).comp (((WithLp.measurable_toLp 2 _).comp hy).prodMk
    ((WithLp.measurable_toLp 2 _).comp hz))

lemma exp_inner_toLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (v : Fin m → E)
    (s : PiLp 2 fun _ : Fin m => E) :
    Complex.exp ((inner ℝ (toLp 2 v : PiLp 2 fun _ : Fin m => E) s : ℝ) * I) = ∏ j, fexp (s j) (v j) := by
  simp only [PiLp.inner_apply, fexp]
  push_cast
  rw [Finset.sum_mul, Complex.exp_sum]

lemma charFun_tup2Law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m m' : ℕ} {y : Ω → Fin m → EL}
    {z : Ω → Fin m' → ER} (hy : Measurable y) (hz : Measurable z) (t : TT m, m') :
    charFun (tup2Law P y z) t =
      ∫ ω, (∏ j, fexp (t.ofLp.1 j) (y ω j)) * ∏ k, fexp (t.ofLp.2 k) (z ω k) ∂P := by
  rw [tup2Law, charFun_apply, integral_map (measurable_tup2 hy hz).aemeasurable
    (by fun_prop : Continuous fun x : TT m, m' => Complex.exp ((inner ℝ x t : ℝ) * I)).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [WithLp.prod_inner_apply]
  push_cast
  rw [add_mul, Complex.exp_add, exp_inner_toLp, exp_inner_toLp]

lemma charFun_pi2Law (μ : Measure EL) [IsProbabilityMeasure μ] (ν : Measure ER) [IsProbabilityMeasure ν]
    {m m' : ℕ} (t : TT m, m') :
    charFun (pi2Law μ ν m m') t = (∏ j, ∫ x, fexp (t.ofLp.1 j) x ∂μ) * ∏ k, ∫ x, fexp (t.ofLp.2 k) x ∂ν := by
  haveI : IsProbabilityMeasure (piLaw μ m) := (piPM μ m).2
  haveI : IsProbabilityMeasure (piLaw ν m') := (piPM ν m').2
  rw [pi2Law, charFun_prod, charFun_piLaw, charFun_piLaw]

noncomputable def tup2PM {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {m m' : ℕ}
    (y : Ω → Fin m → EL) (z : Ω → Fin m' → ER) : ProbabilityMeasure (TT m, m') :=
  ⟨tup2Law P y z, by unfold tup2Law; infer_instance⟩

noncomputable def pi2PM (μ : Measure EL) [IsProbabilityMeasure μ] (ν : Measure ER) [IsProbabilityMeasure ν]
    (m m' : ℕ) : ProbabilityMeasure (TT m, m') :=
  ⟨pi2Law μ ν m m', by
    haveI : IsProbabilityMeasure (piLaw μ m) := (piPM μ m).2
    haveI : IsProbabilityMeasure (piLaw ν m') := (piPM ν m').2
    unfold pi2Law; infer_instance⟩

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
  [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (κ n)]

/-- **The joint law of `m` rows of `Y` and `m'` rows of `Z` converges weakly to `μ^{⊗m} ⊗ ν^{⊗m'}`.** -/
theorem chaos2_weak (hP : ∀ n, IsProbabilityMeasure (P n)) (Y : ∀ n, Ω n → ι n → EL)
    (Z : ∀ n, Ω n → κ n → ER) (hY : ∀ n i, Measurable fun ω => Y n ω i)
    (hZ : ∀ n j, Measurable fun ω => Z n ω j) (hex : ∀ n, Exch2 (P n) (Y n) (Z n))
    (hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop)
    (hp : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) atTop atTop)
    {μ : Measure EL} [IsProbabilityMeasure μ] {ν : Measure ER} [IsProbabilityMeasure ν]
    (hbcY : ∀ (g : EL → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
      ConvP P (fun n ω => Bridge.empM (Y n ω)) μ g)
    (hbcZ : ∀ (g : ER → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
      ConvP P (fun n ω => Bridge.empM (Z n ω)) ν g)
    {m m' : ℕ} (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n)) :
    [∀ n, IsProbabilityMeasure (P n)] →
    Tendsto (fun n => tup2PM (P n) (fun ω j => Y n ω (e n j)) (fun ω k => Z n ω (e' n k))) atTop
      (𝓝 (pi2PM μ ν m m')) := by
  intro _
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [tup2PM, pi2PM, ProbabilityMeasure.coe_mk]
  rw [charFun_pi2Law]
  simp_rw [charFun_tup2Law _ (measurable_pi_iff.2 fun j => hY _ (e _ j))
    (measurable_pi_iff.2 fun k => hZ _ (e' _ k))]
  refine chaos2C hP Y Z hY hZ hex hn hp (fun j => fexp (t.ofLp.1 j)) (fun k => fexp (t.ofLp.2 k))
    (fun j => (continuous_fexp _).measurable) (fun k => (continuous_fexp _).measurable)
    (fun j x => (norm_fexp _ _).le) (fun k x => (norm_fexp _ _).le) (fun j => ?_) (fun j => ?_)
    (fun k => ?_) (fun k => ?_) e he e' he'
  · exact hbcY _ 1 (Complex.continuous_re.comp (continuous_fexp _))
      fun x => (abs_re_le_norm _).trans (norm_fexp _ _).le
  · exact hbcY _ 1 (Complex.continuous_im.comp (continuous_fexp _))
      fun x => (abs_im_le_norm _).trans (norm_fexp _ _).le
  · exact hbcZ _ 1 (Complex.continuous_re.comp (continuous_fexp _))
      fun x => (abs_re_le_norm _).trans (norm_fexp _ _).le
  · exact hbcZ _ 1 (Complex.continuous_im.comp (continuous_fexp _))
      fun x => (abs_im_le_norm _).trans (norm_fexp _ _).le

/-- **Joint chaos for bounded test functions, continuous `μ^{⊗m} ⊗ ν^{⊗m'}`-a.e.** -/
theorem chaos2_aecont (hP : ∀ n, IsProbabilityMeasure (P n)) (Y : ∀ n, Ω n → ι n → EL)
    (Z : ∀ n, Ω n → κ n → ER) (hY : ∀ n i, Measurable fun ω => Y n ω i)
    (hZ : ∀ n j, Measurable fun ω => Z n ω j) (hex : ∀ n, Exch2 (P n) (Y n) (Z n))
    (hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop)
    (hp : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) atTop atTop)
    {μ : Measure EL} [IsProbabilityMeasure μ] {ν : Measure ER} [IsProbabilityMeasure ν]
    (hbcY : ∀ (g : EL → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
      ConvP P (fun n ω => Bridge.empM (Y n ω)) μ g)
    (hbcZ : ∀ (g : ER → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
      ConvP P (fun n ω => Bridge.empM (Z n ω)) ν g)
    {m m' : ℕ} (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : (TT m, m') → ℝ) (hΦm : Measurable Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M)
    (hc : ∀ᵐ x ∂(pi2Law μ ν m m'), ContinuousAt Φ x) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 (toLp 2 fun j => Y n ω (e n j), toLp 2 fun k => Z n ω (e' n k))) ∂(P n))
      atTop (𝓝 (∫ x, Φ x ∂(pi2Law μ ν m m'))) := by
  haveI : ∀ n, IsProbabilityMeasure (P n) := hP
  have hw := chaos2_weak hP Y Z hY hZ hex hn hp hbcY hbcZ e he e' he'
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hw
  have hint : ∀ n, ∫ ω, Φ (toLp 2 (toLp 2 fun j => Y n ω (e n j), toLp 2 fun k => Z n ω (e' n k))) ∂(P n) =
      ∫ x, Φ x ∂(tup2Law (P n) (fun ω j => Y n ω (e n j)) fun ω k => Z n ω (e' n k)) := fun n => by
    rw [tup2Law, integral_map (measurable_tup2 (measurable_pi_iff.2 fun j => hY n (e n j))
      (measurable_pi_iff.2 fun k => hZ n (e' n k))).aemeasurable hΦm.aestronglyMeasurable]
  simp_rw [hint]
  haveI : IsProbabilityMeasure (pi2Law μ ν m m') := (pi2PM μ ν m m').2
  refine tendsto_of_convP_const (P := P) hP ?_
  refine convP_aecont (fun n ω => (tup2PM (P n) (fun ω j => Y n ω (e n j)) fun ω k => Z n ω (e' n k)).2)
    (fun Kl g M' hg hM' => convP_const ?_) hΦm hM hc
  have := hw (BoundedContinuousFunction.ofNormedAddCommGroup g hg.continuous M'
    fun x => by rw [Real.norm_eq_abs]; exact hM' x)
  simpa [tup2PM, pi2PM] using this

end Levy2

end FrozenCGMT.W2
