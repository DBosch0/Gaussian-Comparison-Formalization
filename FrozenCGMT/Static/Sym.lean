/-
Paper II, `prop:sym` (the proof of `thm:panchenko`): the deterministic Steps 2, 4 and 5.

The overlaps are realised as Gram entries `𝓡^{ab}_{ℓℓ'} = ⟨ρ^ℓ_a, ρ^{ℓ'}_b⟩` of vectors in a real inner product space
(Step 1).

* `sq_asym`: `2(x² + y²) − (x + y)² = (x − y)²` (Step 2).
* `avg_bounds`: for one coordinate `c` and two groups of `r` replicas, `‖U_i‖² ≤ κ + η` and
  `‖U₁ − U₂‖² ≤ 4κ/r + 4η` (Step 5).
* `asym_avg_le`: if `𝓡^{ab}_{ℓℓ'} − 𝓡^{ba}_{ℓℓ'} ≥ δ` on `V₁ × V₂`, then `δ ≤ 2√(κ+η) √(4κ/r + 4η)` (Step 5).
* **`sym_core`**: Steps 4 and 5 together. If `2^{2r−1}` replicas have nearly constant diagonal overlaps
  (`|𝓡^{cc}_{ℓℓ'} − 𝖫_c| ≤ η`) and asymmetry `|𝓡^{ab}_{ℓℓ'} − 𝓡^{ab}_{ℓ'ℓ}| ≥ δ` for all pairs, then
  `δ ≤ 2√(κ+η) √(4κ/r + 4η)`. Letting `r → ∞`, `η → 0` gives the contradiction of the paper (`sym_contra`).
-/
import FrozenCGMT.Static.Tournament

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section

namespace FrozenCGMT.Static

/-- **`prop:sym`, Step 2**: `2(x² + y²) − (x + y)² = (x − y)²`. -/
lemma sq_asym (x y : ℝ) : 2 * (x ^ 2 + y ^ 2) - (x + y) ^ 2 = (x - y) ^ 2 := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ E _ x y

/-- The average `U = r⁻¹ Σ_ℓ ρ^ℓ` of a group of `r` vectors. -/
def avgv {r : ℕ} (P : Fin r → E) : E := ((r : ℝ)⁻¹) • ∑ i, P i

lemma inner_avgv {r : ℕ} (P S : Fin r → E) :
    ⟪avgv P, avgv S⟫ = ((r : ℝ)⁻¹) ^ 2 * ∑ i, ∑ j, ⟪P i, S j⟫ := by
  simp only [avgv, inner_smul_left, inner_smul_right, sum_inner, inner_sum, RCLike.conj_to_real, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- `Σ_j ⟨P_i, P_j⟩ ≤ κ + (r−1)(𝖫 + η)`. -/
lemma row_le {r : ℕ} (P : Fin r → E) {κ η L : ℝ} (hd : ∀ i, ⟪P i, P i⟫ ≤ κ)
    (ho : ∀ i j, i ≠ j → |⟪P i, P j⟫ - L| ≤ η) (i : Fin r) :
    ∑ j, ⟪P i, P j⟫ ≤ κ + (r - 1) * (L + η) := by
  rw [← add_sum_erase _ _ (mem_univ i)]
  have : ∑ j ∈ univ.erase i, ⟪P i, P j⟫ ≤ ∑ j ∈ univ.erase i, (L + η) :=
    sum_le_sum fun j hj => by
      have := (abs_le.1 (ho i j (ne_of_mem_erase hj).symm)).2; linarith
  rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hr : (1 : ℕ) ≤ r := Fin.pos_iff_nonempty.2 ⟨i⟩
  rw [Nat.cast_sub hr, Nat.cast_one] at this
  linarith [hd i]

/-- **`prop:sym`, Step 5**, one coordinate: `‖U₁‖² ≤ κ + η` and `‖U₁ − U₂‖² ≤ 4κ/r + 4η`. -/
theorem avg_bounds {r : ℕ} (hr : 0 < r) (P S : Fin r → E) {κ η L : ℝ} (hη : 0 ≤ η) (hL : |L| ≤ κ)
    (hdP : ∀ i, ⟪P i, P i⟫ ≤ κ) (hdS : ∀ i, ⟪S i, S i⟫ ≤ κ)
    (hoP : ∀ i j, i ≠ j → |⟪P i, P j⟫ - L| ≤ η) (hoS : ∀ i j, i ≠ j → |⟪S i, S j⟫ - L| ≤ η)
    (hPS : ∀ i j, |⟪P i, S j⟫ - L| ≤ η) :
    ‖avgv P‖ ^ 2 ≤ κ + η ∧ ‖avgv S‖ ^ 2 ≤ κ + η ∧ ‖avgv P - avgv S‖ ^ 2 ≤ 4 * κ / r + 4 * η := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  have hsq : ∀ Q : Fin r → E, (∀ i, ⟪Q i, Q i⟫ ≤ κ) → (∀ i j, i ≠ j → |⟪Q i, Q j⟫ - L| ≤ η) →
      ‖avgv Q‖ ^ 2 ≤ (κ + (r - 1) * (L + η)) / r := fun Q hd ho => by
    rw [← real_inner_self_eq_norm_sq, inner_avgv]
    have : ∑ i, ∑ j, ⟪Q i, Q j⟫ ≤ r * (κ + (r - 1) * (L + η)) := by
      calc _ ≤ ∑ _i : Fin r, (κ + (r - 1) * (L + η)) := sum_le_sum fun i _ => row_le Q hd ho i
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ((r : ℝ)⁻¹) ^ 2 * ∑ i, ∑ j, ⟪Q i, Q j⟫ ≤ ((r : ℝ)⁻¹) ^ 2 * (r * (κ + (r - 1) * (L + η))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by field_simp
  have hLk := abs_le.1 hL
  have hP := hsq P hdP hoP
  have hS := hsq S hdS hoS
  have hmid : ∀ Q : Fin r → E, ‖avgv Q‖ ^ 2 ≤ (κ + (r - 1) * (L + η)) / r → ‖avgv Q‖ ^ 2 ≤ κ + η :=
    fun Q h => h.trans (by
      rw [div_le_iff₀ hr']
      nlinarith)
  have hcross : L - η ≤ ⟪avgv P, avgv S⟫ := by
    rw [inner_avgv]
    have : ∑ i, ∑ j, ⟪P i, S j⟫ ≥ ∑ _i : Fin r, ∑ _j : Fin r, (L - η) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => by linarith [(abs_le.1 (hPS i j)).1]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc L - η = ((r : ℝ)⁻¹) ^ 2 * (r * (r * (L - η))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  refine ⟨hmid P hP, hmid S hS, ?_⟩
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (avgv P) (avgv S)]
  have key : (κ + (r - 1) * (L + η)) / r + (κ + (r - 1) * (L + η)) / r - 2 * (L - η) ≤ 4 * κ / r + 4 * η := by
    rw [show (κ + (r - 1) * (L + η)) / r + (κ + (r - 1) * (L + η)) / r - 2 * (L - η) =
      2 * (κ - L) / r + 4 * η - 2 * η / r by field_simp; ring]
    have : 2 * (κ - L) / r ≤ 4 * κ / r := div_le_div_of_nonneg_right (by linarith) hr'.le
    have : 0 ≤ 2 * η / r := by positivity
    linarith
  linarith

/-- **`prop:sym`, Step 5**: if `⟨P^a_i, S^b_j⟩ − ⟨P^b_i, S^a_j⟩ ≥ δ` for all `i ∈ V₁`, `j ∈ V₂`, then
`δ ≤ 2√(κ+η) √(4κ/r + 4η)`. -/
theorem asym_avg_le {r : ℕ} (hr : 0 < r) (Pa Pb Sa Sb : Fin r → E) {κ η La Lb δ : ℝ} (hη : 0 ≤ η)
    (hLa : |La| ≤ κ) (hLb : |Lb| ≤ κ)
    (hdPa : ∀ i, ⟪Pa i, Pa i⟫ ≤ κ) (hdSa : ∀ i, ⟪Sa i, Sa i⟫ ≤ κ)
    (hdPb : ∀ i, ⟪Pb i, Pb i⟫ ≤ κ) (hdSb : ∀ i, ⟪Sb i, Sb i⟫ ≤ κ)
    (hoPa : ∀ i j, i ≠ j → |⟪Pa i, Pa j⟫ - La| ≤ η) (hoSa : ∀ i j, i ≠ j → |⟪Sa i, Sa j⟫ - La| ≤ η)
    (hoPb : ∀ i j, i ≠ j → |⟪Pb i, Pb j⟫ - Lb| ≤ η) (hoSb : ∀ i j, i ≠ j → |⟪Sb i, Sb j⟫ - Lb| ≤ η)
    (hPSa : ∀ i j, |⟪Pa i, Sa j⟫ - La| ≤ η) (hPSb : ∀ i j, |⟪Pb i, Sb j⟫ - Lb| ≤ η)
    (hδ : ∀ i j, δ ≤ ⟪Pa i, Sb j⟫ - ⟪Pb i, Sa j⟫) :
    δ ≤ 2 * √(κ + η) * √(4 * κ / r + 4 * η) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  obtain ⟨a1, a2, a3⟩ := avg_bounds hr Pa Sa hη hLa hdPa hdSa hoPa hoSa hPSa
  obtain ⟨b1, b2, b3⟩ := avg_bounds hr Pb Sb hη hLb hdPb hdSb hoPb hoSb hPSb
  set U1a := avgv Pa; set U2a := avgv Sa; set U1b := avgv Pb; set U2b := avgv Sb
  have hnorm : ∀ {u : E} {c : ℝ}, ‖u‖ ^ 2 ≤ c → ‖u‖ ≤ √c := fun h => Real.le_sqrt_of_sq_le h
  -- `x̄ − ȳ ≥ δ`
  have hlow : δ ≤ ⟪U1a, U2b⟫ - ⟪U1b, U2a⟫ := by
    rw [inner_avgv, inner_avgv, ← mul_sub, ← sum_sub_distrib]
    simp_rw [← sum_sub_distrib]
    have : ∑ _i : Fin r, ∑ _j : Fin r, δ ≤ ∑ i, ∑ j, (⟪Pa i, Sb j⟫ - ⟪Pb i, Sa j⟫) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hδ i j
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc δ = ((r : ℝ)⁻¹) ^ 2 * (r * (r * δ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  -- `x̄ − ȳ = ⟨U₁ᵃ − U₂ᵃ, U₂ᵇ⟩ + ⟨U₂ᵃ, U₂ᵇ − U₁ᵇ⟩`
  have hsplit : ⟪U1a, U2b⟫ - ⟪U1b, U2a⟫ = ⟪U1a - U2a, U2b⟫ + ⟪U2a, U2b - U1b⟫ := by
    rw [inner_sub_left, inner_sub_right, real_inner_comm U1b U2a]; ring
  have e1 : |⟪U1a - U2a, U2b⟫| ≤ √(4 * κ / r + 4 * η) * √(κ + η) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hnorm a3) (hnorm b2) (norm_nonneg _) (sqrt_nonneg _))
  have e2 : |⟪U2a, U2b - U1b⟫| ≤ √(κ + η) * √(4 * κ / r + 4 * η) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hnorm a2) ?_ (norm_nonneg _) (sqrt_nonneg _))
    rw [norm_sub_rev]; exact hnorm b3
  have := abs_le.1 e1; have := abs_le.1 e2
  linarith

/-- **`prop:sym`, Steps 4–5**: let `ρ^ℓ_a, ρ^ℓ_b` (`ℓ ∈ s`, `|s| ≥ 2^{2r−1}`) have diagonal overlaps
`⟨ρ^ℓ_c, ρ^ℓ_c⟩ ≤ κ`, near-constant off-diagonal overlaps `|⟨ρ^ℓ_c, ρ^{ℓ'}_c⟫ − 𝖫_c| ≤ η` with `|𝖫_c| ≤ κ`, and asymmetry
`|𝓡^{ab}_{ℓℓ'} − 𝓡^{ab}_{ℓ'ℓ}| ≥ δ` for `ℓ ≠ ℓ'`, where `𝓡^{ab}_{ℓℓ'} = ⟨ρ^ℓ_a, ρ^{ℓ'}_b⟩`. Then
`δ ≤ 2√(κ+η) √(4κ/r + 4η)`. -/
theorem sym_core {ι : Type*} [DecidableEq ι] (ρa ρb : ι → E) (s : Finset ι) {r : ℕ} (hr : 0 < r)
    (hs : 2 ^ (2 * r - 1) ≤ s.card) {κ η La Lb δ : ℝ} (hη : 0 ≤ η) (hLa : |La| ≤ κ) (hLb : |Lb| ≤ κ)
    (hda : ∀ ℓ ∈ s, ⟪ρa ℓ, ρa ℓ⟫ ≤ κ) (hdb : ∀ ℓ ∈ s, ⟪ρb ℓ, ρb ℓ⟫ ≤ κ)
    (hoa : ∀ ℓ ∈ s, ∀ ℓ' ∈ s, ℓ ≠ ℓ' → |⟪ρa ℓ, ρa ℓ'⟫ - La| ≤ η)
    (hob : ∀ ℓ ∈ s, ∀ ℓ' ∈ s, ℓ ≠ ℓ' → |⟪ρb ℓ, ρb ℓ'⟫ - Lb| ≤ η)
    (hasym : ∀ ℓ ∈ s, ∀ ℓ' ∈ s, ℓ ≠ ℓ' → δ ≤ |⟪ρa ℓ, ρb ℓ'⟫ - ⟪ρa ℓ', ρb ℓ⟫|) :
    δ ≤ 2 * √(κ + η) * √(4 * κ / r + 4 * η) := by
  classical
  -- Step 4: orient `ℓ → ℓ'` if `𝓡^{ab}_{ℓℓ'} > 𝓡^{ab}_{ℓ'ℓ}`
  set T : ι → ι → Prop := fun ℓ ℓ' => ⟪ρa ℓ', ρb ℓ⟫ < ⟪ρa ℓ, ρb ℓ'⟫ ∨ (ℓ ∉ s ∨ ℓ' ∉ s)
  -- off `s` every orientation is allowed; on `s` the asymmetry decides, if `δ > 0`
  rcases le_or_gt δ 0 with hδ0 | hδ0
  · exact hδ0.trans (by positivity)
  have htot : ∀ u v, u ≠ v → T u v ∨ T v u := fun u v huv => by
    by_cases hu : u ∈ s
    · by_cases hv : v ∈ s
      · have h := hasym u hu v hv huv
        rcases lt_trichotomy ⟪ρa v, ρb u⟫ ⟪ρa u, ρb v⟫ with h1 | h1 | h1
        · exact Or.inl (Or.inl h1)
        · rw [h1, sub_self, abs_zero] at h; linarith
        · exact Or.inr (Or.inl h1)
      · exact Or.inl (Or.inr (Or.inr hv))
    · exact Or.inl (Or.inr (Or.inl hu))
  obtain ⟨f, hinj, hfs, hT⟩ := exists_transitive T htot (2 * r - 1) s hs
  have hidx : 2 * r - 1 + 1 = r + r := by omega
  -- the two halves `V₁ = f(0..r−1)`, `V₂ = f(r..2r−1)`
  set g1 : Fin r → ι := fun i => f ⟨i, by omega⟩
  set g2 : Fin r → ι := fun i => f ⟨r + i, by omega⟩
  have hT12 : ∀ i j, ⟪ρa (g2 j), ρb (g1 i)⟫ < ⟪ρa (g1 i), ρb (g2 j)⟫ := fun i j => by
    have h := hT ⟨i, by omega⟩ ⟨r + j, by omega⟩ (by simp [Fin.lt_def]; omega)
    rcases h with h | h
    · exact h
    · exfalso; rcases h with h | h
      · exact h (hfs _)
      · exact h (hfs _)
  have hne1 : ∀ i j : Fin r, i ≠ j → g1 i ≠ g1 j := fun i j h e => h (by
    have := hinj e; simp [Fin.ext_iff] at this; exact Fin.ext this)
  have hne2 : ∀ i j : Fin r, i ≠ j → g2 i ≠ g2 j := fun i j h e => h (by
    have := hinj e; simp [Fin.ext_iff] at this; exact Fin.ext this)
  have hne12 : ∀ i j : Fin r, g1 i ≠ g2 j := fun i j e => by
    have := hinj e; simp [Fin.ext_iff] at this; omega
  have m1 : ∀ i, g1 i ∈ s := fun i => hfs _
  have m2 : ∀ i, g2 i ∈ s := fun i => hfs _
  refine asym_avg_le hr (fun i => ρa (g1 i)) (fun i => ρb (g1 i)) (fun i => ρa (g2 i)) (fun i => ρb (g2 i)) hη
    hLa hLb (fun i => hda _ (m1 i)) (fun i => hda _ (m2 i)) (fun i => hdb _ (m1 i)) (fun i => hdb _ (m2 i))
    (fun i j h => hoa _ (m1 i) _ (m1 j) (hne1 i j h)) (fun i j h => hoa _ (m2 i) _ (m2 j) (hne2 i j h))
    (fun i j h => hob _ (m1 i) _ (m1 j) (hne1 i j h)) (fun i j h => hob _ (m2 i) _ (m2 j) (hne2 i j h))
    (fun i j => hoa _ (m1 i) _ (m2 j) (hne12 i j)) (fun i j => hob _ (m1 i) _ (m2 j) (hne12 i j))
    fun i j => ?_
  have h := hasym _ (m1 i) _ (m2 j) (hne12 i j)
  have hp := hT12 i j
  rw [abs_of_pos (by linarith)] at h
  simpa only [real_inner_comm (ρb (g1 i)) (ρa (g2 j))] using h

/-- The bound of `sym_core` tends to `0` as `r → ∞` and `η → 0`: for every `δ > 0` there are `r`, `η` with
`2√(κ+η) √(4κ/r + 4η) < δ`. This is the contradiction that ends the proof of `prop:sym`. -/
theorem sym_contra {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) :
    ∃ r : ℕ, 0 < r ∧ ∃ η : ℝ, 0 < η ∧ 2 * √(κ + η) * √(4 * κ / r + 4 * η) < δ := by
  -- take `η ≤ 1` and `4κ/r + 4η < ε²` with `ε = δ / (2√(κ+1) + 1)`
  set ε := δ / (2 * √(κ + 1) + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨r, hr⟩ := exists_nat_gt (8 * κ / ε ^ 2)
  have hr0 : 0 < r := by
    have : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) hr
    exact_mod_cast this
  set η := min 1 (ε ^ 2 / 16)
  have hη : 0 < η := lt_min one_pos (by positivity)
  refine ⟨r, hr0, η, hη, ?_⟩
  have hrr : (0 : ℝ) < r := Nat.cast_pos.2 hr0
  have h1 : 4 * κ / r ≤ ε ^ 2 / 2 := by
    rw [div_le_iff₀ hrr]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).1 hr
    nlinarith
  have hη8 : η ≤ ε ^ 2 / 16 := min_le_right _ _
  have hη1 : η ≤ 1 := min_le_left _ _
  have h2 : 4 * η ≤ ε ^ 2 / 4 := by linarith
  have h3 : √(4 * κ / r + 4 * η) < ε := by
    rw [sqrt_lt' hε]; nlinarith
  have h4 : √(κ + η) ≤ √(κ + 1) := sqrt_le_sqrt (by linarith)
  have h5 : 2 * √(κ + 1) * ε < δ := by
    have hd : 0 < 2 * √(κ + 1) + 1 := by positivity
    have : (2 * √(κ + 1) + 1) * ε = δ := by simp only [ε]; field_simp
    nlinarith
  calc 2 * √(κ + η) * √(4 * κ / r + 4 * η) ≤ 2 * √(κ + 1) * √(4 * κ / r + 4 * η) := by gcongr
    _ ≤ 2 * √(κ + 1) * ε := by gcongr
    _ < δ := h5

end FrozenCGMT.Static

end
