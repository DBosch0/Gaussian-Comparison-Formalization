/-
Paper II, `thm:mgordon` (the asymptotic matrix Gordon inequality on Gram shells), the steps of its proof, and
`rem:rsb-mult` (c) (the scalar case on compact subsets of the shells).

**Status: partly proved.** Proved: Steps 1–4 (`fluct_le_lipschitz`, `mgordon_step4`), `thm_rsb_k1_compact`, and
`thm_mgordon` from the stub `mgordon_quant`. Stub (`sorry`): `mgordon_quant`. See the README, section
"Paper II".

The setting is the concrete model of `Static/Model`. A sequence of problems is indexed by `j : ℕ`, with sizes
`n j`, `p j → ∞`, `n/p → α`, index sets `SL j`, `SR j` (compact, non-empty, on the shells), and landscapes `f j` with
`|f(x) − f(x')| ≤ n ϖ(d(x,x'))`. `liminf_n (E V₁ − E V₀)/n ≥ c` is written `∀ ε > 0, ∀ᶠ j, c − ε ≤ (E V₁ − E V₀)/n`.

`fact:sync` enters as the hypothesis `hsync : SyncFact` (`Static/Panchenko`).

Proof steps (`sec:mgordon-proof`):
* Step 1 (nets): `net_exists`, `mmSet_net_le`, `modulus_expect_le`.
* Step 2 (perturbation): `covMono_psd`, `covMono_diag_pos` (Schur product theorem), `gauss_max_le` (Gaussian maximal
  inequality).
* Step 3 (GG identities for the perturbed outer measure): `lem_gg` (`Static/GGPert`) and `fluct_le_lipschitz`
  (Gaussian concentration in the `L¹` form).
* Step 4 (symmetrization): `mgordon_step4`, from `thm_panchenko` and `gg_extend` by compactness.
* Step 5 (conclusion): `mgordon_quant` (the quantitative final display, used again in `thm:offshell`) and
  `thm_mgordon`.
-/
import FrozenCGMT.Static.Model
import FrozenCGMT.Static.Panchenko
import FrozenCGMT.Static.GGPert
import FrozenCGMT.Gaussian.OpNormExp
import FrozenCGMT.Gaussian.OpNormMoments
import FrozenCGMT.Gaussian.Necessity
import FrozenCGMT.Gaussian.Poincare
import FrozenCGMT.W2.Mollify
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Gauss

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Static

/-- A modulus of continuity: non-decreasing, non-negative, `ϖ(δ) → 0` as `δ ↓ 0`. -/
structure Modulus (ϖ : ℝ → ℝ) : Prop where
  mono : Monotone ϖ
  nonneg : ∀ x, 0 ≤ ϖ x
  tendsto : Tendsto ϖ (𝓝[>] 0) (𝓝 0)

/-- The landscape condition of `thm:mgordon`: `|f(x) − f(x')| ≤ n ϖ(d(x,x'))` on `S_L × S_R`. -/
def ModCont {n p k : ℕ} (ϖ : ℝ → ℝ) (SL : Set (Mat n k)) (SR : Set (Mat p k)) (f : Mat n k → Mat p k → ℝ) :
    Prop :=
  ∀ L ∈ SL, ∀ L' ∈ SL, ∀ R ∈ SR, ∀ R' ∈ SR, |f L R - f L' R'| ≤ n * ϖ (dLR L L' R R')

/-- The asymptotic setting on Gram shells: sizes with `n, p → ∞`, `n/p → α > 0`, `Q_L, Q_R ≻ 0` with factors
`ÂÂᵀ = Q_L`, `B̂B̂ᵀ = Q_R`, and compact non-empty index sets on the shells. -/
structure ShellSeq (k : ℕ) (α : ℝ) (QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ) (n p : ℕ → ℕ)
    (SL : ∀ j, Set (Mat (n j) k)) (SR : ∀ j, Set (Mat (p j) k)) : Prop where
  hα : 0 < α
  hpos : ∀ j, 0 < n j ∧ 0 < p j
  hn : Tendsto n atTop atTop
  hnp : Tendsto (fun j => (n j : ℝ) / p j) atTop (𝓝 α)
  hQL : QL.PosDef
  hQR : QR.PosDef
  hAh : Ah * Ahᵀ = QL
  hBh : Bh * Bhᵀ = QR
  cptL : ∀ j, IsCompact (X := Matrix (Fin (n j)) (Fin k) ℝ) (SL j)
  cptR : ∀ j, IsCompact (X := Matrix (Fin (p j)) (Fin k) ℝ) (SR j)
  neL : ∀ j, (SL j).Nonempty
  neR : ∀ j, (SR j).Nonempty
  shL : ∀ j, ∀ L ∈ SL j, OnShell (n j : ℝ) QL L
  shR : ∀ j, ∀ R ∈ SR j, OnShell (p j : ℝ) QR R

/-! ### Step 1: nets -/

section Nets

open Metric Module

/-- Volume bound: an `2r`-separated set in a ball of radius `R` has at most `((R + r)/r)^d` points. -/
lemma card_sep_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {C : Finset E} {R r : ℝ}
    (hr : 0 < r) (hR0 : 0 ≤ R) (hC : ∀ c ∈ C, ‖c‖ ≤ R) (hsep : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → 2 * r ≤ dist c c') :
    (C.card : ℝ) * r ^ finrank ℝ E ≤ (R + r) ^ finrank ℝ E := by
  rcases C.eq_empty_or_nonempty with h0 | ⟨c0, hc0⟩
  · subst h0; simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact pow_nonneg (by linarith) _
  have hR : 0 < R + r := by linarith [norm_nonneg c0, hC c0 hc0]
  have hdisj : (C : Set E).PairwiseDisjoint (fun c => ball c r) := fun c hc c' hc' hne =>
    Metric.ball_disjoint_ball (by linarith [hsep c hc c' hc' hne])
  have hsub : (⋃ c ∈ C, ball c r) ⊆ ball 0 (R + r) := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨c, hc, hy⟩ := hy
    rw [mem_ball, dist_zero_right]
    rw [mem_ball] at hy
    calc ‖y‖ ≤ dist y c + ‖c‖ := by
          rw [dist_eq_norm]; exact norm_le_norm_sub_add y c
      _ < r + R := by linarith [hC c hc]
      _ = R + r := add_comm _ _
  have hV0 : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hVt : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hm := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj (fun c _ => measurableSet_ball)] at hm
  simp only [Measure.addHaar_ball_of_pos μ _ hr, Measure.addHaar_ball_of_pos μ _ hR, Finset.sum_const, nsmul_eq_mul] at hm
  rw [← mul_assoc] at hm
  have hm' := (ENNReal.mul_le_mul_iff_left hV0 hVt).1 hm
  have : ((C.card : ENNReal) * ENNReal.ofReal (r ^ finrank ℝ E)).toReal ≤
      (ENNReal.ofReal ((R + r) ^ finrank ℝ E)).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hm'
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_natCast] at this

/-- Embedding of a matrix into Euclidean space. -/
def vecE {n k : ℕ} (L : Matrix (Fin n) (Fin k) ℝ) : EuclideanSpace ℝ (Fin n × Fin k) :=
  WithLp.toLp 2 (fun ij => L ij.1 ij.2)

lemma norm_vecE_sq {n k : ℕ} (L : Matrix (Fin n) (Fin k) ℝ) :
    ‖vecE L‖ ^ 2 = ∑ i, ∑ j, L i j * L i j := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Finset.univ_product_univ,
    Finset.sum_product]
  simp [vecE, sq]

lemma dist_vecE {n k : ℕ} (L L' : Matrix (Fin n) (Fin k) ℝ) :
    dist (vecE L) (vecE L') = √(∑ i, ∑ j, (L - L') i j * (L - L') i j) := by
  rw [dist_eq_norm, ← norm_vecE_sq, Real.sqrt_sq (norm_nonneg _)]
  congr 1

/-- Greedy nets: a set `S` in a ball of radius `R` has an `s`-net inside it of size at most `(1 + 2R/s)^d`. -/
lemma net_of_bounded {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : Set E} {R s : ℝ} (hs : 0 < s) (hR0 : 0 ≤ R)
    (hS : ∀ x ∈ S, ‖x‖ ≤ R) :
    ∃ C : Finset E, ↑C ⊆ S ∧ (C.card : ℝ) ≤ (1 + 2 * R / s) ^ finrank ℝ E ∧ ∀ x ∈ S, ∃ c ∈ C, dist x c ≤ s := by
  classical
  set μ : Measure E := Measure.addHaar
  let Sep : Finset E → Prop := fun C => ↑C ⊆ S ∧ ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → s ≤ dist c c'
  have hbd : ∀ C, Sep C → (C.card : ℝ) ≤ (1 + 2 * R / s) ^ finrank ℝ E := fun C hC => by
    have h := card_sep_le μ (r := s / 2) (R := R) (by linarith) hR0 (fun c hc => hS c (hC.1 hc))
      (fun c hc c' hc' hne => by linarith [hC.2 c hc c' hc' hne])
    have hp : 0 < (s / 2) ^ finrank ℝ E := by positivity
    have : (1 + 2 * R / s) ^ finrank ℝ E = (R + s / 2) ^ finrank ℝ E / (s / 2) ^ finrank ℝ E := by
      rw [← div_pow]; congr 1; field_simp; ring
    rw [this, le_div_iff₀ hp]; exact h
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ C, Sep C → C.card ≤ M :=
    ⟨⌈(1 + 2 * R / s) ^ finrank ℝ E⌉₊, fun C hC => by exact_mod_cast (hbd C hC).trans (Nat.le_ceil _)⟩
  let P : ℕ → Prop := fun m => ∃ C, Sep C ∧ C.card = m
  have hP0 : P 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨C, hC, hCm⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le M) hP0
  refine ⟨C, hC.1, hbd C hC, fun x hx => ?_⟩
  by_contra! hfar
  have hxC : x ∉ C := fun hxC => by have := hfar x hxC; simp at this; linarith
  have hsep : Sep (insert x C) := by
    refine ⟨by rw [Finset.coe_insert]; exact Set.insert_subset hx hC.1, ?_⟩
    intro c hc c' hc' hne
    rcases Finset.mem_insert.1 hc with h1 | h1 <;> rcases Finset.mem_insert.1 hc' with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1]; exact (hfar c' h2).le
    · rw [h2, dist_comm]; exact (hfar c h1).le
    · exact hC.2 c h1 c' h2 hne
  have hle : (insert x C).card ≤ Nat.findGreatest P M :=
    Nat.le_findGreatest (hM _ hsep) ⟨_, hsep, rfl⟩
  rw [Finset.card_insert_of_notMem hxC, ← hCm] at hle
  omega

/-- Inverse of `vecE`. -/
def unvecE {n k : ℕ} (v : EuclideanSpace ℝ (Fin n × Fin k)) : Matrix (Fin n) (Fin k) ℝ := fun i j => v (i, j)

lemma unvecE_vecE {n k : ℕ} (L : Matrix (Fin n) (Fin k) ℝ) : unvecE (vecE L) = L := rfl

theorem net_exists' (k : ℕ) (Q : Matrix (Fin k) (Fin k) ℝ) :
    ∃ C > 0, ∀ (n : ℕ), 0 < n → ∀ S : Set (Matrix (Fin n) (Fin k) ℝ),
      (∀ L ∈ S, (∑ i, ∑ j, L i j * L i j) = n * Matrix.trace Q) →
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ Nt : Finset (Matrix (Fin n) (Fin k) ℝ), ↑Nt ⊆ S ∧
        (Nt.card : ℝ) ≤ (C / δ) ^ (n * k) ∧
        ∀ L ∈ S, ∃ L' ∈ Nt, √(∑ i, ∑ j, (L - L') i j * (L - L') i j) / √(n : ℝ) ≤ δ := by
  classical
  refine ⟨1 + 2 * √(Matrix.trace Q), by positivity, fun n hn S hS δ hδ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  obtain ⟨C, hCS, hCc, hCov⟩ := net_of_bounded (E := EuclideanSpace ℝ (Fin n × Fin k)) (S := vecE '' S)
    (R := √(n : ℝ) * √(Matrix.trace Q)) (s := δ * √(n : ℝ)) (by nlinarith [hδ.1]) (by positivity)
    (by
      rintro _ ⟨L, hL, rfl⟩
      rw [← Real.sqrt_sq (norm_nonneg (vecE L)), norm_vecE_sq, hS L hL]
      by_cases hQ : 0 ≤ Matrix.trace Q
      · rw [Real.sqrt_mul hn'.le]
      · push Not at hQ
        rw [Real.sqrt_eq_zero'.2 (by nlinarith), Real.sqrt_eq_zero'.2 hQ.le]; simp)
  refine ⟨C.image unvecE, ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hL
    obtain ⟨L', hL', rfl⟩ := hCS hc
    exact hL'
  · refine (Nat.cast_le.2 Finset.card_image_le).trans (hCc.trans ?_)
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    apply pow_le_pow_left₀ (by have := hδ.1; positivity)
    have h1 : 2 * (√(n : ℝ) * √(Matrix.trace Q)) / (δ * √(n : ℝ)) = 2 * √(Matrix.trace Q) / δ := by
      field_simp
    rw [h1, add_div]
    have : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ.1]; linarith [hδ.2]
    have h2 : 2 * √(Matrix.trace Q) / δ = 2 * √(Matrix.trace Q) / δ := rfl
    linarith
  · intro L hL
    obtain ⟨c, hc, hd⟩ := hCov (vecE L) ⟨L, hL, rfl⟩
    obtain ⟨L', hL', rfl⟩ := hCS hc
    refine ⟨L', Finset.mem_image.2 ⟨vecE L', hc, rfl⟩, ?_⟩
    rw [dist_vecE] at hd
    rw [div_le_iff₀ hsn]; exact hd

end Nets

/-- **`thm:mgordon`, Step 1**: a subset of a shell has a `δ`-net (in `‖L − L'‖_F/√n`) inside it with at most
`(C/δ)^{nk}` points, `C` depending on `k` and `tr Q` only. -/
theorem net_exists (k : ℕ) (Q : Matrix (Fin k) (Fin k) ℝ) :
    ∃ C > 0, ∀ (n : ℕ), 0 < n → ∀ S : Set (Mat n k), (∀ L ∈ S, OnShell (n : ℝ) Q L) →
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ Nt : Finset (Mat n k), ↑Nt ⊆ S ∧ (Nt.card : ℝ) ≤ (C / δ) ^ (n * k) ∧
        ∀ L ∈ S, ∃ L' ∈ Nt, √(frob (L - L') (L - L')) / √(n : ℝ) ≤ δ := by
  obtain ⟨C, hC, h⟩ := net_exists' k Q
  refine ⟨C, hC, fun n hn S hS δ hδ => ?_⟩
  exact h n hn S (fun L hL => by
    have e := frob_eq_trace L L
    rw [hS L hL, trace_smul, smul_eq_mul] at e
    exact e) δ hδ

/-- **`thm:mgordon`, Step 1** (deterministic): if `|H(x) − H(x')| ≤ w` whenever `d(x,x') ≤ δ`, and `N_L ⊆ S_L`,
`N_R ⊆ S_R` are `δ`-nets, the min–max values on the sets and on the nets differ by at most `w`. -/
theorem mmSet_net_le {n p k : ℕ} {SL NL : Set (Mat n k)} {SR NR : Set (Mat p k)} (hNL : NL ⊆ SL) (hNR : NR ⊆ SR)
    (hNL0 : NL.Nonempty) (hNR0 : NR.Nonempty) {δ w : ℝ}
    (hnetL : ∀ L ∈ SL, ∃ L' ∈ NL, √(frob (L - L') (L - L')) / √(n : ℝ) ≤ δ)
    (hnetR : ∀ R ∈ SR, ∃ R' ∈ NR, √(frob (R - R') (R - R')) / √(p : ℝ) ≤ δ)
    {H : Mat n k → Mat p k → ℝ} (hb : ∃ B, ∀ L ∈ SL, ∀ R ∈ SR, |H L R| ≤ B)
    (hH : ∀ L ∈ SL, ∀ L' ∈ SL, ∀ R ∈ SR, ∀ R' ∈ SR, dLR L L' R R' ≤ δ → |H L R - H L' R'| ≤ w) :
    |mmSet SL SR H - mmSet NL NR H| ≤ w := by
  obtain ⟨B, hB⟩ := hb
  have hSL : SL.Nonempty := hNL0.mono hNL
  have hSR : SR.Nonempty := hNR0.mono hNR
  have hd0 : ∀ (L : Mat n k) (R R' : Mat p k), dLR L L R R' = √(frob (R - R') (R - R')) / √(p : ℝ) := by
    intro L R R'; simp [dLR, frob]
  have hd0' : ∀ (L L' : Mat n k) (R : Mat p k), dLR L L' R R = √(frob (L - L') (L - L')) / √(n : ℝ) := by
    intro L L' R; simp [dLR, frob]
  -- bounds on the inner sups
  have bddA : ∀ {S : Set (Mat n k)}, S ⊆ SL → ∀ R ∈ SR, BddAbove ((fun L => H L R) '' S) :=
    fun hS R hR => ⟨B, by rintro _ ⟨L, hL, rfl⟩; exact (le_abs_self _).trans (hB L (hS hL) R hR)⟩
  have le_sup : ∀ {S : Set (Mat n k)}, S ⊆ SL → ∀ R ∈ SR, ∀ L ∈ S, H L R ≤ supSet S H R :=
    fun hS R hR L hL => le_csSup (bddA hS R hR) ⟨L, hL, rfl⟩
  have sup_le : ∀ {S : Set (Mat n k)}, S.Nonempty → ∀ R (c : ℝ), (∀ L ∈ S, H L R ≤ c) → supSet S H R ≤ c :=
    fun hS R c h => csSup_le (hS.image _) (by rintro _ ⟨L, hL, rfl⟩; exact h L hL)
  have sup_ge : ∀ R ∈ SR, -B ≤ supSet SL H R := fun R hR => by
    obtain ⟨L, hL⟩ := hSL
    exact (neg_le_of_abs_le (hB L hL R hR)).trans (le_sup subset_rfl R hR L hL)
  have bddB : ∀ {T : Set (Mat p k)}, T ⊆ SR → BddBelow (supSet SL H '' T) :=
    fun hT => ⟨-B, by rintro _ ⟨R, hR, rfl⟩; exact sup_ge R (hT hR)⟩
  have bddBN : ∀ {T : Set (Mat p k)}, T ⊆ SR → BddBelow (supSet NL H '' T) := fun hT => ⟨-B, by
    rintro _ ⟨R, hR, rfl⟩
    obtain ⟨L, hL⟩ := hNL0
    exact (neg_le_of_abs_le (hB L (hNL hL) R (hT hR))).trans (le_sup hNL R (hT hR) L hL)⟩
  -- `sup_{N_L} ≤ sup_{S_L} ≤ sup_{N_L} + w`
  have hs1 : ∀ R ∈ SR, supSet NL H R ≤ supSet SL H R := fun R hR =>
    sup_le hNL0 R _ fun L hL => le_sup subset_rfl R hR L (hNL hL)
  have hs2 : ∀ R ∈ SR, supSet SL H R ≤ supSet NL H R + w := fun R hR =>
    sup_le hSL R _ fun L hL => by
      obtain ⟨L', hL', hd⟩ := hnetL L hL
      have := hH L hL L' (hNL hL') R hR R hR (by rw [hd0']; exact hd)
      have := le_sup hNL R hR L' hL'
      linarith [le_abs_self (H L R - H L' R)]
  -- moving `R` within the net
  have hs3 : ∀ R ∈ SR, ∀ R' ∈ SR, √(frob (R - R') (R - R')) / √(p : ℝ) ≤ δ →
      supSet NL H R' ≤ supSet NL H R + w := fun R hR R' hR' hd =>
    sup_le hNL0 R' _ fun L hL => by
      have := hH L (hNL hL) L (hNL hL) R' hR' R hR (by
        rw [hd0]; rw [show R' - R = -(R - R') by abel, frob_neg_neg]; exact hd)
      have := le_sup hNL R hR L hL
      linarith [le_abs_self (H L R' - H L R)]
  simp only [mmSet]
  rw [abs_le]
  constructor
  · -- `mmSet N ≤ mmSet S + w`
    have : sInf (supSet NL H '' NR) - w ≤ sInf (supSet SL H '' SR) := by
      refine le_csInf (hSR.image _) ?_
      rintro _ ⟨R, hR, rfl⟩
      obtain ⟨R', hR', hd⟩ := hnetR R hR
      have h1 : sInf (supSet NL H '' NR) ≤ supSet NL H R' := csInf_le (bddBN hNR) ⟨R', hR', rfl⟩
      have h2 := hs3 R hR R' (hNR hR') hd
      have h3 := hs1 R hR
      linarith
    linarith
  · -- `mmSet S ≤ mmSet N + w`
    have : sInf (supSet SL H '' SR) - w ≤ sInf (supSet NL H '' NR) := by
      refine le_csInf (hNR0.image _) ?_
      rintro _ ⟨R, hR, rfl⟩
      have h1 : sInf (supSet SL H '' SR) ≤ supSet SL H R := csInf_le (bddB subset_rfl) ⟨R, hNR hR, rfl⟩
      have h2 := hs2 R (hNR hR)
      linarith
    linarith

section Modulus

open ProbabilityTheory

variable {n p k : ℕ}

section Opn

open Classical

/-- The operator norm of a matrix. -/
noncomputable def opn {ι κ : Type*} [Fintype ι] [Fintype κ] (W : Matrix ι κ ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin W)‖

lemma norm_mulVec_le_opn {ι κ : Type*} [Fintype ι] [Fintype κ] (W : Matrix ι κ ℝ) (v : κ → ℝ) :
    √(∑ i, (W *ᵥ v) i ^ 2) ≤ opn W * √(∑ j, v j ^ 2) := by
  have h := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin W)).le_opNorm (WithLp.toLp 2 v)
  have e : WithLp.ofLp (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin W) (WithLp.toLp 2 v)) = W *ᵥ v := by
    funext i; simp [Matrix.toLpLin_apply]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, e] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact h

lemma abs_dot_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ] (W : Matrix ι κ ℝ)
    (u : ι → ℝ) (v : κ → ℝ) : |u ⬝ᵥ (W *ᵥ v)| ≤ opn W * √(∑ i, u i ^ 2) * √(∑ j, v j ^ 2) := by
  have h1 : |u ⬝ᵥ (W *ᵥ v)| ≤ √(∑ i, u i ^ 2) * √(∑ i, (W *ᵥ v) i ^ 2) := by
    rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    simpa [dotProduct] using sum_mul_sq_le_sq_mul_sq univ u (W *ᵥ v)
  calc _ ≤ _ := h1
    _ ≤ √(∑ i, u i ^ 2) * (opn W * √(∑ j, v j ^ 2)) :=
        mul_le_mul_of_nonneg_left (norm_mulVec_le_opn W v) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- `|tr(AᵀWB)| ≤ ‖W‖ ‖A‖_F ‖B‖_F`. -/
lemma abs_trace_le_opn {ι κ m : Type*} [Fintype ι] [Fintype κ] [Fintype m]
    (A : Matrix ι m ℝ) (W : Matrix ι κ ℝ) (B : Matrix κ m ℝ) :
    |trace (Aᵀ * W * B)| ≤ opn W * √(frob A A) * √(frob B B) := by
  have e : trace (Aᵀ * W * B) = ∑ a, (fun i => A i a) ⬝ᵥ (W *ᵥ fun j => B j a) := by
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hW : 0 ≤ opn W := norm_nonneg _
  have hfA : frob A A = ∑ a, ∑ i, A i a ^ 2 := by
    simp only [frob, sq]; exact Finset.sum_comm
  have hfB : frob B B = ∑ a, ∑ j, B j a ^ 2 := by
    simp only [frob, sq]; exact Finset.sum_comm
  rw [e, hfA, hfB]
  calc |∑ a, (fun i => A i a) ⬝ᵥ (W *ᵥ fun j => B j a)|
      ≤ ∑ a, opn W * (√(∑ i, A i a ^ 2) * √(∑ j, B j a ^ 2)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => by
          rw [← mul_assoc]; exact abs_dot_mulVec_le W _ _)
    _ = opn W * ∑ a, √(∑ i, A i a ^ 2) * √(∑ j, B j a ^ 2) := by rw [Finset.mul_sum]
    _ ≤ opn W * (√(∑ a, √(∑ i, A i a ^ 2) ^ 2) * √(∑ a, √(∑ j, B j a ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hW
    _ = _ := by
        simp_rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
        ring

/-- `|⟨G, MA⟩_F| ≤ ‖G‖_F ‖M‖_F ‖A‖_F`. -/
lemma abs_frob_mul_le {ι m : Type*} [Fintype ι] [Fintype m] (G M : Matrix ι m ℝ) (A : Matrix m m ℝ) :
    |frob G (M * A)| ≤ √(frob G G) * (√(frob M M) * √(frob A A)) := by
  refine (abs_frob_le G (M * A)).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [← Real.sqrt_mul (frob_self_nonneg _)]
  apply Real.sqrt_le_sqrt
  have := frob_mul_transpose_le M Aᵀ
  rw [transpose_transpose] at this
  have e : frob Aᵀ Aᵀ = frob A A := frob_transpose A A
  rwa [e] at this

/-- `E X ≤ √M` when `X ≥ 0` and `E X² ≤ M`. -/
lemma integral_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX0 : ∀ ω, 0 ≤ X ω) (hXm : AEStronglyMeasurable X μ) (hX2 : Integrable (fun ω => X ω ^ 2) μ) {M : ℝ}
    (hM : 0 < M) (h2 : ∫ ω, X ω ^ 2 ∂μ ≤ M) : Integrable X μ ∧ ∫ ω, X ω ∂μ ≤ √M := by
  set s := √M
  have hs : 0 < s := Real.sqrt_pos.2 hM
  have hpt : ∀ ω, X ω ≤ (X ω ^ 2 / s + s) / 2 := fun ω => by
    rw [le_div_iff₀ two_pos, div_add' _ _ _ hs.ne', le_div_iff₀ hs]
    nlinarith [sq_nonneg (X ω - s)]
  have hi : Integrable (fun ω => (X ω ^ 2 / s + s) / 2) μ :=
    ((hX2.div_const s).add (integrable_const s)).div_const 2
  have hXi : Integrable X μ := hi.mono' hXm (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hX0 ω)]; exact hpt ω)
  refine ⟨hXi, (integral_mono hXi hi hpt).trans ?_⟩
  rw [integral_div, integral_add (hX2.div_const s) (integrable_const s), integral_div, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have hss : s * s = M := Real.mul_self_sqrt hM.le
  rw [div_add' _ _ _ hs.ne', div_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma continuous_opn_Xof : Continuous fun y : Fin n × Fin p → ℝ => opn (Xof y) := by
  have : (fun y : Fin n × Fin p → ℝ => opn (Xof y)) = fun y =>
      ‖(LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (Matrix.toEuclideanLin.toLinearMap ∘ₗ
        (LinearMap.pi fun i => LinearMap.pi fun j => LinearMap.proj (i, j) :
          (Fin n × Fin p → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ))) y‖ := rfl
  rw [this]
  exact (LinearMap.continuous_of_finiteDimensional _).norm

/-- `E‖W‖² ≤ 32 c₁ (n + p)` for the unscaled Gaussian block of the noise. -/
lemma opn_sq_integral_le (hn : 0 < n) (hp : 0 < p) :
    Integrable (fun ω : Noise n p k → ℝ => opn (Xof fun e => ω (Sum.inl e)) ^ 2) (gaussV 1) ∧
    ∫ ω, opn (Xof fun e => ω (Sum.inl e)) ^ 2 ∂(gaussV (E := Noise n p k) 1) ≤ 2 * 16 * gm 1 * (n + p) := by
  set F : (Fin n × Fin p → ℝ) → ℝ := fun y => opn (Xof y) ^ 2
  have hFc : Continuous F := continuous_opn_Xof.pow 2
  have m1 := mp_sel' (σ := Noise n p k) (τ := Fin n × Fin p) (e := Sum.inl) Sum.inl_injective
  have hinj : Function.Injective fun t : Fin n × Fin p => iG (n := n) (p := p) t.1 t.2 := by
    intro a b h
    have : finProdFinEquiv a = finProdFinEquiv b := by
      apply Fin.ext; simpa [iG] using congrArg Fin.val h
    exact finProdFinEquiv.injective this
  have m2 := mp_sel' (σ := Fin (n * p + p + n + 1)) (τ := Fin n × Fin p) hinj
  have hgop : ∀ x : Fin (n * p + p + n + 1) → ℝ, gop (n := n) (p := p) x ^ (2 * 1) = F (fun t => x (iG t.1 t.2)) := by
    intro x; simp only [F, mul_one, gop, GxL, opn, LinearMap.coe_mk, AddHom.coe_mk]
    congr 2
  have hI := opnorm_moment (n := n) (p := p) hn hp (q := 1) one_pos
  simp only [pow_one] at hI
  have i2 : ∫ x, gop (n := n) (p := p) x ^ (2 * 1) ∂(gaussPi (n * p + p + n + 1)) = ∫ y, F y ∂(Measure.pi fun _ : Fin n × Fin p => gaussianReal 0 1) := by
    simp_rw [hgop]
    rw [← m2.map_eq, integral_map m2.measurable.aemeasurable hFc.aestronglyMeasurable]
  have i1 : ∫ ω, opn (Xof fun e => ω (Sum.inl e)) ^ 2 ∂(gaussV (E := Noise n p k) 1) = ∫ y, F y ∂(Measure.pi fun _ : Fin n × Fin p => gaussianReal 0 1) := by
    rw [← m1.map_eq, integral_map m1.measurable.aemeasurable hFc.aestronglyMeasurable]
  have hFint : Integrable F (Measure.pi fun _ : Fin n × Fin p => gaussianReal 0 1) := by
    have h := FrozenCGMT.Necessity.integrable_gop_pow (n := n) (p := p) (2 * 1)
    simp_rw [hgop] at h
    rw [← m2.map_eq]
    exact (integrable_map_measure hFc.aestronglyMeasurable m2.measurable.aemeasurable).2 h
  refine ⟨?_, by rw [i1, ← i2]; push_cast; linarith⟩
  rw [← m1.map_eq] at hFint
  exact (integrable_map_measure hFc.aestronglyMeasurable m1.measurable.aemeasurable).1 hFint

lemma frob_shell {m : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ} {L : Mat m k} (h : OnShell (m : ℝ) Q L) :
    √(frob L L) = √(m : ℝ) * √(trace Q) := by
  have e := frob_eq_trace L L
  rw [h, trace_smul, smul_eq_mul] at e
  rw [e]
  exact Real.sqrt_mul (Nat.cast_nonneg _) _

lemma dLR_left_le {L L' : Mat n k} {R R' : Mat p k} {δ : ℝ} (h : dLR L L' R R' ≤ δ) (hn : 0 < n) :
    √(frob (L - L') (L - L')) ≤ δ * √(n : ℝ) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h2 : 0 ≤ √(frob (R - R') (R - R')) / √(p : ℝ) := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have : √(frob (L - L') (L - L')) / √(n : ℝ) ≤ δ := by unfold dLR at h; linarith
  rwa [div_le_iff₀ hs] at this

lemma dLR_right_le {L L' : Mat n k} {R R' : Mat p k} {δ : ℝ} (h : dLR L L' R R' ≤ δ) (hp : 0 < p) :
    √(frob (R - R') (R - R')) ≤ δ * √(p : ℝ) := by
  have hs : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp)
  have h2 : 0 ≤ √(frob (L - L') (L - L')) / √(n : ℝ) := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have : √(frob (R - R') (R - R')) / √(p : ℝ) ≤ δ := by unfold dLR at h; linarith
  rwa [div_le_iff₀ hs] at this

/-- `‖g‖_F` and `‖h‖_F` for the noise. -/
noncomputable def gN (ω : Noise n p k → ℝ) : ℝ := √(frob (Xof fun e => ω (Sum.inr (Sum.inl e)) : Mat p k)
  (Xof fun e => ω (Sum.inr (Sum.inl e))))
noncomputable def hN (ω : Noise n p k → ℝ) : ℝ := √(frob (Xof fun e => ω (Sum.inr (Sum.inr e)) : Mat n k)
  (Xof fun e => ω (Sum.inr (Sum.inr e))))

lemma modulus_pt (hn : 0 < n) (hp : 0 < p) {QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ}
    {SL : Set (Mat n k)} {SR : Set (Mat p k)} (shL : ∀ L ∈ SL, OnShell (n : ℝ) QL L)
    (shR : ∀ R ∈ SR, OnShell (p : ℝ) QR R) {ϖ : ℝ → ℝ} (hmono : Monotone ϖ) {f : Mat n k → Mat p k → ℝ}
    (hf : ModCont ϖ SL SR f) {δ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ω : Noise n p k → ℝ)
    {L L' : Mat n k} {R R' : Mat p k} (hL : L ∈ SL) (hL' : L' ∈ SL) (hR : R ∈ SR) (hR' : R' ∈ SR)
    (hd : dLR L L' R R' ≤ δ) :
    |Hc Ah Bh f t ω L R - Hc Ah Bh f t ω L' R'| ≤
      δ * √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) * (√(trace QR) + √(trace QL)) +
        gN ω * √(frob Ah Ah) + hN ω * √(frob Bh Bh)) + n * ϖ δ := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hsn := Real.sqrt_pos.2 hnr
  have hsp := Real.sqrt_pos.2 hpr
  set W : Matrix (Fin n) (Fin p) ℝ := Xof fun e => ω (Sum.inl e)
  have hW : 0 ≤ opn W := norm_nonneg _
  have hdL := dLR_left_le hd hn
  have hdR := dLR_right_le hd hp
  have hδ : 0 ≤ δ := le_trans (by unfold dLR; positivity) hd
  -- the bilinear part
  have hZ : |Zc L R ω - Zc L' R' ω| ≤ δ * √(n : ℝ) * (opn W * (√(trace QR) + √(trace QL))) := by
    have e : Zc L R ω - Zc L' R' ω =
        (√(p : ℝ))⁻¹ * (trace ((L - L')ᵀ * W * R) + trace (L'ᵀ * W * (R - R'))) := by
      have e0 : trace (Lᵀ * W * R) - trace (L'ᵀ * W * R') =
          trace ((L - L')ᵀ * W * R) + trace (L'ᵀ * W * (R - R')) := by
        simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub]; ring
      simp only [Zc]; rw [← mul_sub]; exact congrArg _ e0
    rw [e, abs_mul, abs_inv, abs_of_pos hsp]
    have t1 := abs_trace_le_opn (L - L') W R
    have t2 := abs_trace_le_opn L' W (R - R')
    rw [frob_shell (shR R hR)] at t1
    rw [frob_shell (shL L' hL')] at t2
    have hb : |trace ((L - L')ᵀ * W * R) + trace (L'ᵀ * W * (R - R'))| ≤
        opn W * (δ * √(n : ℝ)) * (√(p : ℝ) * √(trace QR)) +
          opn W * (√(n : ℝ) * √(trace QL)) * (δ * √(p : ℝ)) := by
      refine (abs_add_le _ _).trans (add_le_add (t1.trans ?_) (t2.trans ?_))
      · gcongr
      · gcongr
    rw [inv_mul_le_iff₀ hsp]
    refine hb.trans (le_of_eq ?_)
    ring
  -- the frozen part
  have hPsi : |PsiC Ah Bh L R ω - PsiC Ah Bh L' R' ω| ≤
      δ * √(n : ℝ) * (gN ω * √(frob Ah Ah) + hN ω * √(frob Bh Bh)) := by
    have e : PsiC Ah Bh L R ω - PsiC Ah Bh L' R' ω =
        √((n : ℝ) / p) * frob (Xof fun e => ω (Sum.inr (Sum.inl e)) : Mat p k) ((R - R') * Ah) +
          frob (Xof fun e => ω (Sum.inr (Sum.inr e)) : Mat n k) ((L - L') * Bh) := by
      simp only [PsiC, PsiQ, frob_eq_sum_prod, Xof, Matrix.of_apply, Matrix.sub_mul, Matrix.sub_apply]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e]
    have a1 := abs_frob_mul_le (Xof fun e => ω (Sum.inr (Sum.inl e)) : Mat p k) (R - R') Ah
    have a2 := abs_frob_mul_le (Xof fun e => ω (Sum.inr (Sum.inr e)) : Mat n k) (L - L') Bh
    change _ ≤ gN ω * _ at a1
    change _ ≤ hN ω * _ at a2
    have hg0 : 0 ≤ gN ω := Real.sqrt_nonneg _
    have hh0 : 0 ≤ hN ω := Real.sqrt_nonneg _
    have hsα : √((n : ℝ) / p) * √(p : ℝ) = √(n : ℝ) := by
      rw [← Real.sqrt_mul (div_nonneg hnr.le hpr.le), div_mul_cancel₀ _ hpr.ne']
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have b1 : √((n : ℝ) / p) * |frob (Xof fun e => ω (Sum.inr (Sum.inl e)) : Mat p k) ((R - R') * Ah)| ≤
        √((n : ℝ) / p) * (gN ω * (δ * √(p : ℝ) * √(frob Ah Ah))) := by
      gcongr; exact a1.trans (by gcongr)
    have b2 : |frob (Xof fun e => ω (Sum.inr (Sum.inr e)) : Mat n k) ((L - L') * Bh)| ≤
        hN ω * (δ * √(n : ℝ) * √(frob Bh Bh)) := by
      refine a2.trans ?_; gcongr
    have : √((n : ℝ) / p) * (gN ω * (δ * √(p : ℝ) * √(frob Ah Ah))) =
        δ * (√((n : ℝ) / p) * √(p : ℝ)) * (gN ω * √(frob Ah Ah)) := by ring
    rw [hsα] at this
    nlinarith
  have hfd : |f L R - f L' R'| ≤ n * ϖ δ :=
    (hf L hL L' hL' R hR R' hR').trans (mul_le_mul_of_nonneg_left (hmono hd) hnr.le)
  have e : Hc Ah Bh f t ω L R - Hc Ah Bh f t ω L' R' =
      √t * (Zc L R ω - Zc L' R' ω) + √(1 - t) * (PsiC Ah Bh L R ω - PsiC Ah Bh L' R' ω) +
        (f L R - f L' R') := by simp only [Hc]; ring
  rw [e]
  have st : √t ≤ 1 := Real.sqrt_le_one.2 ht.2
  have st' : √(1 - t) ≤ 1 := Real.sqrt_le_one.2 (by linarith [ht.1])
  have c1 : |√t * (Zc L R ω - Zc L' R' ω)| ≤ δ * √(n : ℝ) * (opn W * (√(trace QR) + √(trace QL))) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) st).trans hZ
  have c2 : |√(1 - t) * (PsiC Ah Bh L R ω - PsiC Ah Bh L' R' ω)| ≤
      δ * √(n : ℝ) * (gN ω * √(frob Ah Ah) + hN ω * √(frob Bh Bh)) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) st').trans hPsi
  calc _ ≤ |√t * (Zc L R ω - Zc L' R' ω)| + |√(1 - t) * (PsiC Ah Bh L R ω - PsiC Ah Bh L' R' ω)| +
        |f L R - f L' R'| := abs_add_three _ _ _
    _ ≤ _ := by nlinarith

lemma sumsq_noise {τ : Type*} [Fintype τ] (e : τ → Noise n p k) :
    Integrable (fun ω : Noise n p k → ℝ => ∑ t, ω (e t) * ω (e t)) (gaussV 1) ∧
    ∫ ω, ∑ t, ω (e t) * ω (e t) ∂(gaussV (E := Noise n p k) 1) = Fintype.card τ := by
  refine ⟨integrable_finsetSum _ fun t _ => integrable_coord_mul 1 (e t) (e t), ?_⟩
  rw [integral_finsetSum _ fun t _ => integrable_coord_mul 1 (e t) (e t)]
  simp [cov_coord]

lemma gN_sq (ω : Noise n p k → ℝ) : gN ω ^ 2 = ∑ t : Fin p × Fin k, ω (Sum.inr (Sum.inl t)) * ω (Sum.inr (Sum.inl t)) := by
  rw [gN, Real.sq_sqrt (frob_self_nonneg _), frob_eq_sum_prod]; rfl

lemma hN_sq (ω : Noise n p k → ℝ) : hN ω ^ 2 = ∑ t : Fin n × Fin k, ω (Sum.inr (Sum.inr t)) * ω (Sum.inr (Sum.inr t)) := by
  rw [hN, Real.sq_sqrt (frob_self_nonneg _), frob_eq_sum_prod]; rfl

lemma continuous_gN : Continuous (gN (n := n) (p := p) (k := k)) := by
  unfold gN; simp only [frob, Xof, Matrix.of_apply]; fun_prop

lemma continuous_hN : Continuous (hN (n := n) (p := p) (k := k)) := by
  unfold hN; simp only [frob, Xof, Matrix.of_apply]; fun_prop

lemma continuous_Wop : Continuous fun ω : Noise n p k → ℝ => opn (Xof fun e => ω (Sum.inl e)) :=
  continuous_opn_Xof.comp (continuous_pi fun e => continuous_apply _)

lemma sqrt_mul_le_of {m x y : ℝ} (hm : 0 ≤ m) (hy : 0 ≤ y) (h : x ≤ m * y) : √m * √x ≤ m * √y := by
  rw [← Real.sqrt_mul hm]
  calc √(m * x) ≤ √(m * (m * y)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hm)
    _ = m * √y := by rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg m), Real.sqrt_mul_self hm]

/-- Expectation bounds for `‖W‖`, `‖g‖_F`, `‖h‖_F`. -/
lemma noise_expect (hn : 0 < n) (hp : 0 < p) :
    (Integrable (fun ω : Noise n p k → ℝ => opn (Xof fun e => ω (Sum.inl e))) (gaussV 1) ∧
      ∫ ω, opn (Xof fun e => ω (Sum.inl e)) ∂(gaussV (E := Noise n p k) 1) ≤ √((32 * gm 1 + 1) * (n + p))) ∧
    (Integrable (gN (n := n) (p := p) (k := k)) (gaussV 1) ∧
      ∫ ω, gN ω ∂(gaussV (E := Noise n p k) 1) ≤ √(p * k + 1)) ∧
    (Integrable (hN (n := n) (p := p) (k := k)) (gaussV 1) ∧
      ∫ ω, hN ω ∂(gaussV (E := Noise n p k) 1) ≤ √(n * k + 1)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hi, hI⟩ := opn_sq_integral_le (k := k) hn hp
    have hg := gm_nonneg 1
    exact integral_le_sqrt (fun ω => norm_nonneg _) continuous_Wop.aestronglyMeasurable hi (by positivity)
      (hI.trans (by nlinarith))
  · obtain ⟨hi, hI⟩ := sumsq_noise (n := n) (p := p) (k := k)
      (fun t : Fin p × Fin k => (Sum.inr (Sum.inl t) : Noise n p k))
    simp_rw [← gN_sq] at hi hI
    refine integral_le_sqrt (fun ω => Real.sqrt_nonneg _) continuous_gN.aestronglyMeasurable hi (by positivity)
      (by refine (le_of_eq hI).trans ?_; simp)
  · obtain ⟨hi, hI⟩ := sumsq_noise (n := n) (p := p) (k := k)
      (fun t : Fin n × Fin k => (Sum.inr (Sum.inr t) : Noise n p k))
    simp_rw [← hN_sq] at hi hI
    refine integral_le_sqrt (fun ω => Real.sqrt_nonneg _) continuous_hN.aestronglyMeasurable hi (by positivity)
      (by refine (le_of_eq hI).trans ?_; simp)

end Opn

end Modulus

/-- **`thm:mgordon`, Step 1** (the modulus of `H_t` at scale `δ`): `E ω_t ≤ n(Cδ + ϖ(δ))`, using `E‖X‖ ≤ C`
(`Gaussian/OpNorm*` in Paper I) and `E‖g‖_F ≤ √(pk)`, `E‖h‖_F ≤ √(nk)`. -/
theorem modulus_expect_le {k : ℕ} {α : ℝ} {QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ} {n p : ℕ → ℕ}
    {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)} (hS : ShellSeq k α QL QR Ah Bh n p SL SR)
    {ϖ : ℝ → ℝ} (hϖ : Modulus ϖ) {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ} (hf : ∀ j, ModCont ϖ (SL j) (SR j) (f j)) :
    ∃ C, ∀ j, ∀ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ ω, sSup {w | ∃ L ∈ SL j, ∃ L' ∈ SL j, ∃ R ∈ SR j, ∃ R' ∈ SR j, dLR L L' R R' ≤ δ ∧
          w = |Hc Ah Bh (f j) t ω L R - Hc Ah Bh (f j) t ω L' R'|} ∂(gaussV 1) ≤
        n j * (C * δ + ϖ δ) := by
  -- a uniform bound `p_j ≤ ρ n_j`
  have hu : Filter.Tendsto (fun j => ((n j : ℝ) / p j)⁻¹) Filter.atTop (nhds α⁻¹) :=
    hS.hnp.inv₀ hS.hα.ne'
  obtain ⟨ρ, hρ⟩ := hu.bddAbove_range
  have hpn : ∀ j, (p j : ℝ) ≤ ρ * n j := fun j => by
    have h : ((n j : ℝ) / p j)⁻¹ ≤ ρ := hρ ⟨j, rfl⟩
    have hn : (0 : ℝ) < n j := by exact_mod_cast (hS.hpos j).1
    rw [inv_div, div_le_iff₀ hn] at h; exact h
  have hρ0 : 0 ≤ ρ := by
    have h := hpn 0
    have hn : (0 : ℝ) < n 0 := by exact_mod_cast (hS.hpos 0).1
    have hp : (0 : ℝ) < p 0 := by exact_mod_cast (hS.hpos 0).2
    by_contra h'; push Not at h'; nlinarith
  set aW := √(trace QR) + √(trace QL)
  set aA := √(frob Ah Ah)
  set aB := √(frob Bh Bh)
  set c0 := 32 * gm 1 + 1
  refine ⟨aW * √(c0 * (1 + ρ)) + aA * √(ρ * k + 1) + aB * √((k : ℝ) + 1), fun j δ hδ t ht => ?_⟩
  obtain ⟨hn, hp⟩ := hS.hpos j
  have hnr : (0 : ℝ) < n j := by exact_mod_cast hn
  have hpr : (0 : ℝ) < p j := by exact_mod_cast hp
  have hnr1 : (1 : ℝ) ≤ n j := by exact_mod_cast hn
  have hc0 : 0 < c0 := by have := gm_nonneg 1; positivity
  obtain ⟨⟨iW, eW⟩, ⟨iG, eG⟩, ⟨iH, eH⟩⟩ := noise_expect (k := k) hn hp
  set B : (Noise (n j) (p j) k → ℝ) → ℝ := fun ω =>
    (δ * √(n j : ℝ) * aW) * opn (Xof fun e => ω (Sum.inl e)) + (δ * √(n j : ℝ) * aA) * gN ω +
      (δ * √(n j : ℝ) * aB) * hN ω + n j * ϖ δ
  have hBi : Integrable B (gaussV 1) :=
    (((iW.const_mul _).add (iG.const_mul _)).add (iH.const_mul _)).add (integrable_const _)
  have hpt : ∀ ω, ∀ w ∈ {w | ∃ L ∈ SL j, ∃ L' ∈ SL j, ∃ R ∈ SR j, ∃ R' ∈ SR j, dLR L L' R R' ≤ δ ∧
      w = |Hc Ah Bh (f j) t ω L R - Hc Ah Bh (f j) t ω L' R'|}, w ≤ B ω := by
    rintro ω _ ⟨L, hL, L', hL', R, hR, R', hR', hd, rfl⟩
    refine (modulus_pt hn hp (hS.shL j) (hS.shR j) hϖ.mono (hf j) ht ω hL hL' hR hR' hd).trans (le_of_eq ?_)
    simp only [B]; ring
  have hne : ∀ ω, (0 : ℝ) ∈ {w | ∃ L ∈ SL j, ∃ L' ∈ SL j, ∃ R ∈ SR j, ∃ R' ∈ SR j, dLR L L' R R' ≤ δ ∧
      w = |Hc Ah Bh (f j) t ω L R - Hc Ah Bh (f j) t ω L' R'|} := fun ω => by
    obtain ⟨L, hL⟩ := hS.neL j
    obtain ⟨R, hR⟩ := hS.neR j
    exact ⟨L, hL, L, hL, R, hR, R, hR, by simp [dLR, frob]; exact hδ.le, by simp⟩
  have hsup : ∀ ω, 0 ≤ sSup {w | ∃ L ∈ SL j, ∃ L' ∈ SL j, ∃ R ∈ SR j, ∃ R' ∈ SR j, dLR L L' R R' ≤ δ ∧
      w = |Hc Ah Bh (f j) t ω L R - Hc Ah Bh (f j) t ω L' R'|} ∧
      sSup {w | ∃ L ∈ SL j, ∃ L' ∈ SL j, ∃ R ∈ SR j, ∃ R' ∈ SR j, dLR L L' R R' ≤ δ ∧
      w = |Hc Ah Bh (f j) t ω L R - Hc Ah Bh (f j) t ω L' R'|} ≤ B ω := fun ω =>
    ⟨le_csSup ⟨B ω, hpt ω⟩ (hne ω), csSup_le ⟨0, hne ω⟩ (hpt ω)⟩
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => (hsup ω).1) hBi
    (Filter.Eventually.of_forall fun ω => (hsup ω).2)).trans ?_
  have hI : ∫ ω, B ω ∂(gaussV 1) = (δ * √(n j : ℝ) * aW) * ∫ ω, opn (Xof fun e => ω (Sum.inl e)) ∂(gaussV (E := Noise (n j) (p j) k) 1) +
      (δ * √(n j : ℝ) * aA) * ∫ ω, gN ω ∂(gaussV (E := Noise (n j) (p j) k) 1) + (δ * √(n j : ℝ) * aB) * ∫ ω, hN ω ∂(gaussV (E := Noise (n j) (p j) k) 1) +
        n j * ϖ δ := by
    simp only [B]
    have i1 : Integrable (fun ω : Noise (n j) (p j) k → ℝ =>
        (δ * √(n j : ℝ) * aW) * opn (Xof fun e => ω (Sum.inl e))) (gaussV 1) := iW.const_mul _
    have i2 : Integrable (fun ω : Noise (n j) (p j) k → ℝ =>
        (δ * √(n j : ℝ) * aW) * opn (Xof fun e => ω (Sum.inl e)) + (δ * √(n j : ℝ) * aA) * gN ω) (gaussV 1) :=
      i1.add (iG.const_mul _)
    have i3 : Integrable (fun ω : Noise (n j) (p j) k → ℝ =>
        (δ * √(n j : ℝ) * aW) * opn (Xof fun e => ω (Sum.inl e)) + (δ * √(n j : ℝ) * aA) * gN ω +
          (δ * √(n j : ℝ) * aB) * hN ω) (gaussV 1) := i2.add (iH.const_mul _)
    rw [integral_add i3 (integrable_const _), integral_add i2 (iH.const_mul _),
      integral_add i1 (iG.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const]
    simp
  rw [hI]
  have haW : 0 ≤ aW := by positivity
  have k1 : √(n j : ℝ) * √(c0 * (n j + p j)) ≤ n j * √(c0 * (1 + ρ)) :=
    sqrt_mul_le_of hnr.le (by positivity) (by nlinarith [hpn j])
  have k2 : √(n j : ℝ) * √(p j * k + 1) ≤ n j * √(ρ * k + 1) :=
    sqrt_mul_le_of hnr.le (by positivity) (by
      have := hpn j; have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [mul_le_mul_of_nonneg_right this hk])
  have k3 : √(n j : ℝ) * √(n j * k + 1) ≤ n j * √((k : ℝ) + 1) :=
    sqrt_mul_le_of hnr.le (by positivity) (by nlinarith)
  have hsn : 0 ≤ √(n j : ℝ) := Real.sqrt_nonneg _
  have t1 : (δ * √(n j : ℝ) * aW) * ∫ ω, opn (Xof fun e => ω (Sum.inl e)) ∂(gaussV (E := Noise (n j) (p j) k) 1) ≤
      δ * aW * (n j * √(c0 * (1 + ρ))) := by
    calc _ ≤ (δ * √(n j : ℝ) * aW) * √(c0 * (n j + p j)) := by gcongr
      _ = δ * aW * (√(n j : ℝ) * √(c0 * (n j + p j))) := by ring
      _ ≤ _ := by gcongr
  have t2 : (δ * √(n j : ℝ) * aA) * ∫ ω, gN ω ∂(gaussV (E := Noise (n j) (p j) k) 1) ≤ δ * aA * (n j * √(ρ * k + 1)) := by
    calc _ ≤ (δ * √(n j : ℝ) * aA) * √(p j * k + 1) := by gcongr
      _ = δ * aA * (√(n j : ℝ) * √(p j * k + 1)) := by ring
      _ ≤ _ := by gcongr
  have t3 : (δ * √(n j : ℝ) * aB) * ∫ ω, hN ω ∂(gaussV (E := Noise (n j) (p j) k) 1) ≤ δ * aB * (n j * √((k : ℝ) + 1)) := by
    calc _ ≤ (δ * √(n j : ℝ) * aB) * √(n j * k + 1) := by gcongr
      _ = δ * aB * (√(n j : ℝ) * √(n j * k + 1)) := by ring
      _ ≤ _ := by gcongr
  nlinarith

/-! ### Step 2: the perturbation of the outer level -/

/-- **`thm:mgordon`, Step 2**: `C_θ(R, R') = ∏_j ((Γ^{∘q}λʲ, λʲ))^{n_j}`, `Γ = RᵀR'/p`, is a positive
semi-definite kernel on any finite family of configurations (Schur product theorem). -/
theorem covMono_psd {p k : ℕ} {M : Type*} [Fintype M] (Rc : M → Mat p k) (q r : ℕ) (lam : Fin r → Fin k → ℝ)
    (ns : Fin r → ℕ) :
    (Matrix.of fun x y : M => covMono q lam ns (cg (p : ℝ) (Rc x) (Rc y))).PosSemidef := by
  classical
  -- the block Gram matrix `p⁻¹ Rcᵀ Rc` on `M × k`
  set B : Matrix (Fin p) (M × Fin k) ℝ := Matrix.of fun i x => Rc x.1 i x.2
  have hG : (Matrix.of fun x y : M × Fin k => cg (p : ℝ) (Rc x.1) (Rc y.1) x.2 y.2).PosSemidef := by
    have hp : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg p)
    have h1 := (posSemidef_conjTranspose_mul_self B).smul hp
    convert h1 using 1
    ext x y
    simp [cg, B, Matrix.mul_apply]
  have := posSemidef_prod_hpow Finset.univ
    (fun j => Matrix.of fun x y : M => ∑ a, ∑ b, lam j a * lam j b * cg (p : ℝ) (Rc x) (Rc y) a b ^ q)
    (fun j _ => lamCompress_psd hG q (lam j)) ns
  simpa [covMono] using this

/-- **`thm:mgordon`, Step 2**: on the shell the diagonal of `C_θ` is the constant `∏_j (Q^{∘q}λʲ, λʲ)^{n_j}`,
which is positive when `Q ≻ 0` and every `λʲ ≠ 0` (`Q^{∘q} ≻ 0` by the Schur product theorem). -/
theorem covMono_diag_pos {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.PosDef) (q r : ℕ) (hq : 1 ≤ q)
    (lam : Fin r → Fin k → ℝ) (hlam : ∀ j, lam j ≠ 0) (ns : Fin r → ℕ) : 0 < covMono q lam ns Q := by
  refine Finset.prod_pos fun j _ => pow_pos ?_ _
  have hP := (posDef_iff_dotProduct_mulVec.1 (posDef_hpow hQ q hq)).2 (hlam j)
  simp only [dotProduct, mulVec, star_trivial, of_apply, Finset.mul_sum] at hP
  exact hP.trans_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)

/-- The moment generating function of a linear form of a standard Gaussian vector:
`E exp(t⟨a, g⟩) = exp(t²‖a‖²/2)`. -/
lemma mgf_linform {D : ℕ} (a : Fin D → ℝ) (t : ℝ) :
    ∫ g, rexp (t * (a ⬝ᵥ g)) ∂(gaussPi D) = rexp (t ^ 2 * (a ⬝ᵥ a) / 2) := by
  have h1 : ∀ g : Fin D → ℝ, rexp (t * (a ⬝ᵥ g)) = ∏ i, (fun i x => rexp ((t * a i) * x)) i (g i) := fun g => by
    rw [dotProduct, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by ring_nf
  simp_rw [h1]
  have hp := integral_fintype_prod_eq_prod (μ := fun _ : Fin D => ProbabilityTheory.gaussianReal 0 1)
    (fun i x => rexp (t * a i * x))
  erw [hp]
  simp only [integral_exp_mul_gaussian]
  rw [← Real.exp_sum, dotProduct, Finset.mul_sum, Finset.sum_div]
  exact congrArg rexp (Finset.sum_congr rfl fun i _ => by ring)

lemma integrable_exp_linform {D : ℕ} (a : Fin D → ℝ) (t : ℝ) :
    Integrable (fun g => rexp (t * (a ⬝ᵥ g))) (gaussPi D) := by
  have h1 : (fun g : Fin D → ℝ => rexp (t * (a ⬝ᵥ g))) = fun g => ∏ i, (fun i x => rexp ((t * a i) * x)) i (g i) := by
    funext g
    rw [dotProduct, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by ring_nf
  rw [h1]
  exact Integrable.fintype_prod (μ := fun _ : Fin D => ProbabilityTheory.gaussianReal 0 1) (f := fun i x => rexp (t * a i * x))
    fun i => ProbabilityTheory.integrable_exp_mul_gaussianReal (t * a i)

/-- **`thm:mgordon`, Step 2** (Gaussian maximal inequality): for a centred Gaussian vector `Ag` on a finite
set with variances at most `σ²`, `E max_x |(Ag)_x| ≤ σ √(2 log(2|M|))`. -/
theorem gauss_max_le {M : Type*} [Fintype M] [Nonempty M] {N : ℕ} (A : Matrix M (Fin (N + 1)) ℝ) {σ : ℝ}
    (hσ : 0 ≤ σ) (hvar : ∀ x, (A * Aᵀ) x x ≤ σ ^ 2) :
    ∫ g, univ.sup' univ_nonempty (fun x => |(A *ᵥ g) x|) ∂(gaussPi (N + 1)) ≤
      σ * √(2 * log (2 * Fintype.card M)) := by
  set Y : M → (Fin (N + 1) → ℝ) → ℝ := fun x g => (fun j => A x j) ⬝ᵥ g
  show ∫ g, univ.sup' univ_nonempty (fun x => |Y x g|) ∂(gaussPi (N + 1)) ≤ _
  set Mx : (Fin (N + 1) → ℝ) → ℝ := fun g => univ.sup' univ_nonempty fun x => |Y x g|
  have hvar' : ∀ x, (fun j => A x j) ⬝ᵥ (fun j => A x j) ≤ σ ^ 2 := fun x => by
    exact hvar x
  have hcY : ∀ x, Continuous (Y x) := fun x => by
    show Continuous fun g : Fin (N + 1) → ℝ => ∑ j, A x j * g j
    fun_prop
  have hcM : Continuous Mx := by
    simp only [Mx]
    exact Continuous.finset_sup'_apply univ_nonempty fun x _ => (hcY x).abs
  have hM0 : ∀ g, 0 ≤ Mx g := fun g => by
    obtain ⟨x0⟩ := (inferInstance : Nonempty M)
    exact (abs_nonneg _).trans (Finset.le_sup' (fun x => |Y x g|) (Finset.mem_univ x0))
  rcases hσ.eq_or_lt with hσ0 | hσ0
  · -- `σ = 0`: every row vanishes
    subst hσ0
    have hrow : ∀ x, (fun j => A x j) = 0 := fun x =>
      dotProduct_self_eq_zero.1 (le_antisymm (by simpa using hvar' x)
        (Finset.sum_nonneg fun j _ => mul_self_nonneg _))
    have : ∀ g, Mx g = 0 := fun g => le_antisymm (Finset.sup'_le _ _ fun x _ => by simp [Y, hrow x]) (hM0 g)
    simp [Mx] at this ⊢
    simp [this]
  -- `σ > 0`
  set Lg := log (2 * Fintype.card M)
  have hcard : (1 : ℝ) ≤ Fintype.card M := by exact_mod_cast Fintype.card_pos
  have hL : 0 < Lg := Real.log_pos (by linarith)
  set lam := √(2 * Lg) / σ
  have hlam : 0 < lam := div_pos (Real.sqrt_pos.2 (by linarith)) hσ0
  -- pointwise: `exp(λ Mx) ≤ Σ_x (exp(λY_x) + exp(−λY_x))`
  set S : (Fin (N + 1) → ℝ) → ℝ := fun g => ∑ x, (rexp (lam * Y x g) + rexp (-lam * Y x g))
  have hpt : ∀ g, rexp (lam * Mx g) ≤ S g := fun g => by
    obtain ⟨x0, -, hx0⟩ := Finset.exists_mem_eq_sup' univ_nonempty fun x => |Y x g|
    have : rexp (lam * Mx g) ≤ rexp (lam * Y x0 g) + rexp (-lam * Y x0 g) := by
      simp only [Mx, hx0]
      rcases abs_choice (Y x0 g) with h | h <;> rw [h]
      · linarith [Real.exp_pos (-lam * Y x0 g)]
      · rw [show lam * -Y x0 g = -lam * Y x0 g by ring]; linarith [Real.exp_pos (lam * Y x0 g)]
    exact this.trans (Finset.single_le_sum (f := fun x => rexp (lam * Y x g) + rexp (-lam * Y x g))
      (fun x _ => by positivity) (Finset.mem_univ x0))
  have hSi : Integrable S (gaussPi (N + 1)) := integrable_finsetSum _ fun x _ =>
    (integrable_exp_linform _ lam).add (integrable_exp_linform _ (-lam))
  have hEi : Integrable (fun g => rexp (lam * Mx g)) (gaussPi (N + 1)) :=
    hSi.mono' ((Real.continuous_exp.comp (continuous_const.mul hcM)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt g)
  have hMi : Integrable Mx (gaussPi (N + 1)) := by
    refine (hEi.div_const lam).mono' hcM.aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hM0 g), le_div_iff₀ hlam]
    have := Real.add_one_le_exp (lam * Mx g)
    nlinarith [hM0 g]
  -- `E S ≤ 2|M| exp(λ²σ²/2)`
  have hES : ∫ g, S g ∂(gaussPi (N + 1)) ≤ 2 * Fintype.card M * rexp (lam ^ 2 * σ ^ 2 / 2) := by
    simp only [S]
    rw [integral_finsetSum (f := fun x g => rexp (lam * Y x g) + rexp (-lam * Y x g)) _ fun x _ => (integrable_exp_linform _ lam).add (integrable_exp_linform _ (-lam))]
    calc ∑ x, ∫ g, (rexp (lam * Y x g) + rexp (-lam * Y x g)) ∂(gaussPi (N + 1))
        ≤ ∑ _x : M, 2 * rexp (lam ^ 2 * σ ^ 2 / 2) := Finset.sum_le_sum fun x _ => by
          rw [integral_add (integrable_exp_linform _ lam) (integrable_exp_linform _ (-lam))]
          have e : ∫ g, rexp (lam * Y x g) ∂(gaussPi (N + 1)) + ∫ g, rexp (-lam * Y x g) ∂(gaussPi (N + 1)) =
              2 * rexp (lam ^ 2 * ((fun j => A x j) ⬝ᵥ (fun j => A x j)) / 2) := by
            rw [two_mul]
            exact congrArg₂ (· + ·) (mgf_linform (fun j => A x j) lam)
              ((mgf_linform (fun j => A x j) (-lam)).trans (by rw [neg_sq]))
          rw [e]
          gcongr
          exact hvar' x
      _ = _ := by simp; ring
  -- Jensen
  have hJ : rexp (∫ g, lam * Mx g ∂(gaussPi (N + 1))) ≤ ∫ g, rexp (lam * Mx g) ∂(gaussPi (N + 1)) :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) (hMi.const_mul lam) hEi
  have hchain : rexp (lam * ∫ g, Mx g ∂(gaussPi (N + 1))) ≤ 2 * Fintype.card M * rexp (lam ^ 2 * σ ^ 2 / 2) := by
    rw [← integral_const_mul]
    exact hJ.trans ((integral_mono hEi hSi hpt).trans hES)
  have hlog := Real.log_le_log (Real.exp_pos _) hchain
  rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
  -- `E Mx ≤ L/λ + λσ²/2 = σ√(2L)`
  have hsq : √(2 * Lg) * √(2 * Lg) = 2 * Lg := Real.mul_self_sqrt (by linarith)
  have hfin : lam * ∫ g, Mx g ∂(gaussPi (N + 1)) ≤ lam * (σ * √(2 * Lg)) := by
    have : lam * (σ * √(2 * Lg)) = Lg + lam ^ 2 * σ ^ 2 / 2 := by
      simp only [lam]; field_simp; rw [Real.sq_sqrt (by linarith)]; ring
    rw [this]; exact hlog
  exact le_of_mul_le_mul_left hfin hlam

/-! ### Step 3: fluctuations of the perturbed outer free energy -/

set_option maxHeartbeats 400000 in
/-- **`thm:mgordon`, Step 3** (Gaussian concentration in the `L¹` form), Euclidean version: if
`|F g₁ - F g₂| ≤ K ‖g₁ - g₂‖₂`, then `E|F - EF| ≤ K`. Proof: mollify `F` (`W2/Mollify`), apply the Gaussian Poincaré
inequality to the mollification, then `E|X| ≤ E X²/(2K) + K/2`. -/
theorem fluct_le_euclid_lip {N : ℕ} {F : (Fin (N + 1) → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ g₁ g₂, |F g₁ - F g₂| ≤ K * √(∑ i : Fin (N + 1), (g₁ i - g₂ i) ^ 2)) :
    ∫ g, |F g - ∫ g', F g' ∂(gaussPi (N + 1))| ∂(gaussPi (N + 1)) ≤ K := by
  set γ := gaussPi (N + 1)
  by_cases hK0 : K = 0
  · have hconst : ∀ g, F g = F 0 := fun g => by
      have hd := hF g 0
      rw [hK0, zero_mul] at hd
      linarith [abs_nonneg (F g - F 0), abs_eq_zero.1 (le_antisymm hd (abs_nonneg _))]
    simp only [hconst, integral_const, probReal_univ, one_smul, sub_self, abs_zero]
    exact hK
  have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
  have hF_lip_abs : ∀ g₁ g₂, |F g₁ - F g₂| ≤ (K * √((N + 1 : ℕ) : ℝ)) * ‖g₁ - g₂‖ := fun g₁ g₂ => by
    refine (hF g₁ g₂).trans ?_
    have hsum : ∑ i : Fin (N + 1), (g₁ i - g₂ i) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) * ‖g₁ - g₂‖ ^ 2 := by
      calc ∑ i : Fin (N + 1), (g₁ i - g₂ i) ^ 2
          ≤ ∑ _i : Fin (N + 1), ‖g₁ - g₂‖ ^ 2 := sum_le_sum fun i _ => by
            have h1 : |g₁ i - g₂ i| ≤ ‖g₁ - g₂‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (g₁ - g₂) i
            have : (g₁ i - g₂ i) ^ 2 = |g₁ i - g₂ i| ^ 2 := (sq_abs _).symm
            rw [this]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = ((N + 1 : ℕ) : ℝ) * ‖g₁ - g₂‖ ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsq : √(∑ i : Fin (N + 1), (g₁ i - g₂ i) ^ 2) ≤ √((N + 1 : ℕ) : ℝ) * ‖g₁ - g₂‖ := by
      calc √(∑ i : Fin (N + 1), (g₁ i - g₂ i) ^ 2)
          ≤ √(((N + 1 : ℕ) : ℝ) * ‖g₁ - g₂‖ ^ 2) := Real.sqrt_le_sqrt hsum
        _ = √((N + 1 : ℕ) : ℝ) * ‖g₁ - g₂‖ := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    calc K * √(∑ i : Fin (N + 1), (g₁ i - g₂ i) ^ 2)
        ≤ K * (√((N + 1 : ℕ) : ℝ) * ‖g₁ - g₂‖) := mul_le_mul_of_nonneg_left hsq hK
      _ = (K * √((N + 1 : ℕ) : ℝ)) * ‖g₁ - g₂‖ := by ring
  have hF_cont : Continuous F := by
    refine Metric.continuous_iff.2 fun g ε hε => ?_
    set L := K * √((N + 1 : ℕ) : ℝ) + 1
    refine ⟨ε / L, by positivity, fun g' hg' => ?_⟩
    rw [Real.dist_eq]
    have h1 := hF_lip_abs g' g
    rw [dist_eq_norm] at hg'
    calc |F g' - F g| ≤ (K * √((N + 1 : ℕ) : ℝ)) * ‖g' - g‖ := h1
      _ ≤ L * ‖g' - g‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hg' (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hF_pg : PolyGrowth F := ⟨|F 0| + K * √((N + 1 : ℕ) : ℝ), 1, fun g => by
    rw [pow_one]
    have h1 := hF_lip_abs g 0
    rw [sub_zero] at h1
    have h2 : |F g| ≤ |F 0| + (K * √((N + 1 : ℕ) : ℝ)) * ‖g‖ := by linarith [abs_sub_abs_le_abs_sub (F g) (F 0)]
    nlinarith [norm_nonneg g, abs_nonneg (F 0), hK, Real.sqrt_nonneg ((N + 1 : ℕ) : ℝ)]⟩
  have hF_int : Integrable F γ := hF_pg.integrable hF_cont.aestronglyMeasurable
  -- Lift `F` to `EuclideanSpace ℝ (Fin (N + 1))`
  let e2 : (Fin (N + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm.toContinuousLinearEquiv
  let φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun x => F (e2.symm x)
  have hφ_lip : FrozenCGMT.Bridge.IsLip φ K := fun x y => by
    have hnorm : √(∑ i : Fin (N + 1), (e2.symm x i - e2.symm y i) ^ 2) = ‖x - y‖ := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      simp [e2, Real.norm_eq_abs, sq_abs]
    rw [← hnorm]
    exact hF (e2.symm x) (e2.symm y)
  -- Prove `E|F - EF| ≤ K + ε` for every `ε > 0`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := ε / (2 * K)
  have hδ : 0 < δ := by positivity
  let Fδ : (Fin (N + 1) → ℝ) → ℝ := fun g => FrozenCGMT.Bridge.molF φ δ (e2 g)
  have hFδ_c2 : ContDiff ℝ 2 Fδ :=
    (FrozenCGMT.Bridge.contDiff_molF hδ hK hφ_lip).comp e2.contDiff
  have hFδ_approx : ∀ g, |Fδ g - F g| ≤ K * δ := fun g => by
    have h := FrozenCGMT.Bridge.molF_approx hδ hK hφ_lip (e2 g)
    simpa [Fδ, φ] using h
  have hFδ_pg : PolyGrowth Fδ := ⟨|F 0| + K * δ + K * √((N + 1 : ℕ) : ℝ), 1, fun g => by
    rw [pow_one]
    have h1 := hFδ_approx g
    have h2 := hF_lip_abs g 0
    rw [sub_zero] at h2
    have h3 : |Fδ g| ≤ |F 0| + K * δ + K * √((N + 1 : ℕ) : ℝ) * ‖g‖ := by
      linarith [abs_sub_abs_le_abs_sub (Fδ g) (F g), abs_sub_abs_le_abs_sub (F g) (F 0)]
    have hKδ : 0 ≤ (K : ℝ) * δ := mul_nonneg hK hδ.le
    have hKs : 0 ≤ K * √((N + 1 : ℕ) : ℝ) := mul_nonneg hK (Real.sqrt_nonneg _)
    nlinarith [norm_nonneg g, abs_nonneg (F 0), mul_nonneg hKs (norm_nonneg g),
      mul_nonneg (add_nonneg (abs_nonneg (F 0)) hKδ) (norm_nonneg g)]⟩
  have hFδ_int : Integrable Fδ γ := hFδ_pg.integrable hFδ_c2.continuous.aestronglyMeasurable
  -- Partial derivatives of `Fδ`
  have hpd_eq : ∀ a g, pd Fδ a g = (FrozenCGMT.Bridge.molG φ δ (e2 g)).ofLp a := fun a g => by
    have hd1 := FrozenCGMT.Bridge.hasFDerivAt_molF hδ hK hφ_lip (e2 g)
    have hd2 : HasFDerivAt Fδ ((FrozenCGMT.Bridge.molD φ δ (e2 g)).comp e2.toContinuousLinearMap) g :=
      hd1.comp g e2.hasFDerivAt
    rw [pd, hd2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    have hdual : FrozenCGMT.Bridge.molD φ δ (e2 g) (e2 (Pi.single a 1)) =
        inner ℝ (FrozenCGMT.Bridge.molG φ δ (e2 g)) (e2 (Pi.single a 1)) := by
      simp [FrozenCGMT.Bridge.molG, InnerProductSpace.toDual_symm_apply]
    rw [hdual, PiLp.inner_apply]
    have hsing : ∀ i : Fin (N + 1), (e2 (Pi.single a 1)).ofLp i = if i = a then (1 : ℝ) else 0 := fun i => by
      simp [e2]
    simp only [hsing, RCLike.inner_apply, conj_trivial, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  have hgrad_sq : ∀ g, ∑ a : Fin (N + 1), pd Fδ a g ^ 2 ≤ (K : ℝ) ^ 2 := fun g => by
    simp_rw [hpd_eq]
    have hnorm_sq : ∑ a : Fin (N + 1), (FrozenCGMT.Bridge.molG φ δ (e2 g)).ofLp a ^ 2 =
        ‖FrozenCGMT.Bridge.molG φ δ (e2 g)‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq]
    have hmolD_le : ‖FrozenCGMT.Bridge.molG φ δ (e2 g)‖ ≤ K := by
      simp only [FrozenCGMT.Bridge.molG, LinearIsometryEquiv.norm_map,
        ← FrozenCGMT.Bridge.fderiv_molF hδ hK hφ_lip]
      refine norm_fderiv_le_of_lip' ℝ hK (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact FrozenCGMT.Bridge.molF_lip hδ hK hφ_lip x (e2 g)
    exact pow_le_pow_left₀ (norm_nonneg _) hmolD_le 2
  have hpd_pg : ∀ a, PolyGrowth (pd Fδ a) := fun a => ⟨K, 0, fun g => by
    rw [pow_zero, mul_one]
    have hsq : pd Fδ a g ^ 2 ≤ (K : ℝ) ^ 2 :=
      (single_le_sum (f := fun i => pd Fδ i g ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)).trans (hgrad_sq g)
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (pd Fδ a g), hK]⟩
  have hpd2_pg : ∀ a b, PolyGrowth (pd (pd Fδ a) b) := fun a b => by
    set L2 := FrozenCGMT.Bridge.cK (Fin (N + 1)) * K / δ
    have hL2 : 0 ≤ L2 := by
      have := FrozenCGMT.Bridge.cK_nonneg (K := Fin (N + 1)); positivity
    refine ⟨L2 * ‖e2 (Pi.single b 1)‖, 0, fun g => ?_⟩
    rw [pow_zero, mul_one]
    have hlip_pd : ∀ g₁ g₂, |pd Fδ a g₁ - pd Fδ a g₂| ≤ L2 * ‖e2 g₁ - e2 g₂‖ := fun g₁ g₂ => by
      rw [hpd_eq a g₁, hpd_eq a g₂]
      have h1 : |(FrozenCGMT.Bridge.molG φ δ (e2 g₁)).ofLp a - (FrozenCGMT.Bridge.molG φ δ (e2 g₂)).ofLp a| ≤
          ‖FrozenCGMT.Bridge.molG φ δ (e2 g₁) - FrozenCGMT.Bridge.molG φ δ (e2 g₂)‖ :=
        PiLp.norm_apply_le (FrozenCGMT.Bridge.molG φ δ (e2 g₁) - FrozenCGMT.Bridge.molG φ δ (e2 g₂)) a
      refine h1.trans ?_
      simp only [FrozenCGMT.Bridge.molG, ← map_sub, LinearIsometryEquiv.norm_map]
      exact FrozenCGMT.Bridge.molD_lip hδ hK hφ_lip (e2 g₁) (e2 g₂)
    have hcd1 : ContDiff ℝ 1 (pd Fδ a) :=
      (hFδ_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hdiff : DifferentiableAt ℝ (pd Fδ a) g := (hcd1.differentiable (by norm_num)) g
    have hline : HasDerivAt (fun t : ℝ => pd Fδ a (g + t • Pi.single b 1)) (pd (pd Fδ a) b g) 0 := by
      have := hasDerivAt_line (G := pd Fδ a) (z := g) hdiff (Pi.single b 1)
      simpa [pd] using this
    have hbd : ∀ t : ℝ, |pd Fδ a (g + t • Pi.single b 1) - pd Fδ a g| ≤
        (L2 * ‖e2 (Pi.single b 1)‖) * |t| := fun t => by
      have h := hlip_pd (g + t • Pi.single b 1) g
      rw [map_add, map_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
      linarith
    have hderiv_le : ‖pd (pd Fδ a) b g‖ ≤ L2 * ‖e2 (Pi.single b 1)‖ := by
      have hlim : Tendsto (fun t : ℝ => ‖(t⁻¹) • (pd Fδ a (g + t • Pi.single b 1) - pd Fδ a g)‖)
          (𝓝[≠] 0) (𝓝 ‖pd (pd Fδ a) b g‖) := by
        simpa only [zero_add, zero_smul, add_zero] using hline.tendsto_slope_zero.norm
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      calc |t|⁻¹ * |pd Fδ a (g + t • Pi.single b 1) - pd Fδ a g|
          ≤ |t|⁻¹ * ((L2 * ‖e2 (Pi.single b 1)‖) * |t|) :=
            mul_le_mul_of_nonneg_left (hbd t) (by positivity)
        _ = L2 * ‖e2 (Pi.single b 1)‖ := by
            have ht' : |t| ≠ 0 := abs_ne_zero.2 ht
            field_simp [ht']
    simpa [Real.norm_eq_abs] using hderiv_le
  -- Apply Gaussian Poincaré to `Fδ`
  have hpoinc := gaussian_poincare hFδ_c2 hFδ_pg hpd_pg hpd2_pg
  have hpd_sq_int : ∀ a, Integrable (fun g => pd Fδ a g ^ 2) γ := fun a =>
    ((hpd_pg a).pow 2).integrable (((hFδ_c2.continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2).aestronglyMeasurable
  have hvar_le : ∫ g, (Fδ g - ∫ g', Fδ g' ∂γ) ^ 2 ∂γ ≤ (K : ℝ) ^ 2 := by
    set μδ := ∫ g', Fδ g' ∂γ
    have hsq_int : Integrable (fun g => Fδ g ^ 2) γ :=
      (hFδ_pg.pow 2).integrable (hFδ_c2.continuous.pow 2).aestronglyMeasurable
    have hexp : ∫ g, (Fδ g - μδ) ^ 2 ∂γ = (∫ g, Fδ g ^ 2 ∂γ) - μδ ^ 2 := by
      have hrw : ∀ g, (Fδ g - μδ) ^ 2 = Fδ g ^ 2 - 2 * μδ * Fδ g + μδ ^ 2 := fun g => by ring
      simp_rw [hrw]
      have hsub_int : Integrable (fun g => Fδ g ^ 2 - 2 * μδ * Fδ g) γ :=
        hsq_int.sub (hFδ_int.const_mul (2 * μδ))
      rw [integral_add hsub_int (integrable_const _),
        integral_sub hsq_int (hFδ_int.const_mul (2 * μδ)), integral_const_mul, integral_const]
      simp [μδ]; ring
    rw [hexp]
    refine hpoinc.trans ?_
    rw [← integral_finsetSum univ fun a _ => hpd_sq_int a]
    calc ∫ g, ∑ a : Fin (N + 1), pd Fδ a g ^ 2 ∂γ
        ≤ ∫ _g, (K : ℝ) ^ 2 ∂γ :=
          integral_mono (integrable_finsetSum univ fun a _ => hpd_sq_int a) (integrable_const _) hgrad_sq
      _ = (K : ℝ) ^ 2 := by simp [γ]
  -- AM-GM: `|t| ≤ t^2 / (2K) + K / 2`, so `E|Fδ - EFδ| ≤ K`
  have hFδ_fluct : ∫ g, |Fδ g - ∫ g', Fδ g' ∂γ| ∂γ ≤ K := by
    set μδ := ∫ g', Fδ g' ∂γ
    have hpt : ∀ g, |Fδ g - μδ| ≤ (Fδ g - μδ) ^ 2 / (2 * K) + K / 2 := fun g => by
      have hsq : 0 ≤ (|Fδ g - μδ| - K) ^ 2 := sq_nonneg _
      have hab : |Fδ g - μδ| ^ 2 = (Fδ g - μδ) ^ 2 := sq_abs _
      have : |Fδ g - μδ| * (2 * K) ≤ (Fδ g - μδ) ^ 2 + (K : ℝ) ^ 2 := by nlinarith
      have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).2 this
      have hrw : ((Fδ g - μδ) ^ 2 + (K : ℝ) ^ 2) / (2 * K) = (Fδ g - μδ) ^ 2 / (2 * K) + K / 2 := by
        field_simp [hKpos.ne']
      linarith
    have hpg_sub : PolyGrowth (fun g => Fδ g - μδ) := by
      obtain ⟨C, m, hC⟩ := hFδ_pg
      refine ⟨C + |μδ|, m, fun g => ?_⟩
      have h1 : (1 : ℝ) ≤ (1 + ‖g‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg g])
      have h2 := hC g
      calc |Fδ g - μδ| ≤ |Fδ g| + |μδ| := abs_sub _ _
        _ ≤ C * (1 + ‖g‖) ^ m + |μδ| * (1 + ‖g‖) ^ m := by nlinarith [abs_nonneg μδ]
        _ = (C + |μδ|) * (1 + ‖g‖) ^ m := by ring
    have hint_sq : Integrable (fun g => (Fδ g - μδ) ^ 2) γ :=
      (hpg_sub.pow 2).integrable
        ((hFδ_c2.continuous.sub continuous_const).pow 2).aestronglyMeasurable
    have hint_div : Integrable (fun g => (Fδ g - μδ) ^ 2 / (2 * (K : ℝ))) γ :=
      hint_sq.div_const (2 * (K : ℝ))
    have hint_rhs : Integrable (fun g => (Fδ g - μδ) ^ 2 / (2 * (K : ℝ)) + (K : ℝ) / 2) γ :=
      hint_div.add (integrable_const ((K : ℝ) / 2))
    calc ∫ g, |Fδ g - μδ| ∂γ
        ≤ ∫ g, ((Fδ g - μδ) ^ 2 / (2 * (K : ℝ)) + (K : ℝ) / 2) ∂γ :=
          integral_mono (hFδ_int.sub (integrable_const μδ)).abs hint_rhs hpt
      _ = (∫ g, (Fδ g - μδ) ^ 2 ∂γ) / (2 * (K : ℝ)) + (K : ℝ) / 2 := by
          rw [integral_add hint_div (integrable_const ((K : ℝ) / 2)), integral_div, integral_const]
          simp [γ]
      _ ≤ (K : ℝ) ^ 2 / (2 * (K : ℝ)) + (K : ℝ) / 2 := by gcongr
      _ = K := by field_simp [hKpos.ne']; ring
  -- Transfer from `Fδ` back to `F`
  have hmean_diff : |∫ g', Fδ g' ∂γ - ∫ g', F g' ∂γ| ≤ K * δ := by
    rw [← integral_sub hFδ_int hF_int]
    calc |∫ g', (Fδ g' - F g') ∂γ|
        ≤ ∫ g', |Fδ g' - F g'| ∂γ := abs_integral_le_integral_abs
      _ ≤ ∫ _g', (K : ℝ) * δ ∂γ := integral_mono (hFδ_int.sub hF_int).abs (integrable_const _) hFδ_approx
      _ = K * δ := by simp [γ]
  have hpt_diff : ∀ g, |F g - ∫ g', F g' ∂γ| ≤ |Fδ g - ∫ g', Fδ g' ∂γ| + 2 * (K * δ) := fun g => by
    have h1 := hFδ_approx g
    have h2 : F g - ∫ g', F g' ∂γ =
        (Fδ g - ∫ g', Fδ g' ∂γ) - (Fδ g - F g) + (∫ g', Fδ g' ∂γ - ∫ g', F g' ∂γ) := by ring
    rw [h2]
    have h3 : |(Fδ g - ∫ g', Fδ g' ∂γ) - (Fδ g - F g) + (∫ g', Fδ g' ∂γ - ∫ g', F g' ∂γ)| ≤
        |Fδ g - ∫ g', Fδ g' ∂γ| + |Fδ g - F g| + |∫ g', Fδ g' ∂γ - ∫ g', F g' ∂γ| := by
      linarith [abs_add_le ((Fδ g - ∫ g', Fδ g' ∂γ) - (Fδ g - F g)) (∫ g', Fδ g' ∂γ - ∫ g', F g' ∂γ),
        abs_sub (Fδ g - ∫ g', Fδ g' ∂γ) (Fδ g - F g)]
    linarith
  have h2Kδ : 2 * ((K : ℝ) * δ) = ε := by simp only [δ]; field_simp [hKpos.ne']
  have hint_absδ : Integrable (fun g => |Fδ g - ∫ g', Fδ g' ∂γ|) γ :=
    (hFδ_int.sub (integrable_const _)).abs
  calc ∫ g, |F g - ∫ g', F g' ∂γ| ∂γ
      ≤ ∫ g, (|Fδ g - ∫ g', Fδ g' ∂γ| + 2 * (K * δ)) ∂γ :=
        integral_mono (hF_int.sub (integrable_const _)).abs (hint_absδ.add (integrable_const _)) hpt_diff
    _ = (∫ g, |Fδ g - ∫ g', Fδ g' ∂γ| ∂γ) + 2 * (K * δ) := by
        rw [integral_add hint_absδ (integrable_const _), integral_const]
        simp [γ]
    _ ≤ K + ε := by linarith

/-- **`thm:mgordon`, Step 3**: `E|F − EF| ≤ K` for `F` `K`-Lipschitz (sup norm on `ℝ^{N+1}`; the Euclidean form
`fluct_le_euclid_lip` is stronger). -/
theorem fluct_le_lipschitz {N : ℕ} {F : (Fin (N + 1) → ℝ) → ℝ} {K : NNReal} (hF : LipschitzWith K F) :
    ∫ g, |F g - ∫ g', F g' ∂(gaussPi (N + 1))| ∂(gaussPi (N + 1)) ≤ K := by
  refine fluct_le_euclid_lip K.coe_nonneg fun g₁ g₂ => ?_
  have h1 : |F g₁ - F g₂| ≤ K * ‖g₁ - g₂‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hF.dist_le_mul g₁ g₂
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => (g₁ i - g₂ i) ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ i))

/-! ### Step 4: symmetrization -/

section Step4

variable {Ω : Type*} [MeasurableSpace Ω] {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M] {p k : ℕ}

/-- `E⟨F((Γ_R^{ℓℓ'})_{ℓ,ℓ'<s})⟩` for replicas from random weights `G` on configurations `Rc` (overlaps `RᵀR'/p`). -/
def ovAvg (P : Measure Ω) (G : Ω → M → ℝ) (Rc : M → Mat p k) (s : ℕ)
    (F : (Fin s → Fin s → Matrix (Fin k) (Fin k) ℝ) → ℝ) : ℝ :=
  ∫ ω, repAvg (G ω) s (fun σ => F (fun l l' => cg (p : ℝ) (Rc (σ l)) (Rc (σ l')))) ∂P

/-- The GG defect of the overlap array, for a covariance function `Cf` of the overlap and a test function `Φ` of the
overlaps of `s` replicas (all terms written with `s + 1` replicas). -/
def ggDefectOv (P : Measure Ω) (G : Ω → M → ℝ) (Rc : M → Mat p k) (s : ℕ)
    (Φ : (Fin s → Fin s → Matrix (Fin k) (Fin k) ℝ) → ℝ) (Cf : Matrix (Fin k) (Fin k) ℝ → ℝ) : ℝ :=
  ovAvg P G Rc (s + 1) (fun Γ => Φ (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l')) * Cf (Γ 0 (Fin.last s))) -
    1 / s * ovAvg P G Rc (s + 1) (fun Γ => Φ (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l'))) *
      ovAvg P G Rc 2 (fun Γ => Cf (Γ 0 1)) -
    1 / s * ∑ ℓ ∈ univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s),
      ovAvg P G Rc (s + 1) (fun Γ => Φ (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l')) * Cf (Γ 0 ℓ))

private def unif01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma isProb_unif01 : IsProbabilityMeasure unif01 := by
  constructor
  rw [unif01, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private def unifSeq : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => unif01)

private lemma isProb_unifSeq : IsProbabilityMeasure unifSeq := by
  have := isProb_unif01
  unfold unifSeq
  infer_instance

private def cdfFin {M : Type*} [Fintype M] (e : Fin (Fintype.card M) ≃ M) (w : M → ℝ) (i : ℕ) : ℝ :=
  ∑ l ∈ univ.filter (fun l : Fin (Fintype.card M) => (l : ℕ) < i), w (e l)

private def invCDF {M : Type*} [Fintype M] [Nonempty M] (e : Fin (Fintype.card M) ≃ M) (w : M → ℝ) (r : ℝ) : M :=
  e ⟨min (univ.filter fun l : Fin (Fintype.card M) => cdfFin e w ((l : ℕ) + 1) ≤ r).card (Fintype.card M - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt Fintype.card_pos Nat.zero_lt_one)⟩

private lemma invCDF_preimage_measurable {Ω : Type*} [MeasurableSpace Ω] {M : Type*} [Fintype M] [Nonempty M]
    (e : Fin (Fintype.card M) ≃ M) {w : Ω → M → ℝ} (hw : ∀ x, Measurable (fun ω => w ω x))
    (s : Set M) :
    MeasurableSet ((fun z : Ω × ℝ => invCDF e (w z.1) z.2) ⁻¹' s) := by
  classical
  have hcdf_m : ∀ l : Fin (Fintype.card M), Measurable (fun z : Ω × ℝ => cdfFin e (w z.1) ((l : ℕ) + 1)) := fun l =>
    Finset.measurable_sum _ fun j _ => (hw (e j)).comp measurable_fst
  have hcard_m : Measurable (fun z : Ω × ℝ =>
      (univ.filter fun l : Fin (Fintype.card M) => cdfFin e (w z.1) ((l : ℕ) + 1) ≤ z.2).card) := by
    have hcard_eq : (fun z : Ω × ℝ =>
        (univ.filter fun l : Fin (Fintype.card M) => cdfFin e (w z.1) ((l : ℕ) + 1) ≤ z.2).card) =
        fun z => ∑ l : Fin (Fintype.card M), if cdfFin e (w z.1) ((l : ℕ) + 1) ≤ z.2 then 1 else 0 := by
      ext z; rw [Finset.card_filter]
    rw [hcard_eq]
    refine Finset.measurable_sum univ fun l _ => ?_
    exact Measurable.ite (measurableSet_le (hcdf_m l) measurable_snd) measurable_const measurable_const
  have hmem : ∀ z : Ω × ℝ, invCDF e (w z.1) z.2 ∈ s ↔
      ∃ m : Fin (Fintype.card M), e m ∈ s ∧
        min (univ.filter fun l : Fin (Fintype.card M) => cdfFin e (w z.1) ((l : ℕ) + 1) ≤ z.2).card
          (Fintype.card M - 1) = m.1 := fun z => by
    constructor
    · intro hz
      refine ⟨⟨min (univ.filter fun l : Fin (Fintype.card M) => cdfFin e (w z.1) ((l : ℕ) + 1) ≤ z.2).card
        (Fintype.card M - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt Fintype.card_pos Nat.zero_lt_one)⟩, hz, rfl⟩
    · rintro ⟨m, hm, heq⟩
      have hfin : (⟨min (univ.filter fun l : Fin (Fintype.card M) => cdfFin e (w z.1) ((l : ℕ) + 1) ≤ z.2).card
          (Fintype.card M - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt Fintype.card_pos Nat.zero_lt_one)⟩ :
          Fin (Fintype.card M)) = m := Fin.ext heq
      simp only [invCDF, hfin]; exact hm
  have hpre : (fun z : Ω × ℝ => invCDF e (w z.1) z.2) ⁻¹' s =
      ⋃ m ∈ univ.filter (fun m : Fin (Fintype.card M) => e m ∈ s),
        {z : Ω × ℝ | min (univ.filter fun l : Fin (Fintype.card M) => cdfFin e (w z.1) ((l : ℕ) + 1) ≤ z.2).card
          (Fintype.card M - 1) = m.1} := by
    ext z; simp [hmem]
  rw [hpre]
  have hmin_m : Measurable (fun z : Ω × ℝ =>
      min (univ.filter fun l : Fin (Fintype.card M) => cdfFin e (w z.1) ((l : ℕ) + 1) ≤ z.2).card
        (Fintype.card M - 1)) :=
    (measurable_from_top (f := fun n : ℕ => min n (Fintype.card M - 1))).comp hcard_m
  exact MeasurableSet.biUnion (Set.to_countable _) fun m _ =>
    measurableSet_eq_fun hmin_m measurable_const

private lemma invCDF_measurable_const {M : Type*} [Fintype M] [Nonempty M]
    [MeasurableSpace M] [DiscreteMeasurableSpace M]
    (e : Fin (Fintype.card M) ≃ M) (w : M → ℝ) :
    Measurable (invCDF e w) := by
  intro s _
  have h1 : MeasurableSet ((fun z : Unit × ℝ => invCDF e w z.2) ⁻¹' s) :=
    invCDF_preimage_measurable (Ω := Unit) e (w := fun _ => w) (fun _ => measurable_const) s
  have h2 : (fun r : ℝ => ((), r)) ⁻¹' ((fun z : Unit × ℝ => invCDF e w z.2) ⁻¹' s) = invCDF e w ⁻¹' s := rfl
  rw [← h2]
  exact (measurable_const.prodMk measurable_id) h1

private lemma invCDF_eq_of_mem {M : Type*} [Fintype M] [Nonempty M] (e : Fin (Fintype.card M) ≃ M)
    {w : M → ℝ} (hw0 : ∀ x, 0 ≤ w x) (i : Fin (Fintype.card M)) {r : ℝ}
    (hr1 : cdfFin e w i.1 ≤ r) (hr2 : r < cdfFin e w (i.1 + 1)) :
    invCDF e w r = e i := by
  have hmono : Monotone (cdfFin e w) := fun a b hab =>
    sum_le_sum_of_subset_of_nonneg (fun l hl => by
      simp only [mem_filter, mem_univ, true_and] at hl ⊢; omega) (fun l _ _ => hw0 _)
  have hfilt : (univ.filter fun l : Fin (Fintype.card M) => cdfFin e w ((l : ℕ) + 1) ≤ r) =
      univ.filter (fun l : Fin (Fintype.card M) => (l : ℕ) < i.1) := by
    ext l; simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hl; by_contra hge; push Not at hge
      have := hmono (show i.1 + 1 ≤ l.1 + 1 by omega); linarith
    · intro hl; exact (hmono (show l.1 + 1 ≤ i.1 by omega)).trans hr1
  have hcard : (univ.filter fun l : Fin (Fintype.card M) => (l : ℕ) < i.1).card = i.1 := by
    have hbij : (univ.filter fun l : Fin (Fintype.card M) => (l : ℕ) < i.1).card = (Finset.range i.1).card := by
      refine Finset.card_bij (fun l _ => l.1) (fun l hl => by simp_all)
        (fun a _ b _ h => Fin.ext h) (fun n hn => ?_)
      simp only [Finset.mem_range] at hn
      exact ⟨⟨n, lt_trans hn i.2⟩, by simp only [mem_filter, mem_univ, true_and]; exact hn, rfl⟩
    rw [hbij, Finset.card_range]
  simp only [invCDF, hfilt, hcard]
  congr 1; apply Fin.ext; simp [Nat.min_eq_left (Nat.le_sub_one_of_lt i.2)]

private lemma invCDF_integral {M : Type*} [Fintype M] [Nonempty M] (e : Fin (Fintype.card M) ≃ M)
    {w : M → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) (g : M → ℝ) :
    ∫ r, g (invCDF e w r) ∂unif01 = ∑ x, w x * g x := by
  have := isProb_unif01
  have hmono : Monotone (cdfFin e w) := fun a b hab =>
    sum_le_sum_of_subset_of_nonneg (fun l hl => by
      simp only [mem_filter, mem_univ, true_and] at hl ⊢; omega) (fun l _ _ => hw0 _)
  have hcdf0 : cdfFin e w 0 = 0 := by simp [cdfFin]
  have hcdfN : cdfFin e w (Fintype.card M) = 1 := by
    simp only [cdfFin, Fin.is_lt, filter_true]
    rw [← hw1]; exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hcdf_step : ∀ i : Fin (Fintype.card M), cdfFin e w (i.1 + 1) - cdfFin e w i.1 = w (e i) := fun i => by
    simp only [cdfFin]
    have hs : univ.filter (fun l : Fin (Fintype.card M) => (l : ℕ) < i.1 + 1) =
        insert i (univ.filter (fun l : Fin (Fintype.card M) => (l : ℕ) < i.1)) := by
      ext l; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    rw [hs, sum_insert (by simp)]; ring
  -- Express `g (invCDF e w r)` on `[0, 1)` as a sum of indicators over `[cdf i, cdf (i+1))`
  have hae : (fun r => g (invCDF e w r)) =ᵐ[unif01]
      fun r => ∑ i : Fin (Fintype.card M), (Set.Ico (cdfFin e w i.1) (cdfFin e w (i.1 + 1))).indicator (fun _ => g (e i)) r := by
    have h1_zero : unif01 {1} = 0 := by
      rw [unif01, Measure.restrict_apply (measurableSet_singleton 1)]; simp
    have hmem_Ico : ∀ᵐ r ∂unif01, r ∈ Set.Ico (0 : ℝ) 1 := by
      have hsub : Set.Icc (0 : ℝ) 1 \ Set.Ico (0 : ℝ) 1 = {1} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨h0, h1⟩, hnot⟩; by_contra hne; exact hnot ⟨h0, lt_of_le_of_ne h1 hne⟩
        · rintro rfl; exact ⟨⟨zero_le_one, le_rfl⟩, fun h => lt_irrefl 1 h.2⟩
      rw [ae_iff, show {a | a ∉ Set.Ico (0 : ℝ) 1} = (Set.Ico (0 : ℝ) 1)ᶜ from rfl,
        unif01, Measure.restrict_apply measurableSet_Ico.compl]
      have : (Set.Ico (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 = {1} := by rw [Set.inter_comm, ← Set.sdiff_eq, hsub]
      rw [this]; simp
    filter_upwards [hmem_Ico] with r hr
    -- Find the unique `i` with `cdf i ≤ r < cdf (i + 1)`
    have hex : ∃ i : Fin (Fintype.card M), cdfFin e w i.1 ≤ r ∧ r < cdfFin e w (i.1 + 1) := by
      set S := univ.filter (fun l : Fin (Fintype.card M) => r < cdfFin e w (l.1 + 1))
      have hSne : S.Nonempty := by
        refine ⟨⟨Fintype.card M - 1, Nat.sub_lt Fintype.card_pos Nat.zero_lt_one⟩, ?_⟩
        simp only [S, mem_filter, mem_univ, true_and]
        have : Fintype.card M - 1 + 1 = Fintype.card M := Nat.sub_add_cancel Fintype.card_pos
        rw [this, hcdfN]; exact hr.2
      set i := S.min' hSne
      have hiS : i ∈ S := Finset.min'_mem S hSne
      have hi2 : r < cdfFin e w (i.1 + 1) := (mem_filter.1 hiS).2
      have hi1 : cdfFin e w i.1 ≤ r := by
        by_cases hi0 : i.1 = 0
        · rw [hi0, hcdf0]; exact hr.1
        · have hprev : (⟨i.1 - 1, by omega⟩ : Fin (Fintype.card M)) ∉ S := fun hmem => by
            have := Finset.min'_le S _ hmem; simp [Fin.le_def] at this; omega
          simp only [S, mem_filter, mem_univ, true_and, not_lt] at hprev
          rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] at hprev
      exact ⟨i, hi1, hi2⟩
    obtain ⟨i, hi1, hi2⟩ := hex
    rw [invCDF_eq_of_mem e hw0 i hi1 hi2, Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem (show r ∈ Set.Ico (cdfFin e w i.1) (cdfFin e w (i.1 + 1)) from ⟨hi1, hi2⟩)]
    · intro j _ hji
      refine Set.indicator_of_notMem (fun hj => ?_) _
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
      · have := hmono (show j.1 + 1 ≤ i.1 by omega); linarith [hj.2]
      · have := hmono (show i.1 + 1 ≤ j.1 by omega); linarith [hj.1]
    · intro hi; exact absurd (mem_univ i) hi
  rw [integral_congr_ae hae, integral_finsetSum univ fun i _ =>
    (integrable_const (g (e i))).indicator measurableSet_Ico]
  rw [← Fintype.sum_equiv e (fun i => w (e i) * g (e i)) (fun x => w x * g x) (fun _ => rfl)]
  refine sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul]
  congr 1
  have hsub : Set.Ico (cdfFin e w i.1) (cdfFin e w (i.1 + 1)) ⊆ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨(hcdf0 ▸ hmono (Nat.zero_le i.1)).trans hx.1,
      hx.2.le.trans ((hmono (Nat.succ_le_of_lt i.2)).trans hcdfN.le)⟩
  rw [unif01, Measure.real_def, Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.2 hsub,
    Real.volume_Ico, ENNReal.toReal_ofReal (by rw [hcdf_step]; exact hw0 _), hcdf_step]

private def seqCons (p : ℝ × (ℕ → ℝ)) : ℕ → ℝ
  | 0 => p.1
  | n + 1 => p.2 n

private lemma unifSeq_cons_mp :
    MeasurePreserving seqCons (unif01.prod unifSeq) unifSeq := by
  have := isProb_unif01
  have := isProb_unifSeq
  have hmeas_c : Measurable seqCons :=
    measurable_pi_iff.2 fun n => by
      cases n with
      | zero => exact measurable_fst
      | succ m => exact (measurable_pi_apply m).comp measurable_snd
  refine ⟨hmeas_c, Measure.eq_infinitePi (fun _ : ℕ => unif01) fun S t ht => ?_⟩
  rw [Measure.map_apply hmeas_c (MeasurableSet.pi S.countable_toSet fun _ _ => ht _)]
  by_cases h0 : (0 : ℕ) ∈ S
  · set S' : Finset ℕ := (S.erase 0).image (· - 1)
    have hpre : seqCons ⁻¹' ((S : Set ℕ).pi t) =
        t 0 ×ˢ ((S' : Set ℕ).pi (fun m => t (m + 1))) := by
      ext ⟨r0, r⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod]
      constructor
      · intro h
        refine ⟨h 0 h0, fun m hm => ?_⟩
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
        have hn0 := Finset.mem_erase.1 hn
        have h1 := h n hn0.2
        have hne : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0.1)).symm
        rw [hne] at h1; exact h1
      · rintro ⟨h1, h2⟩ n hn
        cases n with
        | zero => exact h1
        | succ m => exact h2 m (Finset.mem_image.2 ⟨m + 1, Finset.mem_erase.2 ⟨Nat.succ_ne_zero m, hn⟩, rfl⟩)
    rw [hpre, Measure.prod_prod, unifSeq, Measure.infinitePi_pi _ (fun m _ => ht (m + 1)),
      ← Finset.mul_prod_erase S (fun n => unif01 (t n)) h0]
    congr 1
    refine Finset.prod_nbij (fun m => m + 1)
      (fun m hm => by
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
        have hn0 := Finset.mem_erase.1 hn
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0.1)])
      (fun a _ b _ h => Nat.succ.inj h)
      (fun n hn => by
        have hn0 := Finset.mem_erase.1 hn
        exact ⟨n - 1, Finset.mem_coe.2 (Finset.mem_image.2 ⟨n, hn, rfl⟩), Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0.1)⟩)
      (fun _ _ => rfl)
  · set S' : Finset ℕ := S.image (· - 1)
    have hpre : seqCons ⁻¹' ((S : Set ℕ).pi t) =
        Set.univ ×ˢ ((S' : Set ℕ).pi (fun m => t (m + 1))) := by
      ext ⟨r0, r⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ, true_and]
      constructor
      · intro h m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
        have hn0 : n ≠ 0 := fun h' => h0 (h' ▸ hn)
        have h1 := h n hn
        have hne : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)).symm
        rw [hne] at h1; exact h1
      · intro h n hn
        cases n with
        | zero => exact absurd hn h0
        | succ m => exact h m (Finset.mem_image.2 ⟨m + 1, hn, rfl⟩)
    rw [hpre, Measure.prod_prod, measure_univ, one_mul, unifSeq,
      Measure.infinitePi_pi _ (fun m _ => ht (m + 1))]
    exact Finset.prod_nbij (fun m => m + 1)
      (fun m hm => by
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
        have hn0 : n ≠ 0 := fun h' => h0 (h' ▸ hn)
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)])
      (fun a _ b _ h => Nat.succ.inj h)
      (fun n hn => by
        have hn0 : n ≠ 0 := fun h' => h0 (h' ▸ hn)
        exact ⟨n - 1, Finset.mem_coe.2 (Finset.mem_image.2 ⟨n, hn, rfl⟩), Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)⟩)
      (fun _ _ => rfl)

private lemma integral_rep_unifSeq {M : Type*} [Fintype M] [Nonempty M] (e : Fin (Fintype.card M) ≃ M)
    {w : M → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) (s : ℕ) (F : (Fin s → M) → ℝ) :
    ∫ r, F (fun l : Fin s => invCDF e w (r l.1)) ∂unifSeq = repAvg w s F := by
  have := isProb_unif01
  have := isProb_unifSeq
  induction s with
  | zero =>
    have hconst : (fun r : ℕ → ℝ => F (fun l : Fin 0 => invCDF e w (r l.1))) = fun _ => F Fin.elim0 := by
      ext y; congr 1; ext l; exact l.elim0
    rw [hconst, integral_const]
    have hrep : repAvg w 0 F = F Fin.elim0 := by
      simp only [repAvg]
      have hu : (univ : Finset (Fin 0 → M)) = {Fin.elim0} := by
        ext σ; simp [funext_iff]
      rw [hu, Finset.sum_singleton]; simp
    rw [hrep]; simp
  | succ s ih =>
    have hmeas_s : Measurable (fun r : ℕ → ℝ => F (fun l : Fin (s + 1) => invCDF e w (r l.1))) := by
      let : MeasurableSpace M := ⊤
      have : DiscreteMeasurableSpace M := ⟨fun _ => trivial⟩
      have hinv : Measurable (invCDF e w) := invCDF_measurable_const e w
      have hF : Measurable F := Measurable.of_discrete
      exact hF.comp (measurable_pi_iff.2 fun l => hinv.comp (measurable_pi_apply l.1))
    obtain ⟨σ0, hσ0⟩ := Finite.exists_max (fun σ : Fin (s + 1) → M => |F σ|)
    have hint_s : Integrable (fun r : ℕ → ℝ => F (fun l : Fin (s + 1) => invCDF e w (r l.1))) unifSeq :=
      (integrable_const |F σ0|).mono' hmeas_s.aestronglyMeasurable
        (Filter.Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact hσ0 _)
    have hmp := unifSeq_cons_mp
    have hint_s_map : AEStronglyMeasurable (fun r : ℕ → ℝ => F (fun l : Fin (s + 1) => invCDF e w (r l.1)))
        (Measure.map seqCons (unif01.prod unifSeq)) := hmp.map_eq.symm ▸ hint_s.aestronglyMeasurable
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hint_s_map]
    have hint_prod : Integrable (fun p : ℝ × (ℕ → ℝ) =>
        F (fun l : Fin (s + 1) => invCDF e w (seqCons p l.1))) (unif01.prod unifSeq) :=
      hmp.integrable_comp_of_integrable hint_s
    have hcons : ∀ p : ℝ × (ℕ → ℝ), (fun l : Fin (s + 1) => invCDF e w (seqCons p l.1)) =
        Fin.cons (invCDF e w p.1) (fun l : Fin s => invCDF e w (p.2 l.1)) := fun p => by
      ext l; refine Fin.cases ?_ ?_ l <;> simp [seqCons]
    simp_rw [hcons] at hint_prod ⊢
    rw [MeasureTheory.integral_prod _ hint_prod]
    have hinner : ∀ r0 : ℝ, ∫ r, F (Fin.cons (invCDF e w r0) (fun l : Fin s => invCDF e w (r l.1))) ∂unifSeq =
        repAvg w s (fun σ => F (Fin.cons (invCDF e w r0) σ)) := fun r0 =>
      ih (fun σ => F (Fin.cons (invCDF e w r0) σ))
    simp_rw [hinner]
    rw [invCDF_integral e hw0 hw1 (fun x => repAvg w s (fun σ => F (Fin.cons x σ)))]
    simp only [repAvg, Finset.mul_sum]
    have heqv := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => M))
      (fun p : M × (Fin s → M) => w p.1 * ((∏ l : Fin s, w (p.2 l)) * F (Fin.cons p.1 p.2)))
      (fun σ : Fin (s + 1) → M => (∏ l : Fin (s + 1), w (σ l)) * F σ)
      (fun p => by
        dsimp only [Fin.consEquiv_apply]
        have hp' : ∏ l : Fin (s + 1), w (Fin.cons (α := fun _ => M) p.1 p.2 l) =
            w p.1 * ∏ l : Fin s, w (p.2 l) := by
          rw [Fin.prod_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
        rw [hp']
        ring)
    rw [← heqv, Fintype.sum_prod_type]

private abbrev IBof (B : ℝ) : Type := Set.Icc (-B) B
private abbrev KinfOf (k : ℕ) (B : ℝ) : Type := ℕ → ℕ → Fin k → Fin k → IBof B
private def RcanOf {k : ℕ} {B : ℝ} (i i' : ℕ) (x : KinfOf k B) : Matrix (Fin k) (Fin k) ℝ :=
  fun a b => (x i i' a b).1
private def KovSetOf {k : ℕ} (QR : Matrix (Fin k) (Fin k) ℝ) (B : ℝ) : Set (KinfOf k B) :=
  {x | (∀ i, RcanOf i i x = QR) ∧ (∀ i i', RcanOf i' i x = (RcanOf i i' x)ᵀ) ∧
    (∀ m : ℕ, (Matrix.of fun y z : Fin m × Fin k => RcanOf y.1 z.1 x y.2 z.2).PosSemidef)}
private abbrev KovOf {k : ℕ} (QR : Matrix (Fin k) (Fin k) ℝ) (B : ℝ) : Type := KovSetOf QR B

private lemma isClosed_KovSetOf {k : ℕ} (QR : Matrix (Fin k) (Fin k) ℝ) (B : ℝ) :
    IsClosed (KovSetOf QR B) := by
  have h1 : IsClosed {x : KinfOf k B | ∀ i, RcanOf i i x = QR} := by
    have : {x : KinfOf k B | ∀ i, RcanOf i i x = QR} =
        ⋂ i : ℕ, ⋂ a : Fin k, ⋂ b : Fin k, {x : KinfOf k B | (x i i a b).1 = QR a b} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i a b => congrFun (congrFun (h i) a) b, fun h i => by ext a b; exact h i a b⟩
    rw [this]
    refine isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b => ?_
    exact isClosed_eq (continuous_subtypeVal.comp ((continuous_apply b).comp
      ((continuous_apply a).comp ((continuous_apply i).comp (continuous_apply i))))) continuous_const
  have h2 : IsClosed {x : KinfOf k B | ∀ i i', RcanOf i' i x = (RcanOf i i' x)ᵀ} := by
    have : {x : KinfOf k B | ∀ i i', RcanOf i' i x = (RcanOf i i' x)ᵀ} =
        ⋂ i : ℕ, ⋂ i' : ℕ, ⋂ a : Fin k, ⋂ b : Fin k, {x : KinfOf k B | (x i' i a b).1 = (x i i' b a).1} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i i' a b => congrFun (congrFun (h i i') a) b, fun h i i' => by ext a b; exact h i i' a b⟩
    rw [this]
    refine isClosed_iInter fun i => isClosed_iInter fun i' => isClosed_iInter fun a => isClosed_iInter fun b => ?_
    exact isClosed_eq (continuous_subtypeVal.comp ((continuous_apply b).comp
        ((continuous_apply a).comp ((continuous_apply i).comp (continuous_apply i')))))
      (continuous_subtypeVal.comp ((continuous_apply a).comp
        ((continuous_apply b).comp ((continuous_apply i').comp (continuous_apply i)))))
  have h3 : IsClosed {x : KinfOf k B | ∀ m : ℕ, (Matrix.of fun y z : Fin m × Fin k => RcanOf y.1 z.1 x y.2 z.2).PosSemidef} := by
    have : {x : KinfOf k B | ∀ m : ℕ, (Matrix.of fun y z : Fin m × Fin k => RcanOf y.1 z.1 x y.2 z.2).PosSemidef} =
        ⋂ m : ℕ, (⋂ y : Fin m × Fin k, ⋂ z : Fin m × Fin k,
          {x : KinfOf k B | RcanOf z.1 y.1 x z.2 y.2 = RcanOf y.1 z.1 x y.2 z.2}) ∩
        (⋂ v : Fin m × Fin k → ℝ, {x : KinfOf k B | 0 ≤ ∑ y, ∑ z, v y * RcanOf y.1 z.1 x y.2 z.2 * v z}) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
      refine forall_congr' fun m => ?_
      rw [posSemidef_iff_dotProduct_mulVec]
      constructor
      · rintro ⟨hH, hq⟩
        refine ⟨fun y z => ?_, fun v => ?_⟩
        · have := congrFun (congrFun hH.eq y) z; simpa using this
        · simpa [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc] using hq v
      · rintro ⟨hH, hq⟩
        refine ⟨?_, fun v => ?_⟩
        · ext y z; simpa using hH y z
        · simpa [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc] using hq v
    rw [this]
    refine isClosed_iInter fun m => IsClosed.inter
      (isClosed_iInter fun y => isClosed_iInter fun z =>
        isClosed_eq (continuous_subtypeVal.comp ((continuous_apply y.2).comp
            ((continuous_apply z.2).comp ((continuous_apply y.1.1).comp (continuous_apply z.1.1)))))
          (continuous_subtypeVal.comp ((continuous_apply z.2).comp
            ((continuous_apply y.2).comp ((continuous_apply z.1.1).comp (continuous_apply y.1.1))))))
      (isClosed_iInter fun v => isClosed_le continuous_const (continuous_finsetSum univ fun y _ =>
        continuous_finsetSum univ fun z _ => (continuous_const.mul
          (continuous_subtypeVal.comp ((continuous_apply z.2).comp
            ((continuous_apply y.2).comp ((continuous_apply z.1.1).comp (continuous_apply y.1.1)))))).mul continuous_const))
  exact h1.inter (h2.inter h3)

private def swapKov {k : ℕ} {QR : Matrix (Fin k) (Fin k) ℝ} {B : ℝ} (a b : ℕ) (x : KovOf QR B) : KovOf QR B :=
  ⟨fun i i' a' b' => x.1 (Equiv.swap a b i) (Equiv.swap a b i') a' b',
    ⟨fun i => x.2.1 (Equiv.swap a b i),
     fun i i' => x.2.2.1 (Equiv.swap a b i) (Equiv.swap a b i'),
     fun s => by
       let M0 := max (max a b) s + 1
       have hpsd0 := x.2.2.2 M0
       rw [posSemidef_iff_dotProduct_mulVec] at hpsd0 ⊢
       refine ⟨?_, fun v => ?_⟩
       · ext y z'
         have := congrFun (congrFun (x.2.2.1 (Equiv.swap a b y.1) (Equiv.swap a b z'.1)) z'.2) y.2
         simpa [RcanOf] using this
       · have hlt : ∀ l : Fin s, Equiv.swap a b l.1 < M0 := fun l => by
           by_cases h1 : l.1 = a
           · rw [h1, Equiv.swap_apply_left]; omega
           · by_cases h2 : l.1 = b
             · rw [h2, Equiv.swap_apply_right]; omega
             · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; omega
         let v0 : Fin M0 × Fin k → ℝ := fun y =>
           if h : Equiv.swap a b y.1 < s then v (⟨Equiv.swap a b y.1, h⟩, y.2) else 0
         have hsum_eq : v ⬝ᵥ ((Matrix.of fun y z' : Fin s × Fin k =>
             RcanOf (Equiv.swap a b y.1) (Equiv.swap a b z'.1) x.1 y.2 z'.2) *ᵥ v) =
             v0 ⬝ᵥ ((Matrix.of fun y z' : Fin M0 × Fin k => RcanOf y.1 z'.1 x.1 y.2 z'.2) *ᵥ v0) := by
           simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
           have hsum_step : ∀ (f : Fin M0 × Fin k → ℝ),
               (∀ z', ¬ Equiv.swap a b z'.1 < s → f z' = 0) →
               ∑ z' : Fin M0 × Fin k, f z' =
               ∑ z' : Fin s × Fin k, f (⟨Equiv.swap a b z'.1, hlt z'.1⟩, z'.2) := fun f hf0 => by
             rw [← Finset.sum_subset (Finset.subset_univ (univ.filter fun z' : Fin M0 × Fin k => Equiv.swap a b z'.1 < s))
               (fun z' _ hz' => hf0 z' (by simpa using hz'))]
             symm
             refine Finset.sum_nbij (fun z' : Fin s × Fin k => ((⟨Equiv.swap a b z'.1, hlt z'.1⟩ : Fin M0), z'.2))
               (fun z' _ => by simp only [mem_filter, mem_univ, true_and, Equiv.swap_apply_self]; exact z'.1.2)
               (fun z₁ _ z₂ _ h => by
                 have h1 : Equiv.swap a b z₁.1.1 = Equiv.swap a b z₂.1.1 := by
                   simpa using congrArg (fun p : Fin M0 × Fin k => p.1.1) h
                 have h2 : z₁.2 = z₂.2 := congrArg (fun p : Fin M0 × Fin k => p.2) h
                 exact Prod.ext (Fin.ext ((Equiv.swap a b).injective h1)) h2)
               (fun z' hz' => by
                 have hzlt : Equiv.swap a b z'.1 < s := (mem_filter.1 (Finset.mem_coe.1 hz')).2
                 refine ⟨(⟨Equiv.swap a b z'.1, hzlt⟩, z'.2), Finset.mem_coe.2 (mem_univ _), ?_⟩
                 ext <;> simp [Equiv.swap_apply_self])
               (fun _ _ => rfl)
           rw [hsum_step (fun y => ∑ z' : Fin M0 × Fin k, v0 y * (RcanOf y.1 z'.1 x.1 y.2 z'.2 * v0 z'))
             (fun y hy => Finset.sum_eq_zero fun z' _ => by simp [v0, hy])]
           symm
           refine sum_congr rfl fun y _ => ?_
           rw [hsum_step (fun z' => v0 (⟨Equiv.swap a b y.1, hlt y.1⟩, y.2) *
               (RcanOf (Equiv.swap a b y.1) z'.1 x.1 y.2 z'.2 * v0 z'))
             (fun z' hz' => by simp [v0, hz'])]
           refine sum_congr rfl fun z' _ => ?_
           simp [v0, Equiv.swap_apply_self]
         change 0 ≤ v ⬝ᵥ ((Matrix.of fun y z' : Fin s × Fin k =>
           RcanOf (Equiv.swap a b y.1) (Equiv.swap a b z'.1) x.1 y.2 z'.2) *ᵥ v)
         rw [hsum_eq]; exact hpsd0.2 v0⟩⟩

private lemma continuous_swapKov {k : ℕ} {QR : Matrix (Fin k) (Fin k) ℝ} {B : ℝ} (a b : ℕ) :
    Continuous (swapKov (QR := QR) (B := B) a b) := by
  refine continuous_induced_rng.2 (continuous_pi fun i => continuous_pi fun i' =>
    continuous_pi fun a' => continuous_pi fun b' => ?_)
  have h0 : Continuous (fun x : KovOf QR B => x.1) := continuous_subtypeVal
  exact ((continuous_apply b').comp ((continuous_apply a').comp
    ((continuous_apply (Equiv.swap a b i')).comp ((continuous_apply (Equiv.swap a b i)).comp h0))))

private lemma measurable_comp_invCDF {Ω : Type*} [MeasurableSpace Ω] {M : Type*} [Fintype M] [Nonempty M]
    (e : Fin (Fintype.card M) ≃ M) {w : Ω → M → ℝ} (hw : ∀ x, Measurable (fun ω => w ω x))
    (f : M → M → ℝ) (i i' : ℕ) :
    Measurable (fun z : Ω × (ℕ → ℝ) => f (invCDF e (w z.1) (z.2 i)) (invCDF e (w z.1) (z.2 i'))) := by
  intro s _
  have hpre : (fun z : Ω × (ℕ → ℝ) => f (invCDF e (w z.1) (z.2 i)) (invCDF e (w z.1) (z.2 i'))) ⁻¹' s =
      ⋃ p ∈ {p : M × M | f p.1 p.2 ∈ s},
        ((fun z : Ω × (ℕ → ℝ) => (z.1, z.2 i)) ⁻¹' ((fun z : Ω × ℝ => invCDF e (w z.1) z.2) ⁻¹' {p.1}) ∩
         (fun z : Ω × (ℕ → ℝ) => (z.1, z.2 i')) ⁻¹' ((fun z : Ω × ℝ => invCDF e (w z.1) z.2) ⁻¹' {p.2})) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hz; exact ⟨(invCDF e (w z.1) (z.2 i), invCDF e (w z.1) (z.2 i')), hz, rfl, rfl⟩
    · rintro ⟨⟨x, y⟩, hxy, rfl, rfl⟩; exact hxy
  rw [hpre]
  refine MeasurableSet.biUnion (Set.to_countable _) fun p _ => ?_
  have hm_i : Measurable (fun z : Ω × (ℕ → ℝ) => (z.1, z.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hm_i' : Measurable (fun z : Ω × (ℕ → ℝ) => (z.1, z.2 i')) :=
    measurable_fst.prodMk ((measurable_pi_apply i').comp measurable_snd)
  exact (hm_i (invCDF_preimage_measurable e hw {p.1})).inter (hm_i' (invCDF_preimage_measurable e hw {p.2}))

private lemma step4_pushforward {k p : ℕ} {QR : Matrix (Fin k) (Fin k) ℝ} {B : ℝ} (hp : 0 < p)
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (Rc : M → Mat p k) (hR : ∀ x, OnShell (p : ℝ) QR (Rc x))
    (hB_entry : ∀ x y a b, |cg (p : ℝ) (Rc x) (Rc y) a b| ≤ B)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → M → ℝ) (hGm : ∀ x, Measurable (fun ω => G ω x))
    (hG0 : ∀ ω x, 0 ≤ G ω x) (hG1 : ∀ ω, ∑ x, G ω x = 1) :
    ∃ ν : ProbabilityMeasure (KovOf QR B),
      (∀ (s : ℕ) (F : (Fin s → Fin s → Matrix (Fin k) (Fin k) ℝ) → ℝ), Continuous F →
        ∫ x : KovOf QR B, F (fun l l' => RcanOf l.1 l'.1 x.1) ∂(ν : Measure (KovOf QR B)) =
          ovAvg P G Rc s F) ∧
      (∀ (a b : ℕ), (ν : Measure (KovOf QR B)).map (swapKov a b) = ν) := by
  have : IsProbabilityMeasure unifSeq := isProb_unifSeq
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  let eqvM : Fin (Fintype.card M) ≃ M := (Fintype.equivFin M).symm
  have hΦov_mem : ∀ z : Ω × (ℕ → ℝ),
      (fun i i' a b => (⟨cg (p : ℝ) (Rc (invCDF eqvM (G z.1) (z.2 i)))
        (Rc (invCDF eqvM (G z.1) (z.2 i'))) a b,
        abs_le.1 (hB_entry _ _ a b)⟩ : IBof B)) ∈ KovSetOf QR B := fun z =>
      ⟨fun i => by
          ext a b
          have h := congrFun (congrFun (hR (invCDF eqvM (G z.1) (z.2 i))) a) b
          simp only [RcanOf, cg, Matrix.smul_apply, smul_eq_mul] at h ⊢
          rw [h]; field_simp [hpr.ne'],
        fun i i' => by
          ext a b
          simp only [RcanOf, cg, transpose_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
          congr 1; exact sum_congr rfl fun r _ => mul_comm _ _,
        fun s => by
          rw [posSemidef_iff_dotProduct_mulVec]
          refine ⟨?_, fun v => ?_⟩
          · ext y z'
            simp only [RcanOf, conjTranspose_apply, star_trivial, of_apply, cg, Matrix.smul_apply,
              Matrix.mul_apply, transpose_apply, smul_eq_mul]
            congr 1; exact sum_congr rfl fun r _ => mul_comm _ _
          · set fR : Fin s × Fin k → Fin p → ℝ :=
              fun y r => Rc (invCDF eqvM (G z.1) (z.2 y.1)) r y.2
            have hlhs : v ⬝ᵥ ((Matrix.of fun y z' : Fin s × Fin k =>
                cg (p : ℝ) (Rc (invCDF eqvM (G z.1) (z.2 y.1)))
                  (Rc (invCDF eqvM (G z.1) (z.2 z'.1))) y.2 z'.2) *ᵥ v) =
                (p : ℝ)⁻¹ * ∑ y : Fin s × Fin k, ∑ z' : Fin s × Fin k, ∑ r : Fin p,
                  (v y * fR y r) * (v z' * fR z' r) := by
              simp only [dotProduct, mulVec, of_apply, cg, Matrix.smul_apply, Matrix.mul_apply,
                transpose_apply, smul_eq_mul, fR, Finset.mul_sum, Finset.sum_mul]
              refine sum_congr rfl fun y _ => sum_congr rfl fun z' _ => sum_congr rfl fun r _ => by ring
            have hrhs : (p : ℝ)⁻¹ * ∑ r : Fin p, (∑ y : Fin s × Fin k, v y * fR y r) ^ 2 =
                (p : ℝ)⁻¹ * ∑ y : Fin s × Fin k, ∑ z' : Fin s × Fin k, ∑ r : Fin p,
                  (v y * fR y r) * (v z' * fR z' r) := by
              congr 1
              simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine sum_congr rfl fun y _ => ?_
              rw [Finset.sum_comm]
            change 0 ≤ v ⬝ᵥ ((Matrix.of fun y z' : Fin s × Fin k =>
              cg (p : ℝ) (Rc (invCDF eqvM (G z.1) (z.2 y.1)))
                (Rc (invCDF eqvM (G z.1) (z.2 z'.1))) y.2 z'.2) *ᵥ v)
            rw [hlhs, ← hrhs]
            exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)⟩
  let Φov : Ω × (ℕ → ℝ) → KovOf QR B := fun z =>
    ⟨fun i i' a b =>
      ⟨cg (p : ℝ) (Rc (invCDF eqvM (G z.1) (z.2 i)))
        (Rc (invCDF eqvM (G z.1) (z.2 i'))) a b,
        abs_le.1 (hB_entry _ _ a b)⟩, hΦov_mem z⟩
  have hΦov_meas : Measurable Φov :=
    Measurable.subtype_mk (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun i' =>
      measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => Measurable.subtype_mk
        (measurable_comp_invCDF eqvM hGm (fun x y => cg (p : ℝ) (Rc x) (Rc y) a b) i i'))
  have : CompactSpace (KovOf QR B) := isCompact_iff_compactSpace.1 (isClosed_KovSetOf QR B).isCompact
  have : SecondCountableTopology (IBof B) := inferInstance
  have : SecondCountableTopology (KinfOf k B) := inferInstance
  have : SecondCountableTopology (KovOf QR B) := inferInstance
  have : BorelSpace (IBof B) := inferInstance
  have : BorelSpace (KinfOf k B) := Pi.borelSpace
  have : BorelSpace (KovOf QR B) := Subtype.borelSpace (· ∈ KovSetOf QR B)
  let ν : ProbabilityMeasure (KovOf QR B) :=
    ⟨(P.prod unifSeq).map Φov,
      ⟨by rw [Measure.map_apply hΦov_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  refine ⟨ν, fun s F hFc => ?_, fun a b => ?_⟩
  · have hcomp_cont : Continuous (fun x : KovOf QR B => F (fun l l' => RcanOf l.1 l'.1 x.1)) :=
      hFc.comp (continuous_pi fun l => continuous_pi fun l' => continuous_pi fun a => continuous_pi fun b =>
        continuous_subtypeVal.comp ((continuous_apply b).comp ((continuous_apply a).comp
          ((continuous_apply l'.1).comp ((continuous_apply l.1).comp continuous_subtypeVal)))))
    rw [show (ν : Measure (KovOf QR B)) = (P.prod unifSeq).map Φov from rfl,
      integral_map hΦov_meas.aemeasurable hcomp_cont.aestronglyMeasurable]
    obtain ⟨CF, hCF⟩ := isCompact_univ.exists_bound_of_continuousOn hcomp_cont.continuousOn
    have hint_prod : Integrable (fun z : Ω × (ℕ → ℝ) => F (fun l l' => RcanOf l.1 l'.1 (Φov z).1)) (P.prod unifSeq) :=
      (integrable_const CF).mono' (hcomp_cont.measurable.comp hΦov_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          simpa [Real.norm_eq_abs] using hCF (Φov z) (Set.mem_univ _))
    rw [MeasureTheory.integral_prod _ hint_prod, ovAvg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    exact integral_rep_unifSeq eqvM (hG0 ω) (hG1 ω) s
      (fun σ => F (fun l l' => cg (p : ℝ) (Rc (σ l)) (Rc (σ l'))))
  · have hmp_unif : MeasurePreserving (fun r : ℕ → ℝ => fun i => r (Equiv.swap a b i)) unifSeq unifSeq := by
      have := isProb_unif01
      refine ⟨measurable_pi_iff.2 fun i => measurable_pi_apply (Equiv.swap a b i), ?_⟩
      have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℕ => unif01) (Equiv.swap a b)
      have hfn : (fun r : ℕ → ℝ => fun i => r (Equiv.swap a b i)) =
          ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) (Equiv.swap a b)) := by
        funext r i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rw [hfn]; exact h
    have hmp_prod : MeasurePreserving (fun z : Ω × (ℕ → ℝ) => (z.1, fun i => z.2 (Equiv.swap a b i)))
        (P.prod unifSeq) (P.prod unifSeq) :=
      (MeasurePreserving.id P).prod hmp_unif
    have hcomm : swapKov a b ∘ Φov = Φov ∘ (fun z : Ω × (ℕ → ℝ) => (z.1, fun i => z.2 (Equiv.swap a b i))) := by
      ext z i i' a' b'; rfl
    change ((P.prod unifSeq).map Φov).map (swapKov a b) = (P.prod unifSeq).map Φov
    rw [Measure.map_map (continuous_swapKov a b).measurable hΦov_meas, hcomm,
      ← Measure.map_map hΦov_meas hmp_prod.measurable, hmp_prod.map_eq]

private lemma step4_limit_contra (hsync : SyncFact) {k : ℕ} {QR : Matrix (Fin k) (Fin k) ℝ} (hQR : QR.PosDef)
    {B c : ℝ} (hBpos : 0 < B) (hc : 0 < c)
    (νm : ℕ → ProbabilityMeasure (KovOf QR B))
    (hνm_sw_all : ∀ (a b m : ℕ), (νm m : Measure (KovOf QR B)).map (swapKov a b) = νm m)
    (hbSeq : ∀ m, c / 2 ≤ ∫ x : KovOf QR B, √(frob (skewPart (RcanOf 0 1 x.1)) (skewPart (RcanOf 0 1 x.1)))
      ∂(νm m : Measure (KovOf QR B)))
    (denseFn : ∀ s : ℕ, ℕ → C(Fin s → Fin s → Fin k → Fin k → IBof B, ℝ))
    (hdense : ∀ s, DenseRange (denseFn s))
    (Φdense : ∀ s : ℕ, ℕ → (Fin s → Fin s → Matrix (Fin k) (Fin k) ℝ) → ℝ)
    (hΦdense_eq : ∀ s idx w, Φdense s idx w = max (-1) (min 1 (denseFn s idx (fun i i' a b =>
      ⟨max (-B) (min B (w i i' a b)), le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩))))
    (hΦdense_cont : ∀ s idx, Continuous (Φdense s idx))
    (hdef_zero : ∀ s, 2 ≤ s → ∀ (idx q r : ℕ) (lam : Fin r → Fin k → ℚ) (ns : Fin r → ℕ),
      (∀ j a, |lam j a| ≤ 1) →
      Tendsto (fun m =>
        (∫ x : KovOf QR B, Φdense s idx (resMat (fun i i' x => RcanOf i i' x.1) s x) *
            covMono q (fun j a => (lam j a : ℝ)) ns (RcanOf 0 s x.1) ∂(νm m : Measure (KovOf QR B))) -
        1 / (s : ℝ) * (∫ x : KovOf QR B, Φdense s idx (resMat (fun i i' x => RcanOf i i' x.1) s x)
            ∂(νm m : Measure (KovOf QR B))) *
          (∫ x : KovOf QR B, covMono q (fun j a => (lam j a : ℝ)) ns (RcanOf 0 1 x.1)
            ∂(νm m : Measure (KovOf QR B))) -
        1 / (s : ℝ) * ∑ ℓ ∈ Ico 1 s,
          ∫ x : KovOf QR B, Φdense s idx (resMat (fun i i' x => RcanOf i i' x.1) s x) *
            covMono q (fun j a => (lam j a : ℝ)) ns (RcanOf 0 ℓ x.1) ∂(νm m : Measure (KovOf QR B)))
        atTop (𝓝 0)) : False := by
  let Kov := KovOf QR B
  let Rcan : ℕ → ℕ → KinfOf k B → Matrix (Fin k) (Fin k) ℝ := RcanOf
  let BoxS (s : ℕ) : Type := Fin s → Fin s → Fin k → Fin k → IBof B
  have : CompactSpace Kov := isCompact_iff_compactSpace.1 (isClosed_KovSetOf QR B).isCompact
  have : SecondCountableTopology (IBof B) := inferInstance
  have : SecondCountableTopology (KinfOf k B) := inferInstance
  have : SecondCountableTopology Kov := inferInstance
  have : T2Space Kov := inferInstance
  have : BorelSpace (IBof B) := inferInstance
  have : BorelSpace (KinfOf k B) := Pi.borelSpace
  have : BorelSpace Kov := Subtype.borelSpace (· ∈ KovSetOf QR B)
  obtain ⟨νInf, _, hclust⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure (KovOf QR B)))).exists_clusterPt
      (f := Filter.map νm atTop)
      (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall fun m => Set.mem_univ (νm m))))
  set Ff : Filter ℕ := atTop ⊓ Filter.comap νm (𝓝 νInf)
  have hFf_ne : Ff.NeBot := by
    refine Filter.inf_neBot_iff.2 fun {s} hs {t} ht => ?_
    obtain ⟨u, hu, hut⟩ := Filter.mem_comap.1 ht
    have hne : (u ∩ νm '' s).Nonempty := by
      have h1 : νm '' s ∈ Filter.map νm atTop := Filter.image_mem_map hs
      exact (hclust.neBot).nonempty_of_mem (Filter.inter_mem_inf hu h1)
    obtain ⟨_, hμu, ⟨m, hms, rfl⟩⟩ := hne
    exact ⟨m, hms, hut hμu⟩
  have hν_tendsto : Tendsto νm Ff (𝓝 νInf) := tendsto_comap.mono_left inf_le_right
  have hFf_le : Ff ≤ atTop := inf_le_left
  have hint_tendsto : ∀ (g : Kov → ℝ), Continuous g →
      Tendsto (fun m => ∫ x, g x ∂(νm m : Measure Kov)) Ff (𝓝 (∫ x, g x ∂(νInf : Measure Kov))) := fun g hg => by
    let gb : BoundedContinuousFunction Kov ℝ := BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν_tendsto) gb
  let Rlim : ℕ → ℕ → Kov → Matrix (Fin k) (Fin k) ℝ := fun i i' x => Rcan i i' x.1
  have hOv : OverlapArray (νInf : Measure Kov) QR Rlim := by
    refine ⟨?_, fun i x => x.2.1 i, fun i i' x => x.2.2.1 i i', fun s x => x.2.2.2 s, fun a b => ?_⟩
    · intro i i' a b
      exact (continuous_subtypeVal.comp ((continuous_apply b).comp ((continuous_apply a).comp
        ((continuous_apply i').comp ((continuous_apply i).comp continuous_subtypeVal))))).measurable
    · let swK : Kov → Kov := swapKov a b
      have hswK_cont : Continuous swK := continuous_swapKov a b
      have hνm_sw : ∀ m, (νm m : Measure Kov).map swK = νm m := hνm_sw_all a b
      have hνInf_sw : (νInf : Measure Kov).map swK = νInf := by
        let : TopologicalSpace.MetrizableSpace Kov :=
          TopologicalSpace.metrizableSpace_of_t3_secondCountable Kov
        let : MetricSpace Kov := TopologicalSpace.metrizableSpaceMetric Kov
        have hfm : (⟨(νInf : Measure Kov).map swK, inferInstance⟩ : FiniteMeasure Kov) =
            ⟨(νInf : Measure Kov), inferInstance⟩ := by
          refine FiniteMeasure.ext_of_forall_integral_eq fun g => ?_
          have h1 : ∫ x, g x ∂((νInf : Measure Kov).map swK) = ∫ x, g (swK x) ∂(νInf : Measure Kov) :=
            integral_map hswK_cont.measurable.aemeasurable g.continuous.aestronglyMeasurable
          change ∫ x, g x ∂((νInf : Measure Kov).map swK) = ∫ x, g x ∂(νInf : Measure Kov)
          rw [h1]
          have hlim1 := hint_tendsto (fun x => g (swK x)) (g.continuous.comp hswK_cont)
          have hlim2 := hint_tendsto (fun x => g x) g.continuous
          have heq_m : ∀ m, ∫ x, g (swK x) ∂(νm m : Measure Kov) = ∫ x, g x ∂(νm m : Measure Kov) := fun m => by
            rw [← integral_map hswK_cont.measurable.aemeasurable g.continuous.aestronglyMeasurable, hνm_sw m]
          simp_rw [heq_m] at hlim1
          exact tendsto_nhds_unique hlim1 hlim2
        exact congrArg (fun μ : FiniteMeasure Kov => (μ : Measure Kov)) hfm
      have hproj_m : Measurable (fun x : Kov => fun i i' a' b' => Rlim i i' x a' b') :=
        measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun i' =>
          measurable_pi_iff.2 fun a' => measurable_pi_iff.2 fun b' =>
            (continuous_subtypeVal.comp ((continuous_apply b').comp ((continuous_apply a').comp
              ((continuous_apply i').comp ((continuous_apply i).comp continuous_subtypeVal))))).measurable
      calc (νInf : Measure Kov).map (fun x i i' a' b' => Rlim (Equiv.swap a b i) (Equiv.swap a b i') x a' b')
          = ((νInf : Measure Kov).map swK).map (fun x i i' a' b' => Rlim i i' x a' b') := by
            rw [Measure.map_map hproj_m hswK_cont.measurable]; rfl
        _ = (νInf : Measure Kov).map (fun x i i' a' b' => Rlim i i' x a' b') := by rw [hνInf_sw]
  have hmono_lim : ∀ s, 2 ≤ s → ∀ Φ : (Fin s → Fin s → Fin k → Fin k → ℝ) → ℝ, Continuous Φ → (∀ w, |Φ w| ≤ 1) →
      ∀ (q r : ℕ) (lam : Fin r → Fin k → ℚ) (ns : Fin r → ℕ), (∀ j a, |lam j a| ≤ 1) →
        ∫ x, Φ (resMat Rlim s x) * covMono q (fun j a => (lam j a : ℝ)) ns (Rlim 0 s x) ∂(νInf : Measure Kov) =
          1 / s * (∫ x, Φ (resMat Rlim s x) ∂(νInf : Measure Kov)) *
            (∫ x, covMono q (fun j a => (lam j a : ℝ)) ns (Rlim 0 1 x) ∂(νInf : Measure Kov)) +
          1 / s * ∑ ℓ ∈ Ico 1 s,
            ∫ x, Φ (resMat Rlim s x) * covMono q (fun j a => (lam j a : ℝ)) ns (Rlim 0 ℓ x) ∂(νInf : Measure Kov) := by
    intro s hs Φ hΦc hΦb q r lam ns hlam
    set lamR : Fin r → Fin k → ℝ := fun j a => (lam j a : ℝ)
    have hcov_cont : Continuous (covMono q lamR ns) := by
      have hprod_c : ∀ (S : Finset (Fin r)) (f : Fin r → Matrix (Fin k) (Fin k) ℝ → ℝ),
          (∀ j ∈ S, Continuous (f j)) → Continuous (fun M => ∏ j ∈ S, f j M) := fun S f hf => by
        classical
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a S ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact (hf a (mem_insert_self a S)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))
      refine hprod_c univ _ fun j _ => ?_
      exact (continuous_finsetSum univ fun a _ => continuous_finsetSum univ fun b _ =>
        continuous_const.mul (((continuous_apply b).comp (continuous_apply a : Continuous fun M : Fin k → Fin k → ℝ => M a)).pow q)).pow (ns j)
    have hres_cont : Continuous (fun x : Kov => resMat Rlim s x) :=
      continuous_pi fun i => continuous_pi fun i' => continuous_pi fun a => continuous_pi fun b =>
        continuous_subtypeVal.comp ((continuous_apply b).comp ((continuous_apply a).comp
          ((continuous_apply i'.1).comp ((continuous_apply i.1).comp continuous_subtypeVal))))
    have hR0_cont : ∀ ℓ : ℕ, Continuous (fun x : Kov => Rlim 0 ℓ x) := fun ℓ =>
      continuous_pi fun a => continuous_pi fun b =>
        continuous_subtypeVal.comp ((continuous_apply b).comp ((continuous_apply a).comp
          ((continuous_apply ℓ).comp ((continuous_apply 0).comp continuous_subtypeVal))))
    have hdense_gg : ∀ idx : ℕ,
        ∫ x, Φdense s idx (resMat Rlim s x) * covMono q lamR ns (Rlim 0 s x) ∂(νInf : Measure Kov) =
          1 / s * (∫ x, Φdense s idx (resMat Rlim s x) ∂(νInf : Measure Kov)) *
            (∫ x, covMono q lamR ns (Rlim 0 1 x) ∂(νInf : Measure Kov)) +
          1 / s * ∑ ℓ ∈ Ico 1 s,
            ∫ x, Φdense s idx (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x) ∂(νInf : Measure Kov) := fun idx => by
      have hterm1 := hint_tendsto (fun x => Φdense s idx (resMat Rlim s x) * covMono q lamR ns (Rlim 0 s x))
        (((hΦdense_cont s idx).comp hres_cont).mul (hcov_cont.comp (hR0_cont s)))
      have hterm2 := hint_tendsto (fun x => Φdense s idx (resMat Rlim s x))
        ((hΦdense_cont s idx).comp hres_cont)
      have hterm3 := hint_tendsto (fun x => covMono q lamR ns (Rlim 0 1 x))
        (hcov_cont.comp (hR0_cont 1))
      have hterm4 : ∀ ℓ : ℕ, Tendsto (fun m => ∫ x, Φdense s idx (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x) ∂(νm m : Measure Kov))
          Ff (𝓝 (∫ x, Φdense s idx (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x) ∂(νInf : Measure Kov))) := fun ℓ =>
        hint_tendsto _ (((hΦdense_cont s idx).comp hres_cont).mul (hcov_cont.comp (hR0_cont ℓ)))
      have hdef_lim := (hterm1.sub (((tendsto_const_nhds (x := 1 / (s : ℝ))).mul hterm2).mul hterm3)).sub
        ((tendsto_const_nhds (x := 1 / (s : ℝ))).mul (tendsto_finsetSum (Ico 1 s) fun ℓ _ => hterm4 ℓ))
      have h0 := tendsto_nhds_unique hdef_lim ((hdef_zero s hs idx q r lam ns hlam).mono_left hFf_le)
      linarith
    have hcov_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ (ℓ : ℕ) (x : Kov), |covMono q lamR ns (Rlim 0 ℓ x)| ≤ M := by
      have hcK : IsCompact (Set.univ : Set (Fin k → Fin k → IBof B)) := isCompact_univ
      have hcc : Continuous (fun A : Fin k → Fin k → IBof B => covMono q lamR ns (fun a b => (A a b).1)) :=
        hcov_cont.comp (continuous_pi fun a => continuous_pi fun b =>
          continuous_subtypeVal.comp ((continuous_apply b).comp (continuous_apply a)))
      obtain ⟨M, hM⟩ := hcK.exists_bound_of_continuousOn hcc.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun ℓ x => ?_⟩
      have h1 : |covMono q lamR ns (Rlim 0 ℓ x)| ≤ M := by
        change |covMono q lamR ns (fun a b => (x.1 0 ℓ a b).1)| ≤ M
        simpa only [Real.norm_eq_abs] using hM (fun a b => x.1 0 ℓ a b) (Set.mem_univ _)
      exact h1.trans (le_max_left _ _)
    obtain ⟨Mcov, hMcov0, hMcov⟩ := hcov_bdd
    set LHS := ∫ x, Φ (resMat Rlim s x) * covMono q lamR ns (Rlim 0 s x) ∂(νInf : Measure Kov)
    set RHS := 1 / (s : ℝ) * (∫ x, Φ (resMat Rlim s x) ∂(νInf : Measure Kov)) *
        (∫ x, covMono q lamR ns (Rlim 0 1 x) ∂(νInf : Measure Kov)) +
      1 / (s : ℝ) * ∑ ℓ ∈ Ico 1 s,
        ∫ x, Φ (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x) ∂(νInf : Measure Kov)
    suffices hdiff : ∀ ε > 0, |LHS - RHS| ≤ ε by
      have h0 : |LHS - RHS| ≤ 0 := le_of_forall_pos_le_add fun ε hε => by linarith [hdiff ε hε]
      linarith [abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _))]
    intro ε hε
    set δ := ε / (3 * (Mcov + 1))
    have hδ : 0 < δ := by positivity
    let Φres : C(BoxS s, ℝ) :=
      ⟨fun w => Φ (fun i i' a b => (w i i' a b).1),
        hΦc.comp (continuous_pi fun i => continuous_pi fun i' => continuous_pi fun a => continuous_pi fun b =>
          continuous_subtypeVal.comp ((continuous_apply b).comp ((continuous_apply a).comp
            ((continuous_apply i').comp (continuous_apply i)))))⟩
    obtain ⟨idx, hidx⟩ := Metric.mem_closure_range_iff.1 (hdense s Φres) δ hδ
    have happrox : ∀ x : Kov, |Φ (resMat Rlim s x) - Φdense s idx (resMat Rlim s x)| ≤ δ := fun x => by
      let wx : BoxS s := fun i i' a b => x.1 i.1 i'.1 a b
      have hclamp_eq : (fun i i' a b =>
          (⟨max (-B) (min B (resMat Rlim s x i i' a b)), le_max_left _ _,
            max_le (by linarith) (min_le_left _ _)⟩ : IBof B)) = wx := by
        ext i i' a b
        have hmem := (x.1 i.1 i'.1 a b).2
        simp only [resMat, Rlim, Rcan, RcanOf, wx, min_eq_right hmem.2, max_eq_right hmem.1]
      have hval : Φdense s idx (resMat Rlim s x) = max (-1) (min 1 (denseFn s idx wx)) :=
        (hΦdense_eq s idx (resMat Rlim s x)).trans (congrArg (fun u => max (-1) (min 1 (denseFn s idx u))) hclamp_eq)
      have hdist_pt : |Φ (resMat Rlim s x) - denseFn s idx wx| ≤ δ := by
        have h1 : dist (Φres wx) (denseFn s idx wx) ≤ dist Φres (denseFn s idx) :=
          ContinuousMap.dist_apply_le_dist wx
        rw [Real.dist_eq] at h1
        exact h1.trans hidx.le
      have hΦ1 : -1 ≤ Φ (resMat Rlim s x) ∧ Φ (resMat Rlim s x) ≤ 1 := abs_le.1 (hΦb _)
      rw [hval, abs_le]
      have h2 := abs_le.1 hdist_pt
      have hle : max (-1) (min 1 (denseFn s idx wx)) ≤ Φ (resMat Rlim s x) + δ :=
        max_le (by linarith [hΦ1.1, hδ]) (min_le_of_right_le (by linarith [h2.1]))
      have hge : Φ (resMat Rlim s x) - δ ≤ max (-1) (min 1 (denseFn s idx wx)) :=
        le_max_of_le_right (le_min (by linarith [hΦ1.2, hδ]) (by linarith [h2.2]))
      exact ⟨by linarith, by linarith⟩
    have hint_Φcov : ∀ ℓ : ℕ, Integrable (fun x => Φ (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x)) (νInf : Measure Kov) :=
      fun ℓ => ((hΦc.comp hres_cont).mul (hcov_cont.comp (hR0_cont ℓ))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_dcov : ∀ ℓ : ℕ, Integrable (fun x => Φdense s idx (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x)) (νInf : Measure Kov) :=
      fun ℓ => (((hΦdense_cont s idx).comp hres_cont).mul (hcov_cont.comp (hR0_cont ℓ))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_Φ : Integrable (fun x => Φ (resMat Rlim s x)) (νInf : Measure Kov) :=
      (hΦc.comp hres_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_d : Integrable (fun x => Φdense s idx (resMat Rlim s x)) (νInf : Measure Kov) :=
      ((hΦdense_cont s idx).comp hres_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdiff_cov : ∀ ℓ : ℕ,
        |∫ x, Φ (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x) ∂(νInf : Measure Kov) -
          ∫ x, Φdense s idx (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x) ∂(νInf : Measure Kov)| ≤ δ * Mcov := fun ℓ => by
      rw [← integral_sub (hint_Φcov ℓ) (hint_dcov ℓ)]
      calc |∫ x, (Φ (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x) -
              Φdense s idx (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x)) ∂(νInf : Measure Kov)|
          ≤ ∫ x, |Φ (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x) -
              Φdense s idx (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x)| ∂(νInf : Measure Kov) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _x, δ * Mcov ∂(νInf : Measure Kov) := integral_mono ((hint_Φcov ℓ).sub (hint_dcov ℓ)).abs
            (integrable_const _) fun x => by
              rw [← sub_mul, abs_mul]
              exact mul_le_mul (happrox x) (hMcov ℓ x) (abs_nonneg _) hδ.le
        _ = δ * Mcov := by simp
    have hdiff_0 : |∫ x, Φ (resMat Rlim s x) ∂(νInf : Measure Kov) -
        ∫ x, Φdense s idx (resMat Rlim s x) ∂(νInf : Measure Kov)| ≤ δ := by
      rw [← integral_sub hint_Φ hint_d]
      calc |∫ x, (Φ (resMat Rlim s x) - Φdense s idx (resMat Rlim s x)) ∂(νInf : Measure Kov)|
          ≤ ∫ x, |Φ (resMat Rlim s x) - Φdense s idx (resMat Rlim s x)| ∂(νInf : Measure Kov) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _x, δ ∂(νInf : Measure Kov) := integral_mono (hint_Φ.sub hint_d).abs (integrable_const _) happrox
        _ = δ := by simp
    have hcov1_le : |∫ x, covMono q lamR ns (Rlim 0 1 x) ∂(νInf : Measure Kov)| ≤ Mcov := by
      have hi1 : Integrable (fun x => covMono q lamR ns (Rlim 0 1 x)) (νInf : Measure Kov) :=
        (hcov_cont.comp (hR0_cont 1)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc |∫ x, covMono q lamR ns (Rlim 0 1 x) ∂(νInf : Measure Kov)|
          ≤ ∫ x, |covMono q lamR ns (Rlim 0 1 x)| ∂(νInf : Measure Kov) := abs_integral_le_integral_abs
        _ ≤ ∫ _x, Mcov ∂(νInf : Measure Kov) := integral_mono hi1.abs (integrable_const _) (fun x => hMcov 1 x)
        _ = Mcov := by simp
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have h1_s : 1 / (s : ℝ) ≤ 1 := by rw [div_le_one hs_pos]; exact_mod_cast (by omega : 1 ≤ s)
    have hd_eq := hdense_gg idx
    have hsplit : LHS - RHS =
        ((∫ x, Φ (resMat Rlim s x) * covMono q lamR ns (Rlim 0 s x) ∂(νInf : Measure Kov)) -
          ∫ x, Φdense s idx (resMat Rlim s x) * covMono q lamR ns (Rlim 0 s x) ∂(νInf : Measure Kov)) -
        1 / (s : ℝ) * ((∫ x, Φ (resMat Rlim s x) ∂(νInf : Measure Kov)) -
          ∫ x, Φdense s idx (resMat Rlim s x) ∂(νInf : Measure Kov)) *
          (∫ x, covMono q lamR ns (Rlim 0 1 x) ∂(νInf : Measure Kov)) -
        1 / (s : ℝ) * ∑ ℓ ∈ Ico 1 s,
          ((∫ x, Φ (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x) ∂(νInf : Measure Kov)) -
            ∫ x, Φdense s idx (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x) ∂(νInf : Measure Kov)) := by
      simp only [LHS, RHS, Finset.sum_sub_distrib]; linarith
    rw [hsplit]
    have hT1 := hdiff_cov s
    have hT2 : |1 / (s : ℝ) * ((∫ x, Φ (resMat Rlim s x) ∂(νInf : Measure Kov)) -
          ∫ x, Φdense s idx (resMat Rlim s x) ∂(νInf : Measure Kov)) *
          (∫ x, covMono q lamR ns (Rlim 0 1 x) ∂(νInf : Measure Kov))| ≤ δ * Mcov := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / s)]
      calc 1 / (s : ℝ) * |_| * |_| ≤ 1 * δ * Mcov :=
            mul_le_mul (mul_le_mul h1_s hdiff_0 (abs_nonneg _) zero_le_one) hcov1_le (abs_nonneg _) (by positivity)
        _ = δ * Mcov := by ring
    have hT3 : |1 / (s : ℝ) * ∑ ℓ ∈ Ico 1 s,
          ((∫ x, Φ (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x) ∂(νInf : Measure Kov)) -
            ∫ x, Φdense s idx (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x) ∂(νInf : Measure Kov))| ≤ δ * Mcov := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / s)]
      have hcard : ((Ico 1 s).card : ℝ) ≤ s := by
        rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le s 1
      calc 1 / (s : ℝ) * |∑ ℓ ∈ Ico 1 s, _|
          ≤ 1 / (s : ℝ) * ∑ ℓ ∈ Ico 1 s, |_| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ 1 / (s : ℝ) * ∑ _ℓ ∈ Ico 1 s, (δ * Mcov) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun ℓ _ => hdiff_cov ℓ) (by positivity)
        _ = 1 / (s : ℝ) * ((Ico 1 s).card : ℝ) * (δ * Mcov) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ 1 / (s : ℝ) * (s : ℝ) * (δ * Mcov) := by
            have := mul_le_mul_of_nonneg_left hcard (by positivity : (0 : ℝ) ≤ 1 / s)
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = δ * Mcov := by field_simp [hs_pos.ne']
    have htri := abs_sub
      (((∫ x, Φ (resMat Rlim s x) * covMono q lamR ns (Rlim 0 s x) ∂(νInf : Measure Kov)) -
          ∫ x, Φdense s idx (resMat Rlim s x) * covMono q lamR ns (Rlim 0 s x) ∂(νInf : Measure Kov)) -
        1 / (s : ℝ) * ((∫ x, Φ (resMat Rlim s x) ∂(νInf : Measure Kov)) -
          ∫ x, Φdense s idx (resMat Rlim s x) ∂(νInf : Measure Kov)) *
          (∫ x, covMono q lamR ns (Rlim 0 1 x) ∂(νInf : Measure Kov)))
      (1 / (s : ℝ) * ∑ ℓ ∈ Ico 1 s,
        ((∫ x, Φ (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x) ∂(νInf : Measure Kov)) -
          ∫ x, Φdense s idx (resMat Rlim s x) * covMono q lamR ns (Rlim 0 ℓ x) ∂(νInf : Measure Kov)))
    have htri2 := abs_sub
      ((∫ x, Φ (resMat Rlim s x) * covMono q lamR ns (Rlim 0 s x) ∂(νInf : Measure Kov)) -
          ∫ x, Φdense s idx (resMat Rlim s x) * covMono q lamR ns (Rlim 0 s x) ∂(νInf : Measure Kov))
      (1 / (s : ℝ) * ((∫ x, Φ (resMat Rlim s x) ∂(νInf : Measure Kov)) -
          ∫ x, Φdense s idx (resMat Rlim s x) ∂(νInf : Measure Kov)) *
          (∫ x, covMono q lamR ns (Rlim 0 1 x) ∂(νInf : Measure Kov)))
    have h3δ : 3 * (δ * Mcov) ≤ ε := by
      have : 3 * (δ * (Mcov + 1)) = ε := by simp only [δ]; field_simp [(by positivity : Mcov + 1 ≠ 0)]
      nlinarith
    linarith
  have hGG : GGMat (νInf : Measure Kov) Rlim := gg_extend hOv hmono_lim
  have hsym := thm_panchenko hsync hQR hOv hGG 0 1 (by norm_num : (0 : ℕ) ≠ 1)
  have hzero : ∫ x, √(frob (skewPart (Rlim 0 1 x)) (skewPart (Rlim 0 1 x))) ∂(νInf : Measure Kov) = 0 := by
    have hae : (fun x => √(frob (skewPart (Rlim 0 1 x)) (skewPart (Rlim 0 1 x)))) =ᵐ[(νInf : Measure Kov)] fun _ => 0 := by
      filter_upwards [hsym] with x hx
      have hsk : skewPart (Rlim 0 1 x) = 0 := by simp only [skewPart, hx, sub_self, smul_zero]
      simp [hsk, frob]
    rw [integral_congr_ae hae, integral_zero]
  have hskew_cont : Continuous (fun x : Kov => √(frob (skewPart (Rlim 0 1 x)) (skewPart (Rlim 0 1 x)))) := by
    have hR01 : Continuous (fun x : Kov => Rlim 0 1 x) :=
      continuous_pi fun a => continuous_pi fun b =>
        continuous_subtypeVal.comp ((continuous_apply b).comp ((continuous_apply a).comp
          ((continuous_apply 1).comp ((continuous_apply 0).comp continuous_subtypeVal))))
    refine Real.continuous_sqrt.comp (continuous_finsetSum univ fun a _ => continuous_finsetSum univ fun b _ => ?_)
    have hsk_ab : Continuous (fun x : Kov => skewPart (Rlim 0 1 x) a b) :=
      continuous_const.mul (((continuous_apply b).comp ((continuous_apply a).comp hR01)).sub
        ((continuous_apply a).comp ((continuous_apply b).comp hR01)))
    exact hsk_ab.mul hsk_ab
  have hlim_skew := hint_tendsto _ hskew_cont
  have hge_lim : c / 2 ≤ ∫ x, √(frob (skewPart (Rlim 0 1 x)) (skewPart (Rlim 0 1 x))) ∂(νInf : Measure Kov) :=
    ge_of_tendsto hlim_skew (Filter.Eventually.of_forall hbSeq)
  linarith

end Step4

/-- **`thm:mgordon`, Step 4** (symmetrization, with `fact:sync` as the hypothesis `hsync`). Let random weights
`G_j(u)` on finite sets of configurations on `𝕊_R(Q)`, depending on a parameter `u` with law `μ`, have GG defects that
tend to `0` on average over `u`, for every monomial covariance with rational `λʲ ∈ [−1,1]^k` and every continuous `Φ`
with `|Φ| ≤ 1`. Then `E_u E⟨‖skew Γ_R^{12}‖_F⟩ → 0`. -/
theorem mgordon_step4 (hsync : SyncFact) {k : ℕ} {QR : Matrix (Fin k) (Fin k) ℝ} (hQR : QR.PosDef)
    (p : ℕ → ℕ) (hp : Tendsto p atTop atTop) (M : ℕ → Type) [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    [∀ j, Nonempty (M j)] (Rc : ∀ j, M j → Mat (p j) k) (hR : ∀ j x, OnShell (p j : ℝ) QR (Rc j x))
    (Ω : ℕ → Type) [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (P j)]
    {U : Type} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ] (G : ∀ j, U → Ω j → M j → ℝ)
    (hGm : ∀ j x, Measurable fun z : U × Ω j => G j z.1 z.2 x) (hG0 : ∀ j u ω x, 0 ≤ G j u ω x)
    (hG1 : ∀ j u ω, ∑ x, G j u ω x = 1)
    (hgg : ∀ s, 2 ≤ s → ∀ Φ : (Fin s → Fin s → Matrix (Fin k) (Fin k) ℝ) → ℝ, Continuous Φ → (∀ w, |Φ w| ≤ 1) →
      ∀ (q r : ℕ) (lam : Fin r → Fin k → ℚ) (ns : Fin r → ℕ), (∀ j a, |lam j a| ≤ 1) →
        Tendsto (fun j => ∫ u, |ggDefectOv (P j) (G j u) (Rc j) s Φ
          (covMono q (fun i a => (lam i a : ℝ)) ns)| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ u, ovAvg (P j) (G j u) (Rc j) 2
      (fun Γ => √(frob (skewPart (Γ 0 1)) (skewPart (Γ 0 1)))) ∂μ) atTop (𝓝 0) := by
  -- Entry bound `B = |trace QR| + 1 > 0`
  set B : ℝ := |trace QR| + 1
  have hBpos : 0 < B := by positivity
  have hB_diag : ∀ a : Fin k, 0 ≤ QR a a := fun a => by
    have hv : (Pi.single a (1 : ℝ) : Fin k → ℝ) ≠ 0 := by
      intro h0; have := congrFun h0 a; simp at this
    have h := (Matrix.posDef_iff_dotProduct_mulVec.1 hQR).2 hv
    simpa [dotProduct, mulVec, Pi.single_apply] using h.le
  have hB_entry : ∀ j (x y : M j) (a b : Fin k), 0 < p j →
      |cg (p j : ℝ) (Rc j x) (Rc j y) a b| ≤ B := fun j x y a b hpj => by
    have hpr : (0 : ℝ) < p j := by exact_mod_cast hpj
    have hcs : |cg (p j : ℝ) (Rc j x) (Rc j y) a b| ≤ √(QR a a) * √(QR b b) := by
      have hxx : (p j : ℝ)⁻¹ * ∑ i : Fin (p j), Rc j x i a * Rc j x i a = QR a a := by
        have h1 := congrFun (congrFun (hR j x) a) a
        simp only [Matrix.smul_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul] at h1
        rw [h1]; field_simp [hpr.ne']
      have hyy : (p j : ℝ)⁻¹ * ∑ i : Fin (p j), Rc j y i b * Rc j y i b = QR b b := by
        have h1 := congrFun (congrFun (hR j y) b) b
        simp only [Matrix.smul_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul] at h1
        rw [h1]; field_simp [hpr.ne']
      have hxy : cg (p j : ℝ) (Rc j x) (Rc j y) a b =
          (p j : ℝ)⁻¹ * ∑ i : Fin (p j), Rc j x i a * Rc j y i b := by
        simp [cg, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul]
      rw [hxy, abs_mul, abs_of_pos (inv_pos.2 hpr), ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hB_diag a)]
      have hsq := sum_mul_sq_le_sq_mul_sq univ (fun i : Fin (p j) => Rc j x i a) (fun i => Rc j y i b)
      have h1 : (p j : ℝ)⁻¹ * √((∑ i, Rc j x i a * Rc j y i b) ^ 2) ≤
          (p j : ℝ)⁻¹ * √((∑ i, Rc j x i a ^ 2) * (∑ i, Rc j y i b ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (by positivity)
      refine h1.trans_eq ?_
      rw [← Real.sqrt_sq (inv_pos.2 hpr).le, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; simp_rw [sq]; rw [← hxx, ← hyy]; ring
    have hle1 : √(QR a a) * √(QR b b) ≤ (QR a a + QR b b) / 2 := by
      nlinarith [sq_nonneg (√(QR a a) - √(QR b b)), Real.sq_sqrt (hB_diag a), Real.sq_sqrt (hB_diag b)]
    have htr : trace QR = ∑ c : Fin k, QR c c := rfl
    have ha_le : QR a a ≤ trace QR :=
      single_le_sum (f := fun c : Fin k => QR c c) (fun c _ => hB_diag c) (mem_univ a)
    have hb_le : QR b b ≤ trace QR :=
      single_le_sum (f := fun c : Fin k => QR c c) (fun c _ => hB_diag c) (mem_univ b)
    have htr0 : 0 ≤ trace QR := sum_nonneg fun c _ => hB_diag c
    calc |cg (p j : ℝ) (Rc j x) (Rc j y) a b| ≤ (QR a a + QR b b) / 2 := hcs.trans hle1
      _ ≤ trace QR := by linarith
      _ ≤ |trace QR| + 1 := by linarith [le_abs_self (trace QR)]
  have hskew_bdd : ∀ j (x y : M j), 0 < p j →
      √(frob (skewPart (cg (p j : ℝ) (Rc j x) (Rc j y))) (skewPart (cg (p j : ℝ) (Rc j x) (Rc j y)))) ≤
        (k : ℝ) * B := fun j x y hpj => by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hf : frob (skewPart (cg (p j : ℝ) (Rc j x) (Rc j y))) (skewPart (cg (p j : ℝ) (Rc j x) (Rc j y))) ≤
        ∑ a : Fin k, ∑ b : Fin k, B ^ 2 := by
      simp only [frob]
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      have h1 := hB_entry j x y a b hpj
      have h2 := hB_entry j x y b a hpj
      have hsk : |skewPart (cg (p j : ℝ) (Rc j x) (Rc j y)) a b| ≤ B := by
        simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, transpose_apply, smul_eq_mul]
        have := abs_sub (cg (p j : ℝ) (Rc j x) (Rc j y) a b) (cg (p j : ℝ) (Rc j x) (Rc j y) b a)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      have : skewPart (cg (p j : ℝ) (Rc j x) (Rc j y)) a b * skewPart (cg (p j : ℝ) (Rc j x) (Rc j y)) a b =
          |skewPart (cg (p j : ℝ) (Rc j x) (Rc j y)) a b| ^ 2 := by rw [sq_abs, sq]
      rw [this]; exact pow_le_pow_left₀ (abs_nonneg _) hsk 2
    refine hf.trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  set Cskew : ℝ := (k : ℝ) * B + 1
  have hCskew : 0 < Cskew := by positivity
  -- Proof by contradiction
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨c, hc, hfreq⟩ := hnot
  -- Eventually `p j > 0`
  obtain ⟨J0, hJ0⟩ := (hp.eventually (Filter.eventually_gt_atTop 0)).exists_forall_of_atTop
  -- Extract a subsequence `φ : ℕ → ℕ` with `p (φ m) > 0` and `∫ u, b (φ m) u ∂μ ≥ c`
  have hex_seq : ∀ N : ℕ, ∃ j ≥ max N J0,
      c ≤ ∫ u, ovAvg (P j) (G j u) (Rc j) 2
        (fun Γ => √(frob (skewPart (Γ 0 1)) (skewPart (Γ 0 1)))) ∂μ := fun N => by
    obtain ⟨j, hj, hge⟩ := hfreq (max N J0)
    refine ⟨j, hj, ?_⟩
    rw [Real.dist_eq, sub_zero] at hge
    have hnn : 0 ≤ ∫ u, ovAvg (P j) (G j u) (Rc j) 2
        (fun Γ => √(frob (skewPart (Γ 0 1)) (skewPart (Γ 0 1)))) ∂μ :=
      integral_nonneg fun u => integral_nonneg fun ω =>
        sum_nonneg fun σ _ => mul_nonneg (prod_nonneg fun _ _ => hG0 j u ω _) (Real.sqrt_nonneg _)
    rwa [abs_of_nonneg hnn] at hge
  -- Compact box of overlap arrays `Kov`
  let IB : Type := IBof B
  let Kinf : Type := KinfOf k B
  let Rcan : ℕ → ℕ → Kinf → Matrix (Fin k) (Fin k) ℝ := RcanOf
  let KovSet : Set Kinf := KovSetOf QR B
  have hKov_closed : IsClosed KovSet := isClosed_KovSetOf QR B
  let Kov : Type := KovOf QR B
  have : CompactSpace IB := isCompact_iff_compactSpace.1 isCompact_Icc
  have : CompactSpace Kinf := Pi.compactSpace
  have : CompactSpace Kov := isCompact_iff_compactSpace.1 hKov_closed.isCompact
  have : SecondCountableTopology IB := inferInstance
  have : SecondCountableTopology Kinf := inferInstance
  have : SecondCountableTopology Kov := inferInstance
  have : T2Space Kov := inferInstance
  have : BorelSpace IB := Subtype.borelSpace (· ∈ Set.Icc (-B) B)
  have : BorelSpace Kinf := Pi.borelSpace
  have : BorelSpace Kov := Subtype.borelSpace (· ∈ KovSet)
  -- Countable dense test family: for each `s ≥ 2`, `C(Fin s → Fin s → Fin k → Fin k → IB, ℝ)` is separable
  let BoxS (s : ℕ) : Type := Fin s → Fin s → Fin k → Fin k → IB
  have hBoxS_sep : ∀ s : ℕ, TopologicalSpace.SeparableSpace C(BoxS s, ℝ) := fun s => inferInstance
  choose denseFn hdense using fun s : ℕ =>
    @TopologicalSpace.exists_dense_seq C(BoxS s, ℝ) _ (hBoxS_sep s) ⟨0⟩
  let clampB : ℝ → IB := fun t => ⟨max (-B) (min B t),
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  have hclampB_cont : Continuous clampB :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  let Φdense : (s : ℕ) → ℕ → (Fin s → Fin s → Matrix (Fin k) (Fin k) ℝ) → ℝ :=
    fun s idx w => max (-1) (min 1 (denseFn s idx (fun i i' a b => clampB (w i i' a b))))
  have hΦdense_cont : ∀ s idx, Continuous (Φdense s idx) := fun s idx =>
    continuous_const.max (continuous_const.min ((denseFn s idx).continuous.comp
      (continuous_pi fun i => continuous_pi fun i' => continuous_pi fun a => continuous_pi fun b =>
        hclampB_cont.comp ((continuous_apply b).comp ((continuous_apply a).comp
          ((continuous_apply i').comp (continuous_apply i)))))))
  have hΦdense_bdd : ∀ s idx w, |Φdense s idx w| ≤ 1 := fun s idx w => by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  -- Enumerate all test tuples `(s, idx, q, r, lam, ns)` with `s ≥ 2` and `|lam i a| ≤ 1`
  let Qunit : Type := {q : ℚ // |q| ≤ 1}
  let TestData : Type := ℕ × ℕ × ℕ × (Σ r : ℕ, (Fin r → Fin k → Qunit) × (Fin r → ℕ))
  have : Countable Qunit := inferInstance
  have : Countable (Σ r : ℕ, (Fin r → Fin k → Qunit) × (Fin r → ℕ)) := inferInstance
  have : Countable TestData := inferInstance
  have hTest_ne : Nonempty TestData := ⟨(0, 0, 0, ⟨0, fun i => i.elim0, fun i => i.elim0⟩)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat TestData
  let defectAt (j : ℕ) (u : U) (td : TestData) : ℝ :=
    match td with
    | (s0, idx, q, ⟨r, lam, ns⟩) =>
      ggDefectOv (P j) (G j u) (Rc j) (s0 + 2) (Φdense (s0 + 2) idx)
        (covMono q (fun i a => ((lam i a).1 : ℝ)) ns)
  have hdefect_lim : ∀ td : TestData, Tendsto (fun j => ∫ u, |defectAt j u td| ∂μ) atTop (𝓝 0) := by
    rintro ⟨s0, idx, q, ⟨r, lam, ns⟩⟩
    exact hgg (s0 + 2) (by omega) (Φdense (s0 + 2) idx) (hΦdense_cont (s0 + 2) idx)
      (hΦdense_bdd (s0 + 2) idx) q r (fun i a => (lam i a).1) ns (fun i a => (lam i a).2)
  -- For each `m : ℕ`, pick `j_m ≥ J0` and `u_m : U` with `b_{j_m}(u_m) ≥ c/2` and `|defectAt j_m u_m (enum i)| ≤ 1/(m+1)` for `i < m`
  have hex_ju : ∀ m : ℕ, ∃ j : ℕ, 0 < p j ∧ ∃ u : U,
      c / 2 ≤ ovAvg (P j) (G j u) (Rc j) 2 (fun Γ => √(frob (skewPart (Γ 0 1)) (skewPart (Γ 0 1)))) ∧
      ∀ i < m, |defectAt j u (enum i)| ≤ 1 / ((m : ℝ) + 1) := fun m => by
    set η : ℝ := (c / (4 * Cskew)) / ((m : ℝ) + 1) ^ 2
    have hη : 0 < η := by positivity
    have hev_all : ∀ᶠ j in atTop, ∀ i ∈ Finset.range m, ∫ u, |defectAt j u (enum i)| ∂μ < η :=
      (Filter.eventually_all_finset (Finset.range m)).2 fun i _ =>
        (hdefect_lim (enum i)).eventually (gt_mem_nhds hη)
    obtain ⟨N1, hN1⟩ := hev_all.exists_forall_of_atTop
    obtain ⟨j, hj, havg⟩ := hex_seq N1
    have hjN1 : N1 ≤ j := (le_max_left N1 J0).trans hj
    have hjJ0 : J0 ≤ j := (le_max_right N1 J0).trans hj
    have hpj : 0 < p j := hJ0 j hjJ0
    -- Measurability & boundedness of `u ↦ ovAvg ...` and `u ↦ defectAt j u td`
    have hov_meas : ∀ (s : ℕ) (F : (Fin s → Fin s → Matrix (Fin k) (Fin k) ℝ) → ℝ),
        Measurable (fun u => ovAvg (P j) (G j u) (Rc j) s F) := fun s F => by
      have hm_prod : Measurable (fun z : U × Ω j =>
          repAvg (G j z.1 z.2) s (fun σ => F (fun l l' => cg (p j : ℝ) (Rc j (σ l)) (Rc j (σ l'))))) :=
        Finset.measurable_sum (univ : Finset (Fin s → M j)) fun σ _ =>
          (Finset.measurable_prod (univ : Finset (Fin s)) fun l _ => hGm j (σ l)).mul measurable_const
      exact hm_prod.stronglyMeasurable.integral_prod_right.measurable
    let b : U → ℝ := fun u => ovAvg (P j) (G j u) (Rc j) 2
      (fun Γ => √(frob (skewPart (Γ 0 1)) (skewPart (Γ 0 1))))
    have hb_le : ∀ u, b u ≤ Cskew := fun u => by
      have hbm : Measurable (fun ω : Ω j => repAvg (G j u ω) 2
          (fun σ => √(frob (skewPart (cg (p j : ℝ) (Rc j (σ 0)) (Rc j (σ 1))))
            (skewPart (cg (p j : ℝ) (Rc j (σ 0)) (Rc j (σ 1))))))) :=
        Finset.measurable_sum (univ : Finset (Fin 2 → M j)) fun σ _ =>
          (Finset.measurable_prod (univ : Finset (Fin 2)) fun l _ =>
            (hGm j (σ l)).comp (measurable_const.prodMk measurable_id)).mul measurable_const
      have hpt_le : ∀ ω, repAvg (G j u ω) 2
          (fun σ => √(frob (skewPart (cg (p j : ℝ) (Rc j (σ 0)) (Rc j (σ 1))))
            (skewPart (cg (p j : ℝ) (Rc j (σ 0)) (Rc j (σ 1)))))) ≤ Cskew := fun ω => by
        calc repAvg (G j u ω) 2 _ ≤ ∑ σ : Fin 2 → M j, (∏ l, G j u ω (σ l)) * Cskew :=
              sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
                ((hskew_bdd j (σ 0) (σ 1) hpj).trans (by linarith)) (prod_nonneg fun _ _ => hG0 j u ω _)
          _ = (∑ σ : Fin 2 → M j, ∏ l, G j u ω (σ l)) * Cskew := by rw [← sum_mul]
          _ = Cskew := by rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; simp [hG1 j u ω]
      have hbi : Integrable (fun ω : Ω j => repAvg (G j u ω) 2
          (fun σ => √(frob (skewPart (cg (p j : ℝ) (Rc j (σ 0)) (Rc j (σ 1))))
            (skewPart (cg (p j : ℝ) (Rc j (σ 0)) (Rc j (σ 1))))))) (P j) :=
        (integrable_const Cskew).mono' hbm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            have hnn_ω : 0 ≤ repAvg (G j u ω) 2 (fun σ => √(frob (skewPart (cg (p j : ℝ) (Rc j (σ 0)) (Rc j (σ 1))))
                (skewPart (cg (p j : ℝ) (Rc j (σ 0)) (Rc j (σ 1)))))) :=
              sum_nonneg fun σ _ => mul_nonneg (prod_nonneg fun _ _ => hG0 j u ω _) (Real.sqrt_nonneg _)
            rw [Real.norm_eq_abs, abs_of_nonneg hnn_ω]
            exact hpt_le ω)
      calc b u ≤ ∫ _ω, Cskew ∂(P j) := integral_mono hbi (integrable_const Cskew) hpt_le
        _ = Cskew := by simp
    have hb_nn : ∀ u, 0 ≤ b u := fun u => integral_nonneg fun ω =>
      sum_nonneg fun σ _ => mul_nonneg (prod_nonneg fun _ _ => hG0 j u ω _) (Real.sqrt_nonneg _)
    have hb_int : Integrable b μ :=
      (integrable_const Cskew).mono' (hov_meas 2 _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (hb_nn u)]; exact hb_le u)
    -- Good set `A = {u | c/2 ≤ b u}` has `μ.real A ≥ c / (2 * Cskew)`
    set A : Set U := {u | c / 2 ≤ b u}
    have hAm : MeasurableSet A := measurableSet_le measurable_const (hov_meas 2 _)
    have hμA : c / (2 * Cskew) ≤ μ.real A := by
      have hpt : ∀ u, b u ≤ c / 2 + A.indicator (fun _ => Cskew) u := fun u => by
        by_cases hu : u ∈ A
        · rw [Set.indicator_of_mem hu]; linarith [hb_le u]
        · rw [Set.indicator_of_notMem hu, add_zero]; exact le_of_not_ge hu
      have hi_rhs : Integrable (fun u => c / 2 + A.indicator (fun _ => Cskew) u) μ :=
        (integrable_const _).add ((integrable_const Cskew).indicator hAm)
      have hle := integral_mono hb_int hi_rhs hpt
      rw [integral_add (integrable_const _) ((integrable_const Cskew).indicator hAm),
        integral_const, MeasureTheory.integral_indicator hAm, setIntegral_const] at hle
      simp only [probReal_univ, smul_eq_mul, one_mul] at hle
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Cskew)]
      linarith
    -- Bad set `Bad = ⋃ i < m, {u | 1/(m+1) < |defectAt j u (enum i)|}` has `μ.real Bad < c / (2 * Cskew)`
    have hdef_meas : ∀ td, Measurable (fun u => |defectAt j u td|) := by
      rintro ⟨s0, idx, q, ⟨r, lam, ns⟩⟩
      exact (((hov_meas _ _).sub ((measurable_const.mul (hov_meas _ _)).mul (hov_meas _ _))).sub
        (measurable_const.mul (Finset.measurable_sum _ fun ℓ _ => hov_meas _ _))).abs
    have hdef_int : ∀ td, Integrable (fun u => |defectAt j u td|) μ := fun td => by
      rcases td with ⟨s0, idx, q, ⟨r, lam, ns⟩⟩
      -- `|defectAt|` is bounded on `U`
      have hbd_ov : ∀ (s : ℕ) (F : (Fin s → Fin s → Matrix (Fin k) (Fin k) ℝ) → ℝ) (D : ℝ),
          0 ≤ D → (∀ σ : Fin s → M j, |F (fun l l' => cg (p j : ℝ) (Rc j (σ l)) (Rc j (σ l')))| ≤ D) →
          ∀ u, |ovAvg (P j) (G j u) (Rc j) s F| ≤ D := fun s F D hD0 hFD u => by
        have hm_ov : Measurable (fun ω : Ω j => repAvg (G j u ω) s (fun σ => F (fun l l' => cg (p j : ℝ) (Rc j (σ l)) (Rc j (σ l'))))) :=
          Finset.measurable_sum (univ : Finset (Fin s → M j)) fun σ _ =>
            (Finset.measurable_prod (univ : Finset (Fin s)) fun l _ =>
              (hGm j (σ l)).comp (measurable_const.prodMk measurable_id)).mul measurable_const
        have hi : Integrable (fun ω => repAvg (G j u ω) s (fun σ => F (fun l l' => cg (p j : ℝ) (Rc j (σ l)) (Rc j (σ l'))))) (P j) := by
          refine (integrable_const D).mono' hm_ov.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω => ?_)
          rw [Real.norm_eq_abs]
          calc |repAvg (G j u ω) s _| ≤ ∑ σ : Fin s → M j, |(∏ l, G j u ω (σ l)) * _| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ σ : Fin s → M j, (∏ l, G j u ω (σ l)) * D := sum_le_sum fun σ _ => by
                rw [abs_mul, abs_of_nonneg (prod_nonneg fun _ _ => hG0 j u ω _)]
                exact mul_le_mul_of_nonneg_left (hFD σ) (prod_nonneg fun _ _ => hG0 j u ω _)
            _ = D := by rw [← sum_mul, ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; simp [hG1 j u ω]
        calc |ovAvg (P j) (G j u) (Rc j) s F|
            ≤ ∫ ω, |repAvg (G j u ω) s _| ∂(P j) := abs_integral_le_integral_abs
          _ ≤ ∫ _ω, D ∂(P j) := integral_mono hi.abs (integrable_const D) fun ω => by
              calc |repAvg (G j u ω) s _| ≤ ∑ σ : Fin s → M j, |(∏ l, G j u ω (σ l)) * _| := abs_sum_le_sum_abs _ _
                _ ≤ ∑ σ : Fin s → M j, (∏ l, G j u ω (σ l)) * D := sum_le_sum fun σ _ => by
                    rw [abs_mul, abs_of_nonneg (prod_nonneg fun _ _ => hG0 j u ω _)]
                    exact mul_le_mul_of_nonneg_left (hFD σ) (prod_nonneg fun _ _ => hG0 j u ω _)
                _ = D := by rw [← sum_mul, ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; simp [hG1 j u ω]
          _ = D := by simp
      obtain ⟨D1, hD1⟩ := Finite.exists_max (fun σ : Fin (s0 + 3) → M j =>
        |Φdense (s0 + 2) idx (fun l l' => cg (p j : ℝ) (Rc j (σ (Fin.castSucc l))) (Rc j (σ (Fin.castSucc l')))) *
          covMono q (fun i a => ((lam i a).1 : ℝ)) ns (cg (p j : ℝ) (Rc j (σ 0)) (Rc j (σ (Fin.last (s0 + 2)))))|)
      obtain ⟨D2, hD2⟩ := Finite.exists_max (fun σ : Fin 2 → M j =>
        |covMono q (fun i a => ((lam i a).1 : ℝ)) ns (cg (p j : ℝ) (Rc j (σ 0)) (Rc j (σ 1)))|)
      obtain ⟨D3, hD3⟩ := Finite.exists_max (fun p_ℓ : Fin (s0 + 3) × (Fin (s0 + 3) → M j) =>
        |Φdense (s0 + 2) idx (fun l l' => cg (p j : ℝ) (Rc j (p_ℓ.2 (Fin.castSucc l))) (Rc j (p_ℓ.2 (Fin.castSucc l')))) *
          covMono q (fun i a => ((lam i a).1 : ℝ)) ns (cg (p j : ℝ) (Rc j (p_ℓ.2 0)) (Rc j (p_ℓ.2 p_ℓ.1)))|)
      set Dmax : ℝ := |Φdense (s0 + 2) idx (fun l l' => cg (p j : ℝ) (Rc j (D1 (Fin.castSucc l))) (Rc j (D1 (Fin.castSucc l')))) *
          covMono q (fun i a => ((lam i a).1 : ℝ)) ns (cg (p j : ℝ) (Rc j (D1 0)) (Rc j (D1 (Fin.last (s0 + 2)))))| +
        |covMono q (fun i a => ((lam i a).1 : ℝ)) ns (cg (p j : ℝ) (Rc j (D2 0)) (Rc j (D2 1)))| +
        ((s0 + 3 : ℕ) : ℝ) * |Φdense (s0 + 2) idx (fun l l' => cg (p j : ℝ) (Rc j (D3.2 (Fin.castSucc l))) (Rc j (D3.2 (Fin.castSucc l')))) *
          covMono q (fun i a => ((lam i a).1 : ℝ)) ns (cg (p j : ℝ) (Rc j (D3.2 0)) (Rc j (D3.2 D3.1)))| + 1
      refine (integrable_const Dmax).mono' (hdef_meas (s0, idx, q, ⟨r, lam, ns⟩)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      simp only [defectAt, ggDefectOv]
      have h1 := hbd_ov (s0 + 3)
        (fun Γ => Φdense (s0 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l')) *
          covMono q (fun i a => ((lam i a).1 : ℝ)) ns (Γ 0 (Fin.last (s0 + 2))))
        _ (abs_nonneg _) hD1 u
      have h2 := hbd_ov (s0 + 3) (fun Γ => Φdense (s0 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l')))
        1 zero_le_one (fun _ => hΦdense_bdd _ _ _) u
      have h3 := hbd_ov 2 (fun Γ => covMono q (fun i a => ((lam i a).1 : ℝ)) ns (Γ 0 1)) _ (abs_nonneg _) hD2 u
      have h4 : ∀ ℓ : Fin (s0 + 3), |ovAvg (P j) (G j u) (Rc j) (s0 + 3)
          (fun Γ => Φdense (s0 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l')) *
            covMono q (fun i a => ((lam i a).1 : ℝ)) ns (Γ 0 ℓ))| ≤
          |Φdense (s0 + 2) idx (fun l l' => cg (p j : ℝ) (Rc j (D3.2 (Fin.castSucc l))) (Rc j (D3.2 (Fin.castSucc l')))) *
            covMono q (fun i a => ((lam i a).1 : ℝ)) ns (cg (p j : ℝ) (Rc j (D3.2 0)) (Rc j (D3.2 D3.1)))| :=
        fun ℓ => hbd_ov (s0 + 3) _ _ (abs_nonneg _) (fun σ => hD3 (ℓ, σ)) u
      have hs_inv : (0 : ℝ) ≤ 1 / ((s0 + 2 : ℕ) : ℝ) ∧ 1 / ((s0 + 2 : ℕ) : ℝ) ≤ 1 := by
        constructor; · positivity
        · rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ s0 + 2)
      have hterm2 : |1 / ((s0 + 2 : ℕ) : ℝ) * ovAvg (P j) (G j u) (Rc j) (s0 + 3)
          (fun Γ => Φdense (s0 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l'))) *
          ovAvg (P j) (G j u) (Rc j) 2 (fun Γ => covMono q (fun i a => ((lam i a).1 : ℝ)) ns (Γ 0 1))| ≤
          |covMono q (fun i a => ((lam i a).1 : ℝ)) ns (cg (p j : ℝ) (Rc j (D2 0)) (Rc j (D2 1)))| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs_inv.1]
        have h12 : 1 / ((s0 + 2 : ℕ) : ℝ) * |ovAvg (P j) (G j u) (Rc j) (s0 + 3)
            (fun Γ => Φdense (s0 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l')))| ≤ 1 := by
          calc 1 / ((s0 + 2 : ℕ) : ℝ) * |ovAvg (P j) (G j u) (Rc j) (s0 + 3)
                (fun Γ => Φdense (s0 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l')))|
              ≤ 1 * 1 := mul_le_mul hs_inv.2 h2 (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        calc _ ≤ 1 * |covMono q (fun i a => ((lam i a).1 : ℝ)) ns (cg (p j : ℝ) (Rc j (D2 0)) (Rc j (D2 1)))| :=
              mul_le_mul h12 h3 (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have hterm3 : |1 / ((s0 + 2 : ℕ) : ℝ) * ∑ ℓ ∈ univ.filter (fun ℓ : Fin (s0 + 3) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s0 + 2),
          ovAvg (P j) (G j u) (Rc j) (s0 + 3)
            (fun Γ => Φdense (s0 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l')) *
              covMono q (fun i a => ((lam i a).1 : ℝ)) ns (Γ 0 ℓ))| ≤
          ((s0 + 3 : ℕ) : ℝ) * |Φdense (s0 + 2) idx (fun l l' => cg (p j : ℝ) (Rc j (D3.2 (Fin.castSucc l))) (Rc j (D3.2 (Fin.castSucc l')))) *
            covMono q (fun i a => ((lam i a).1 : ℝ)) ns (cg (p j : ℝ) (Rc j (D3.2 0)) (Rc j (D3.2 D3.1)))| := by
        rw [abs_mul, abs_of_nonneg hs_inv.1]
        have hsum_le : |∑ ℓ ∈ univ.filter (fun ℓ : Fin (s0 + 3) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s0 + 2),
            ovAvg (P j) (G j u) (Rc j) (s0 + 3)
              (fun Γ => Φdense (s0 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l')) *
                covMono q (fun i a => ((lam i a).1 : ℝ)) ns (Γ 0 ℓ))| ≤
            ((s0 + 3 : ℕ) : ℝ) * |Φdense (s0 + 2) idx (fun l l' => cg (p j : ℝ) (Rc j (D3.2 (Fin.castSucc l))) (Rc j (D3.2 (Fin.castSucc l')))) *
              covMono q (fun i a => ((lam i a).1 : ℝ)) ns (cg (p j : ℝ) (Rc j (D3.2 0)) (Rc j (D3.2 D3.1)))| := by
          calc |∑ ℓ ∈ _, _| ≤ ∑ ℓ ∈ univ.filter (fun ℓ : Fin (s0 + 3) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s0 + 2),
                |ovAvg (P j) (G j u) (Rc j) (s0 + 3)
                  (fun Γ => Φdense (s0 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l')) *
                    covMono q (fun i a => ((lam i a).1 : ℝ)) ns (Γ 0 ℓ))| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ℓ ∈ univ.filter (fun ℓ : Fin (s0 + 3) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s0 + 2), _ :=
                sum_le_sum fun ℓ _ => h4 ℓ
            _ = ((univ.filter (fun ℓ : Fin (s0 + 3) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s0 + 2)).card : ℝ) * _ := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((s0 + 3 : ℕ) : ℝ) * _ := mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)) (abs_nonneg _)
        calc 1 / ((s0 + 2 : ℕ) : ℝ) * |∑ ℓ ∈ _, _| ≤ 1 * _ :=
              mul_le_mul hs_inv.2 hsum_le (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have htri1 := abs_sub (ovAvg (P j) (G j u) (Rc j) (s0 + 3)
          (fun Γ => Φdense (s0 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l')) *
            covMono q (fun i a => ((lam i a).1 : ℝ)) ns (Γ 0 (Fin.last (s0 + 2)))) -
        1 / ((s0 + 2 : ℕ) : ℝ) * ovAvg (P j) (G j u) (Rc j) (s0 + 3)
          (fun Γ => Φdense (s0 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l'))) *
          ovAvg (P j) (G j u) (Rc j) 2 (fun Γ => covMono q (fun i a => ((lam i a).1 : ℝ)) ns (Γ 0 1)))
        (1 / ((s0 + 2 : ℕ) : ℝ) * ∑ ℓ ∈ univ.filter (fun ℓ : Fin (s0 + 3) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s0 + 2),
          ovAvg (P j) (G j u) (Rc j) (s0 + 3)
            (fun Γ => Φdense (s0 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l')) *
              covMono q (fun i a => ((lam i a).1 : ℝ)) ns (Γ 0 ℓ)))
      have htri2 := abs_sub (ovAvg (P j) (G j u) (Rc j) (s0 + 3)
          (fun Γ => Φdense (s0 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l')) *
            covMono q (fun i a => ((lam i a).1 : ℝ)) ns (Γ 0 (Fin.last (s0 + 2)))))
        (1 / ((s0 + 2 : ℕ) : ℝ) * ovAvg (P j) (G j u) (Rc j) (s0 + 3)
          (fun Γ => Φdense (s0 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l'))) *
          ovAvg (P j) (G j u) (Rc j) 2 (fun Γ => covMono q (fun i a => ((lam i a).1 : ℝ)) ns (Γ 0 1)))
      dsimp only [Dmax]; linarith
    set Bad : Set U := ⋃ i ∈ Finset.range m, {u | 1 / ((m : ℝ) + 1) < |defectAt j u (enum i)|}
    have hBad_le : μ.real Bad < c / (2 * Cskew) := by
      have hsub : μ.real Bad ≤ ∑ i ∈ Finset.range m, μ.real {u | 1 / ((m : ℝ) + 1) < |defectAt j u (enum i)|} := by
        simpa only [Bad] using MeasureTheory.measureReal_biUnion_finset_le (Finset.range m)
          (fun i => {u | 1 / ((m : ℝ) + 1) < |defectAt j u (enum i)|})
      have hmarkov : ∀ i ∈ Finset.range m,
          μ.real {u | 1 / ((m : ℝ) + 1) < |defectAt j u (enum i)|} ≤ ((m : ℝ) + 1) * η := fun i hi => by
        set Bi : Set U := {u | 1 / ((m : ℝ) + 1) < |defectAt j u (enum i)|}
        have hBim : MeasurableSet Bi := measurableSet_lt measurable_const (hdef_meas (enum i))
        have hle1 : 1 / ((m : ℝ) + 1) * μ.real Bi ≤ ∫ u, |defectAt j u (enum i)| ∂μ := by
          calc 1 / ((m : ℝ) + 1) * μ.real Bi = ∫ u, Bi.indicator (fun _ => 1 / ((m : ℝ) + 1)) u ∂μ := by
                rw [MeasureTheory.integral_indicator hBim, setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ ∫ u, |defectAt j u (enum i)| ∂μ := integral_mono ((integrable_const _).indicator hBim)
                (hdef_int (enum i)) fun u => by
                by_cases hu : u ∈ Bi
                · rw [Set.indicator_of_mem hu]; exact hu.le
                · rw [Set.indicator_of_notMem hu]; exact abs_nonneg _
        have hlt := hN1 j hjN1 i hi
        have hmp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hle2 : 1 / ((m : ℝ) + 1) * μ.real Bi ≤ η := hle1.trans hlt.le
        have hmul := mul_le_mul_of_nonneg_left hle2 hmp.le
        have : ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1) * μ.real Bi) = μ.real Bi := by field_simp [hmp.ne']
        linarith
      calc μ.real Bad ≤ ∑ _i ∈ Finset.range m, ((m : ℝ) + 1) * η := hsub.trans (sum_le_sum hmarkov)
        _ = (m : ℝ) * (((m : ℝ) + 1) * η) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (m : ℝ) / ((m : ℝ) + 1) * (c / (4 * Cskew)) := by
            simp only [η]; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
        _ < 1 * (c / (4 * Cskew)) := mul_lt_mul_of_pos_right
            ((div_lt_one (by positivity)).2 (by linarith)) (by positivity)
        _ < c / (2 * Cskew) := by
            rw [one_mul]
            have hpos : 0 < c / (4 * Cskew) := by positivity
            have heq : c / (2 * Cskew) = 2 * (c / (4 * Cskew)) := by field_simp [hCskew.ne']; ring
            linarith
    have hdiff_ne : (A \ Bad).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hle := MeasureTheory.measureReal_mono hempty (measure_ne_top μ Bad)
      linarith
    obtain ⟨u, huA, huNotBad⟩ := hdiff_ne
    refine ⟨j, hpj, u, huA, fun i hi => ?_⟩
    by_contra hgt; push Not at hgt
    exact huNotBad (Set.mem_biUnion (Finset.mem_range.2 hi) hgt)
  choose jSeq hpSeq uSeq hbSeq hdefSeq using hex_ju
  have hpush : ∀ m, ∃ ν : ProbabilityMeasure (KovOf QR B),
      (∀ (s : ℕ) (F : (Fin s → Fin s → Matrix (Fin k) (Fin k) ℝ) → ℝ), Continuous F →
        ∫ x : KovOf QR B, F (fun l l' => RcanOf l.1 l'.1 x.1) ∂(ν : Measure (KovOf QR B)) =
          ovAvg (P (jSeq m)) (G (jSeq m) (uSeq m)) (Rc (jSeq m)) s F) ∧
      (∀ (a b : ℕ), (ν : Measure (KovOf QR B)).map (swapKov a b) = ν) := fun m =>
    step4_pushforward (hpSeq m) (Rc (jSeq m)) (hR (jSeq m))
      (fun x y a b => hB_entry (jSeq m) x y a b (hpSeq m)) (P (jSeq m)) (G (jSeq m) (uSeq m))
      (fun x => (hGm (jSeq m) x).comp (measurable_const.prodMk measurable_id))
      (hG0 (jSeq m) (uSeq m)) (hG1 (jSeq m) (uSeq m))
  choose νm hνm_ovAvg hνm_sw_all using hpush
  have hge_m : ∀ m, c / 2 ≤ ∫ x : KovOf QR B,
      √(frob (skewPart (RcanOf 0 1 x.1)) (skewPart (RcanOf 0 1 x.1))) ∂(νm m : Measure (KovOf QR B)) := fun m => by
    have hF_sk : Continuous (fun Γ : Fin 2 → Fin 2 → Matrix (Fin k) (Fin k) ℝ =>
        √(frob (skewPart (Γ 0 1)) (skewPart (Γ 0 1)))) := by
      refine Real.continuous_sqrt.comp (continuous_finsetSum univ fun a _ => continuous_finsetSum univ fun b _ => ?_)
      have hΓ01 : Continuous (fun Γ : Fin 2 → Fin 2 → Matrix (Fin k) (Fin k) ℝ => Γ 0 1) :=
        (continuous_apply 1).comp (continuous_apply 0)
      have hsk_ab : Continuous (fun Γ : Fin 2 → Fin 2 → Matrix (Fin k) (Fin k) ℝ => skewPart (Γ 0 1) a b) :=
        continuous_const.mul ((((continuous_apply b).comp ((continuous_apply a).comp hΓ01))).sub
          (((continuous_apply a).comp ((continuous_apply b).comp hΓ01))))
      exact hsk_ab.mul hsk_ab
    have heq : ∫ x : KovOf QR B, √(frob (skewPart (RcanOf 0 1 x.1)) (skewPart (RcanOf 0 1 x.1)))
        ∂(νm m : Measure (KovOf QR B)) =
        ovAvg (P (jSeq m)) (G (jSeq m) (uSeq m)) (Rc (jSeq m)) 2
          (fun Γ => √(frob (skewPart (Γ 0 1)) (skewPart (Γ 0 1)))) :=
      hνm_ovAvg m 2 _ hF_sk
    rw [heq]
    exact hbSeq m
  refine step4_limit_contra hsync hQR hBpos hc νm (fun a b m => hνm_sw_all m a b) hge_m
    denseFn hdense Φdense (fun _ _ _ => rfl) hΦdense_cont ?_
  intro s hs idx q r lam ns hlam
  set lamR : Fin r → Fin k → ℝ := fun j a => (lam j a : ℝ)
  have hcov_cont : Continuous (covMono q lamR ns) := by
    have hprod_c : ∀ (S : Finset (Fin r)) (f : Fin r → Matrix (Fin k) (Fin k) ℝ → ℝ),
        (∀ j ∈ S, Continuous (f j)) → Continuous (fun M => ∏ j ∈ S, f j M) := fun S f hf => by
      classical
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a S ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hf a (mem_insert_self a S)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))
    refine hprod_c univ _ fun j _ => ?_
    exact (continuous_finsetSum univ fun a _ => continuous_finsetSum univ fun b _ =>
      continuous_const.mul (((continuous_apply b).comp (continuous_apply a : Continuous fun M : Fin k → Fin k → ℝ => M a)).pow q)).pow (ns j)
  have hs2 : s - 2 + 2 = s := by omega
  let td : TestData := (s - 2, idx, q, ⟨r, fun j a => ⟨lam j a, hlam j a⟩, ns⟩)
  obtain ⟨i0, hi0⟩ := henum td
  have hdef_zero : Tendsto (fun m => defectAt (jSeq m) (uSeq m) td) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / ε)
    refine ⟨max (i0 + 1) N0, fun m hm => ?_⟩
    rw [Real.dist_eq, sub_zero, ← hi0]
    have hlt : i0 < m := lt_of_lt_of_le (Nat.lt_succ_self i0) ((le_max_left _ _).trans hm)
    have hmN : (N0 : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
    calc |defectAt (jSeq m) (uSeq m) (enum i0)| ≤ 1 / ((m : ℝ) + 1) := hdefSeq m i0 hlt
      _ < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have : 1 < (N0 : ℝ) * ε := (div_lt_iff₀ hε).1 hN0
        nlinarith
  have hdef_eq : ∀ m, defectAt (jSeq m) (uSeq m) td =
      (∫ x : KovOf QR B, Φdense s idx (resMat (fun i i' x => RcanOf i i' x.1) s x) *
          covMono q lamR ns (RcanOf 0 s x.1) ∂(νm m : Measure (KovOf QR B))) -
      1 / (s : ℝ) * (∫ x : KovOf QR B, Φdense s idx (resMat (fun i i' x => RcanOf i i' x.1) s x)
          ∂(νm m : Measure (KovOf QR B))) *
        (∫ x : KovOf QR B, covMono q lamR ns (RcanOf 0 1 x.1) ∂(νm m : Measure (KovOf QR B))) -
      1 / (s : ℝ) * ∑ ℓ ∈ Ico 1 s,
        ∫ x : KovOf QR B, Φdense s idx (resMat (fun i i' x => RcanOf i i' x.1) s x) *
          covMono q lamR ns (RcanOf 0 ℓ x.1) ∂(νm m : Measure (KovOf QR B)) := fun m => by
    simp only [defectAt, td, ggDefectOv]
    have hF1 : Continuous (fun Γ : Fin (s - 2 + 2 + 1) → Fin (s - 2 + 2 + 1) → Matrix (Fin k) (Fin k) ℝ =>
        Φdense (s - 2 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l')) *
          covMono q lamR ns (Γ 0 (Fin.last (s - 2 + 2)))) :=
      ((hΦdense_cont _ idx).comp (continuous_pi fun l => continuous_pi fun l' =>
        (continuous_apply (Fin.castSucc l')).comp (continuous_apply (Fin.castSucc l)))).mul
        (hcov_cont.comp ((continuous_apply (Fin.last _)).comp (continuous_apply 0)))
    have hF2 : Continuous (fun Γ : Fin (s - 2 + 2 + 1) → Fin (s - 2 + 2 + 1) → Matrix (Fin k) (Fin k) ℝ =>
        Φdense (s - 2 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l'))) :=
      (hΦdense_cont _ idx).comp (continuous_pi fun l => continuous_pi fun l' =>
        (continuous_apply (Fin.castSucc l')).comp (continuous_apply (Fin.castSucc l)))
    have hF3 : Continuous (fun Γ : Fin 2 → Fin 2 → Matrix (Fin k) (Fin k) ℝ => covMono q lamR ns (Γ 0 1)) :=
      hcov_cont.comp ((continuous_apply 1).comp (continuous_apply 0))
    have hF4 : ∀ ℓ : Fin (s - 2 + 2 + 1),
        Continuous (fun Γ : Fin (s - 2 + 2 + 1) → Fin (s - 2 + 2 + 1) → Matrix (Fin k) (Fin k) ℝ =>
          Φdense (s - 2 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l')) *
            covMono q lamR ns (Γ 0 ℓ)) := fun ℓ =>
      hF2.mul (hcov_cont.comp ((continuous_apply ℓ).comp (continuous_apply 0)))
    rw [← hνm_ovAvg m (s - 2 + 2 + 1) _ hF1, ← hνm_ovAvg m (s - 2 + 2 + 1) _ hF2, ← hνm_ovAvg m 2 _ hF3]
    have hsum_eq : ∑ ℓ ∈ univ.filter (fun ℓ : Fin (s - 2 + 2 + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s - 2 + 2),
        ovAvg (P (jSeq m)) (G (jSeq m) (uSeq m)) (Rc (jSeq m)) (s - 2 + 2 + 1)
          (fun Γ => Φdense (s - 2 + 2) idx (fun l l' => Γ (Fin.castSucc l) (Fin.castSucc l')) *
            covMono q lamR ns (Γ 0 ℓ)) =
        ∑ ℓ ∈ Ico 1 (s - 2 + 2),
          ∫ x : KovOf QR B, Φdense (s - 2 + 2) idx (resMat (fun i i' x => RcanOf i i' x.1) (s - 2 + 2) x) *
            covMono q lamR ns (RcanOf 0 ℓ x.1) ∂(νm m : Measure (KovOf QR B)) := by
      refine Finset.sum_nbij (fun ℓ : Fin (s - 2 + 2 + 1) => (ℓ : ℕ))
        (fun ℓ hℓ => by simp only [mem_filter, mem_univ, true_and, mem_Ico] at hℓ ⊢; exact hℓ)
        (fun a _ b _ h => Fin.ext h)
        (fun n hn => by
          simp only [Finset.mem_coe, mem_Ico] at hn ⊢
          exact ⟨⟨n, by omega⟩, by simp [hn.1, hn.2], rfl⟩)
        (fun ℓ _ => by rw [← hνm_ovAvg m (s - 2 + 2 + 1) _ (hF4 ℓ)]; rfl)
    rw [hsum_eq]
    generalize hs_eq : s - 2 + 2 = s' at *
    have hs' : s' = s := hs_eq ▸ hs2
    subst hs'
    rfl
  simpa only [← hdef_eq] using hdef_zero

/-! ### Step 5: conclusion -/

/-- **Stub. `thm:mgordon`, the quantitative final display**: there is `C` (depending on `k`, `α`, `Q`) such that, for
any non-decreasing non-negative `ϖ` (no limit at `0` needed), every `β ≥ 1` and `δ ∈ (0,1)`,
`liminf_n (E V₁ − E V₀)/n ≥ −k log(C/δ)(1/β + 1/(αβ)) − 2(Cδ + ϖ(δ))`. -/
theorem mgordon_quant (hsync : SyncFact) {k : ℕ} {α : ℝ} {QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ}
    {n p : ℕ → ℕ} {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)}
    (hS : ShellSeq k α QL QR Ah Bh n p SL SR) :
    ∃ C > 0, ∀ (ϖ : ℝ → ℝ), Monotone ϖ → (∀ x, 0 ≤ ϖ x) →
      ∀ f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ, (∀ j, ModCont ϖ (SL j) (SR j) (f j)) →
      ∀ β ≥ (1 : ℝ), ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ j in atTop,
        -(k * log (C / δ) * (1 / β + 1 / (α * β)) + 2 * (C * δ + ϖ δ)) - ε ≤
          (EVc Ah Bh (SL j) (SR j) (f j) 1 - EVc Ah Bh (SL j) (SR j) (f j) 0) / n j := by
  sorry

/-- **`thm:mgordon`** (with `fact:sync` as the hypothesis `hsync`, from the stub `mgordon_quant`):
`liminf_n (E V₁ − E V₀)/n ≥ 0`, for every `k`, every compact non-empty index sets on the Gram shells and every
deterministic `f` with `|f(x) − f(x')| ≤ n ϖ(d(x,x'))`. -/
theorem thm_mgordon (hsync : SyncFact) {k : ℕ} {α : ℝ} {QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ}
    {n p : ℕ → ℕ} {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)}
    (hS : ShellSeq k α QL QR Ah Bh n p SL SR) {ϖ : ℝ → ℝ} (hϖ : Modulus ϖ)
    {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ} (hf : ∀ j, ModCont ϖ (SL j) (SR j) (f j)) :
    ∀ ε > 0, ∀ᶠ j in atTop,
      -ε ≤ (EVc Ah Bh (SL j) (SR j) (f j) 1 - EVc Ah Bh (SL j) (SR j) (f j) 0) / n j := by
  obtain ⟨C, hC, hq⟩ := mgordon_quant hsync hS
  intro ε hε
  have hα := hS.hα
  -- `δ` with `2(Cδ + ϖ(δ)) < ε/3`
  have hlim : Tendsto (fun δ => C * δ + ϖ δ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => C * δ) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun δ : ℝ => C * δ) (𝓝 0) (𝓝 (C * 0)) :=
        ((continuous_const.mul continuous_id).tendsto (0 : ℝ))
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    simpa using h1.add hϖ.tendsto
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ + ϖ δ < ε / 6 ∧ δ ∈ Set.Ioo (0 : ℝ) 1 :=
    (hlim.eventually (gt_mem_nhds (by positivity))).and (Ioo_mem_nhdsGT zero_lt_one)
  obtain ⟨δ, hδ1, hδ⟩ := hev.exists
  -- `β` with `k log(C/δ)(1/β + 1/(αβ)) < ε/3`
  set K := |(k : ℝ) * log (C / δ)| * (1 + 1 / α)
  have hK : 0 ≤ K := by positivity
  set β := max 1 (3 * K / ε + 1)
  have hβ1 : 1 ≤ β := le_max_left _ _
  have hβ0 : 0 < β := by linarith
  have hβK : 3 * K / ε < β := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hterm : k * log (C / δ) * (1 / β + 1 / (α * β)) < ε / 3 := by
    have e : (k : ℝ) * log (C / δ) * (1 / β + 1 / (α * β)) = (k * log (C / δ)) * (1 + 1 / α) / β := by
      field_simp
    rw [e]
    have h1 : (k : ℝ) * log (C / δ) * (1 + 1 / α) ≤ K :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    rw [div_lt_iff₀ hβ0]
    have : K < ε / 3 * β := by
      rw [div_lt_iff₀ hε] at hβK; linarith
    linarith
  filter_upwards [hq ϖ hϖ.mono hϖ.nonneg f hf β hβ1 δ hδ (ε / 3) (by positivity)] with j hj
  linarith

/-! ### `rem:rsb-mult` (c): the scalar case on compact sets -/

/-- **`rem:rsb-mult` (c)**: for `k = 1`, `E V₀ ≤ E V₁` at every `n` for compact non-empty subsets of the
shells and continuous `f` (`thm_rsb_k1` on `δ`-nets, then `δ → 0`). -/
theorem thm_rsb_k1_compact {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {QL QR Ah Bh : Matrix (Fin 1) (Fin 1) ℝ}
    (hAh : Ah * Ahᵀ = QL) (hBh : Bh * Bhᵀ = QR) {SL : Set (Mat n 1)} {SR : Set (Mat p 1)}
    (hcL : IsCompact (X := Matrix (Fin n) (Fin 1) ℝ) SL) (hcR : IsCompact (X := Matrix (Fin p) (Fin 1) ℝ) SR)
    (hL0 : SL.Nonempty) (hR0 : SR.Nonempty) (hL : ∀ L ∈ SL, OnShell (n : ℝ) QL L)
    (hR : ∀ R ∈ SR, OnShell (p : ℝ) QR R) {f : Mat n 1 → Mat p 1 → ℝ}
    (hf : Continuous fun x : Matrix (Fin n) (Fin 1) ℝ × Matrix (Fin p) (Fin 1) ℝ => f x.1 x.2) :
    EVc Ah Bh SL SR f 0 ≤ EVc Ah Bh SL SR f 1 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hpr
  -- Compactness of `SL × SR`: `f` is bounded and uniformly continuous
  have hcP : IsCompact (X := (Fin n → Fin 1 → ℝ) × (Fin p → Fin 1 → ℝ)) (SL ×ˢ SR) :=
    hcL.prod hcR
  obtain ⟨Bf, hBf⟩ := hcP.exists_bound_of_continuousOn (f := fun x : (Fin n → Fin 1 → ℝ) × (Fin p → Fin 1 → ℝ) => f x.1 x.2) hf.continuousOn
  set Mf : ℝ := max Bf 0
  have hBf' : ∀ L ∈ SL, ∀ R ∈ SR, |f L R| ≤ Mf := fun L hLs R hRs => by
    have h1 : |f L R| ≤ Bf := by simpa [Real.norm_eq_abs] using hBf (L, R) ⟨hLs, hRs⟩
    exact h1.trans (le_max_left _ _)
  have hMf0 : 0 ≤ Mf := le_max_right _ _
  have hL_frob : ∀ L ∈ SL, √(frob L L) = √(n : ℝ) * √(trace QL) := fun L hLs => by
    have e : frob L L = n * trace QL := by
      rw [frob_eq_trace, hL L hLs, trace_smul, smul_eq_mul]
    rw [e, Real.sqrt_mul hnr.le]
  have hR_frob : ∀ R ∈ SR, √(frob R R) = √(p : ℝ) * √(trace QR) := fun R hRs => by
    have e : frob R R = p * trace QR := by
      rw [frob_eq_trace, hR R hRs, trace_smul, smul_eq_mul]
    rw [e, Real.sqrt_mul hpr.le]
  let Bnoise : (Noise n p 1 → ℝ) → ℝ := fun ω =>
    √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) * √(trace QL) * √(trace QR) +
      gN ω * √(frob Ah Ah) * √(trace QR) + hN ω * √(frob Bh Bh) * √(trace QL))
  have hBnoise_nn : ∀ ω, 0 ≤ Bnoise ω := fun ω => by
    have h1 : 0 ≤ opn (Xof fun e => ω (Sum.inl e)) := norm_nonneg _
    have h2 : 0 ≤ gN ω := Real.sqrt_nonneg _
    have h3 : 0 ≤ hN ω := Real.sqrt_nonneg _
    dsimp only [Bnoise]; positivity
  have hHP_pt : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ (ω : Noise n p 1 → ℝ) (L : Mat n 1), L ∈ SL →
      ∀ (R : Mat p 1), R ∈ SR → |√t * Zc L R ω + √(1 - t) * PsiC Ah Bh L R ω| ≤ Bnoise ω := by
    intro t ht ω L hLs R hRs
    have hst1 : √t ≤ 1 := Real.sqrt_le_one.2 ht.2
    have hst2 : √(1 - t) ≤ 1 := Real.sqrt_le_one.2 (by linarith [ht.1])
    have hZ : |Zc L R ω| ≤ √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) * √(trace QL) * √(trace QR)) := by
      rw [Zc, abs_mul, abs_inv, abs_of_pos hsp]
      have htr := abs_trace_le_opn L (Xof fun e => ω (Sum.inl e)) R
      rw [hL_frob L hLs, hR_frob R hRs] at htr
      calc (√(p : ℝ))⁻¹ * |trace (Lᵀ * Xof (fun e => ω (Sum.inl e)) * R)|
          ≤ (√(p : ℝ))⁻¹ * (opn (Xof fun e => ω (Sum.inl e)) * (√(n : ℝ) * √(trace QL)) *
              (√(p : ℝ) * √(trace QR))) :=
            mul_le_mul_of_nonneg_left htr (by positivity)
        _ = √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) * √(trace QL) * √(trace QR)) := by
            field_simp [hsp.ne']
    have hP : |PsiC Ah Bh L R ω| ≤
        √(n : ℝ) * (gN ω * √(frob Ah Ah) * √(trace QR) + hN ω * √(frob Bh Bh) * √(trace QL)) := by
      have hPsi_eq : PsiC Ah Bh L R ω =
          √((n : ℝ) / p) * frob (Xof fun e => ω (Sum.inr (Sum.inl e))) (R * Ah) +
          frob (Xof fun e => ω (Sum.inr (Sum.inr e))) (L * Bh) := by
        simp only [PsiC, PsiQ, frob_eq_sum_prod, Xof, Matrix.of_apply]
      rw [hPsi_eq]
      have h1 : |√((n : ℝ) / p) * frob (Xof fun e => ω (Sum.inr (Sum.inl e))) (R * Ah)| ≤
          √(n : ℝ) * (gN ω * √(frob Ah Ah) * √(trace QR)) := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div hnr.le]
        have htr := abs_frob_mul_le (Xof fun e => ω (Sum.inr (Sum.inl e))) R Ah
        rw [hR_frob R hRs] at htr
        calc √(n : ℝ) / √(p : ℝ) * |frob (Xof fun e => ω (Sum.inr (Sum.inl e))) (R * Ah)|
            ≤ √(n : ℝ) / √(p : ℝ) * (gN ω * (√(p : ℝ) * √(trace QR) * √(frob Ah Ah))) :=
              mul_le_mul_of_nonneg_left htr (by positivity)
          _ = √(n : ℝ) * (gN ω * √(frob Ah Ah) * √(trace QR)) := by field_simp [hsp.ne']
      have h2 : |frob (Xof fun e => ω (Sum.inr (Sum.inr e))) (L * Bh)| ≤
          √(n : ℝ) * (hN ω * √(frob Bh Bh) * √(trace QL)) := by
        have htr := abs_frob_mul_le (Xof fun e => ω (Sum.inr (Sum.inr e))) L Bh
        rw [hL_frob L hLs] at htr
        calc |frob (Xof fun e => ω (Sum.inr (Sum.inr e))) (L * Bh)|
            ≤ hN ω * (√(n : ℝ) * √(trace QL) * √(frob Bh Bh)) := htr
          _ = √(n : ℝ) * (hN ω * √(frob Bh Bh) * √(trace QL)) := by ring
      linarith [abs_add_le (√((n : ℝ) / p) * frob (Xof fun e => ω (Sum.inr (Sum.inl e))) (R * Ah))
        (frob (Xof fun e => ω (Sum.inr (Sum.inr e))) (L * Bh))]
    have hc1 : |√t * Zc L R ω| ≤ |Zc L R ω| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) hst1
    have hc2 : |√(1 - t) * PsiC Ah Bh L R ω| ≤ |PsiC Ah Bh L R ω| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) hst2
    dsimp only [Bnoise]
    linarith [abs_add_le (√t * Zc L R ω) (√(1 - t) * PsiC Ah Bh L R ω)]
  -- Pointwise bound on `|Hc|` on `SL × SR`
  have hHc_bdd : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (ω : Noise n p 1 → ℝ),
      ∃ B, ∀ L ∈ SL, ∀ R ∈ SR, |Hc Ah Bh f t ω L R| ≤ B := fun t ht ω =>
    ⟨Bnoise ω + Mf, fun L hLs R hRs => by
      have h1 := hHP_pt t ht ω L hLs R hRs
      have h2 := hBf' L hLs R hRs
      have htri : |Hc Ah Bh f t ω L R| ≤ |√t * Zc L R ω + √(1 - t) * PsiC Ah Bh L R ω| + |f L R| :=
        abs_add_le _ _
      linarith⟩
  -- Integrability of `ω ↦ mmSet S₁ S₂ (Hc Ah Bh f t ω)` for any nonempty `S₁ ⊆ SL`, `S₂ ⊆ SR`
  have hint_mm : ∀ (S₁ : Set (Mat n 1)) (S₂ : Set (Mat p 1)), S₁ ⊆ SL → S₂ ⊆ SR → S₁.Nonempty → S₂.Nonempty →
      ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        Integrable (fun ω : Noise n p 1 → ℝ => mmSet S₁ S₂ (Hc Ah Bh f t ω)) (gaussV 1) := by
    intro S₁ S₂ h1 h2 h10 h20 t ht
    obtain ⟨⟨hWi, _⟩, ⟨hgi, _⟩, ⟨hhi, _⟩⟩ := noise_expect (n := n) (p := p) (k := 1) hn hp
    have hdom_pt : ∀ ω : Noise n p 1 → ℝ, |mmSet S₁ S₂ (Hc Ah Bh f t ω)| ≤ Bnoise ω + Mf := fun ω => by
      have hBω : ∀ L ∈ S₁, ∀ R ∈ S₂, |Hc Ah Bh f t ω L R| ≤ Bnoise ω + Mf := fun L hLs R hRs => by
        have htri : |Hc Ah Bh f t ω L R| ≤ |√t * Zc L R ω + √(1 - t) * PsiC Ah Bh L R ω| + |f L R| :=
          abs_add_le _ _
        linarith [hHP_pt t ht ω L (h1 hLs) R (h2 hRs), hBf' L (h1 hLs) R (h2 hRs)]
      rw [abs_le]
      have ⟨L0, hL0'⟩ := h10
      have ⟨R0, hR0'⟩ := h20
      have hbddA : ∀ R ∈ S₂, BddAbove ((fun L => Hc Ah Bh f t ω L R) '' S₁) := fun R hRs =>
        ⟨Bnoise ω + Mf, by rintro _ ⟨L, hLs, rfl⟩; exact (abs_le.1 (hBω L hLs R hRs)).2⟩
      have hsup_ge : ∀ R ∈ S₂, -(Bnoise ω + Mf) ≤ supSet S₁ (Hc Ah Bh f t ω) R := fun R hRs =>
        (abs_le.1 (hBω L0 hL0' R hRs)).1.trans (le_csSup (hbddA R hRs) ⟨L0, hL0', rfl⟩)
      have hsup_le : ∀ R ∈ S₂, supSet S₁ (Hc Ah Bh f t ω) R ≤ Bnoise ω + Mf := fun R hRs =>
        csSup_le (Set.Nonempty.image _ h10) (by rintro _ ⟨L, hLs, rfl⟩; exact (abs_le.1 (hBω L hLs R hRs)).2)
      have hbddB : BddBelow (supSet S₁ (Hc Ah Bh f t ω) '' S₂) :=
        ⟨-(Bnoise ω + Mf), by rintro _ ⟨R, hRs, rfl⟩; exact hsup_ge R hRs⟩
      constructor
      · exact le_csInf (Set.Nonempty.image _ h20) (by rintro _ ⟨R, hRs, rfl⟩; exact hsup_ge R hRs)
      · exact (csInf_le hbddB ⟨R0, hR0', rfl⟩).trans (hsup_le R0 hR0')
    have hcont : Continuous (fun ω : Noise n p 1 → ℝ => mmSet S₁ S₂ (Hc Ah Bh f t ω)) := by
      refine continuous_iff_continuousAt.2 fun ω₀ => Metric.continuousAt_iff.2 fun r hr => ?_
      have hlin : ∀ ω L R, Hc Ah Bh f t ω L R - Hc Ah Bh f t ω₀ L R =
          √t * Zc L R (ω - ω₀) + √(1 - t) * PsiC Ah Bh L R (ω - ω₀) := fun ω L R => by
        simp only [Hc, Zc, PsiC, PsiQ, Xof]
        have h1' : trace (Lᵀ * Matrix.of (fun i j => ω (Sum.inl (i, j))) * R) -
            trace (Lᵀ * Matrix.of (fun i j => ω₀ (Sum.inl (i, j))) * R) =
            trace (Lᵀ * Matrix.of (fun i j => (ω - ω₀) (Sum.inl (i, j))) * R) := by
          rw [← trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2
        have h2' : (∑ e : Fin p × Fin 1, ω (Sum.inr (Sum.inl e)) * (R * Ah) e.1 e.2) -
            (∑ e : Fin p × Fin 1, ω₀ (Sum.inr (Sum.inl e)) * (R * Ah) e.1 e.2) =
            ∑ e : Fin p × Fin 1, (ω - ω₀) (Sum.inr (Sum.inl e)) * (R * Ah) e.1 e.2 := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun e _ => by simp [sub_mul]
        have h3' : (∑ e : Fin n × Fin 1, ω (Sum.inr (Sum.inr e)) * (L * Bh) e.1 e.2) -
            (∑ e : Fin n × Fin 1, ω₀ (Sum.inr (Sum.inr e)) * (L * Bh) e.1 e.2) =
            ∑ e : Fin n × Fin 1, (ω - ω₀) (Sum.inr (Sum.inr e)) * (L * Bh) e.1 e.2 := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun e _ => by simp [sub_mul]
        linear_combination √t * (√(p : ℝ))⁻¹ * h1' + √(1 - t) * √((n : ℝ) / p) * h2' + √(1 - t) * h3'
      have hcont_zero : ContinuousAt (fun ω : Noise n p 1 → ℝ => Bnoise (ω - ω₀)) ω₀ := by
        have hsub : Continuous (fun ω : Noise n p 1 → ℝ => ω - ω₀) := continuous_id.sub continuous_const
        have hc : Continuous (fun ω : Noise n p 1 → ℝ => Bnoise (ω - ω₀)) :=
          continuous_const.mul ((((continuous_Wop.comp hsub).mul continuous_const).mul continuous_const).add
            (((continuous_gN.comp hsub).mul continuous_const).mul continuous_const) |>.add
            (((continuous_hN.comp hsub).mul continuous_const).mul continuous_const))
        exact hc.continuousAt
      have hval0 : Bnoise (ω₀ - ω₀) = 0 := by
        simp only [Bnoise, sub_self, Pi.zero_apply, gN, hN, Xof, frob, opn]
        have hW0 : (Matrix.of (fun (_ : Fin n) (_ : Fin p) => (0 : ℝ))) = 0 := rfl
        simp [hW0]
      obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.1 hcont_zero r hr
      refine ⟨δ', hδ', fun ω hω => ?_⟩
      have hbd := hball hω
      rw [hval0, Real.dist_eq, sub_zero, abs_of_nonneg (hBnoise_nn (ω - ω₀))] at hbd
      set cω := Bnoise (ω - ω₀)
      have hdiff_pt : ∀ L ∈ S₁, ∀ R ∈ S₂, |Hc Ah Bh f t ω L R - Hc Ah Bh f t ω₀ L R| ≤ cω := fun L hLs R hRs => by
        rw [hlin ω L R]
        exact hHP_pt t ht (ω - ω₀) L (h1 hLs) R (h2 hRs)
      have hmm_mono : ∀ (H₁ H₂ : Mat n 1 → Mat p 1 → ℝ),
          (∃ B, ∀ L ∈ S₁, ∀ R ∈ S₂, |H₁ L R| ≤ B) → (∃ B, ∀ L ∈ S₁, ∀ R ∈ S₂, |H₂ L R| ≤ B) →
          (∀ L ∈ S₁, ∀ R ∈ S₂, H₁ L R ≤ H₂ L R + cω) → mmSet S₁ S₂ H₁ ≤ mmSet S₁ S₂ H₂ + cω := by
        intro H₁ H₂ ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ hle
        have hbddA2 : ∀ R ∈ S₂, BddAbove ((fun L => H₂ L R) '' S₁) := fun R hRs =>
          ⟨B₂, by rintro _ ⟨L, hLs, rfl⟩; exact (abs_le.1 (hB₂ L hLs R hRs)).2⟩
        have hsup_le : ∀ R ∈ S₂, supSet S₁ H₁ R ≤ supSet S₁ H₂ R + cω := fun R hRs =>
          csSup_le (Set.Nonempty.image _ h10) (by
            rintro _ ⟨L, hLs, rfl⟩
            exact (hle L hLs R hRs).trans (add_le_add_left (le_csSup (hbddA2 R hRs) ⟨L, hLs, rfl⟩) cω))
        have hbddB1 : BddBelow (supSet S₁ H₁ '' S₂) := by
          obtain ⟨L0, hL0'⟩ := h10
          refine ⟨-B₁, ?_⟩
          rintro _ ⟨R, hRs, rfl⟩
          exact (abs_le.1 (hB₁ L0 hL0' R hRs)).1.trans
            (le_csSup ⟨B₁, by rintro _ ⟨L, hLs, rfl⟩; exact (abs_le.1 (hB₁ L hLs R hRs)).2⟩ ⟨L0, hL0', rfl⟩)
        rw [← sub_le_iff_le_add]
        refine le_csInf (Set.Nonempty.image _ h20) ?_
        rintro _ ⟨R, hRs, rfl⟩
        rw [sub_le_iff_le_add]
        exact (csInf_le hbddB1 ⟨R, hRs, rfl⟩).trans (hsup_le R hRs)
      obtain ⟨B1, hB1⟩ := hHc_bdd t ht ω
      obtain ⟨B0, hB0⟩ := hHc_bdd t ht ω₀
      have hle1 := hmm_mono (Hc Ah Bh f t ω) (Hc Ah Bh f t ω₀)
        ⟨B1, fun L hLs R hRs => hB1 L (h1 hLs) R (h2 hRs)⟩
        ⟨B0, fun L hLs R hRs => hB0 L (h1 hLs) R (h2 hRs)⟩
        fun L hLs R hRs => by linarith [(abs_le.1 (hdiff_pt L hLs R hRs)).2]
      have hle2 := hmm_mono (Hc Ah Bh f t ω₀) (Hc Ah Bh f t ω)
        ⟨B0, fun L hLs R hRs => hB0 L (h1 hLs) R (h2 hRs)⟩
        ⟨B1, fun L hLs R hRs => hB1 L (h1 hLs) R (h2 hRs)⟩
        fun L hLs R hRs => by linarith [(abs_le.1 (hdiff_pt L hLs R hRs)).1]
      rw [Real.dist_eq]
      exact (abs_le.2 ⟨by linarith, by linarith⟩).trans_lt hbd
    have hdom_int : Integrable (fun ω : Noise n p 1 → ℝ => Bnoise ω + Mf) (gaussV 1) :=
      ((((hWi.mul_const _).mul_const _).add ((hgi.mul_const _).mul_const _)).add
        ((hhi.mul_const _).mul_const _)).const_mul _ |>.add (integrable_const Mf)
    exact hdom_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hdom_pt ω)
  -- Now prove `EVc 0 ≤ EVc 1 + ε` for every `ε > 0`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have huc := hcP.uniformContinuousOn_of_continuous (f := fun x : (Fin n → Fin 1 → ℝ) × (Fin p → Fin 1 → ℝ) => f x.1 x.2) hf.continuousOn
  obtain ⟨η, hη, hηf⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 4) (by positivity)
  obtain ⟨⟨hWi, hW⟩, ⟨hgi, hg⟩, ⟨hhi, hh⟩⟩ := noise_expect (n := n) (p := p) (k := 1) hn hp
  set En : ℝ := √(n : ℝ) * (√((32 * gm 1 + 1) * (n + p)) * (√(trace QR) + √(trace QL)) +
    √(p * 1 + 1) * √(frob Ah Ah) + √(n * 1 + 1) * √(frob Bh Bh))
  have hEn0 : 0 ≤ En := by positivity
  set δ : ℝ := min (1 / 2) (min (η / (2 * (max (√(n : ℝ)) (√(p : ℝ)) + 1))) (ε / (4 * (En + 1))))
  have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_f : max (√(n : ℝ)) (√(p : ℝ)) * δ < η := by
    have h1 : δ ≤ η / (2 * (max (√(n : ℝ)) (√(p : ℝ)) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 0 < max (√(n : ℝ)) (√(p : ℝ)) + 1 := by positivity
    have h3 : max (√(n : ℝ)) (√(p : ℝ)) * δ ≤
        max (√(n : ℝ)) (√(p : ℝ)) * (η / (2 * (max (√(n : ℝ)) (√(p : ℝ)) + 1))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : max (√(n : ℝ)) (√(p : ℝ)) / (2 * (max (√(n : ℝ)) (√(p : ℝ)) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [le_max_left (√(n : ℝ)) (√(p : ℝ))]
    calc max (√(n : ℝ)) (√(p : ℝ)) * δ
        ≤ (max (√(n : ℝ)) (√(p : ℝ)) / (2 * (max (√(n : ℝ)) (√(p : ℝ)) + 1))) * η := by
          linarith [show max (√(n : ℝ)) (√(p : ℝ)) * (η / (2 * (max (√(n : ℝ)) (√(p : ℝ)) + 1))) =
            (max (√(n : ℝ)) (√(p : ℝ)) / (2 * (max (√(n : ℝ)) (√(p : ℝ)) + 1))) * η by ring]
      _ < 1 * η := mul_lt_mul_of_pos_right h4 hη
      _ = η := one_mul η
  have hδ_E : δ * En ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * (En + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc δ * En ≤ (ε / (4 * (En + 1))) * En := mul_le_mul_of_nonneg_right h1 hEn0
      _ ≤ (ε / (4 * (En + 1))) * (En + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 4 := by field_simp [(by positivity : En + 1 ≠ 0)]
  -- Build finite `δ`-nets `NL ⊆ SL`, `NR ⊆ SR`
  obtain ⟨_, _, hnetL_ex⟩ := net_exists 1 QL
  obtain ⟨_, _, hnetR_ex⟩ := net_exists 1 QR
  obtain ⟨NL, hNL_sub, _, hNL_cov⟩ := hnetL_ex n hn SL hL δ ⟨hδ0, hδ1⟩
  obtain ⟨NR, hNR_sub, _, hNR_cov⟩ := hnetR_ex p hp SR hR δ ⟨hδ0, hδ1⟩
  have hNL0 : (NL : Set (Mat n 1)).Nonempty := by
    obtain ⟨L, hLs⟩ := hL0
    obtain ⟨L', hL'N, _⟩ := hNL_cov L hLs
    exact ⟨L', hL'N⟩
  have hNR0 : (NR : Set (Mat p 1)).Nonempty := by
    obtain ⟨R, hRs⟩ := hR0
    obtain ⟨R', hR'N, _⟩ := hNR_cov R hRs
    exact ⟨R', hR'N⟩
  -- `f` satisfies `ModCont` with `ϖ d := if d ≤ δ then ε / (4 * n) else max (ε / (4 * n)) (2 * Mf / n)`
  set ϖ : ℝ → ℝ := fun d => if d ≤ δ then ε / (4 * n) else max (ε / (4 * n)) (2 * Mf / n)
  have hϖ_mono : Monotone ϖ := by
    intro a b hab
    simp only [ϖ]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact le_max_left _ _
    · exact absurd (hab.trans h2) h1
    · exact le_rfl
  have hf_mod : ModCont ϖ SL SR f := by
    intro L hLs L' hL's R hRs R' hR's
    simp only [ϖ]
    split_ifs with hd
    · have hdist : @dist ((Fin n → Fin 1 → ℝ) × (Fin p → Fin 1 → ℝ)) _ (L, R) (L', R') < η := by
        rw [Prod.dist_eq, max_lt_iff]
        have hmat_le : ∀ {m : ℕ} (M : Mat m 1), ‖(fun i a => M i a)‖ ≤ √(frob M M) := fun M => by
          rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
          intro i; rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
          intro a; rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          refine Real.sqrt_le_sqrt ?_
          rw [frob_eq_sum_prod]
          have : M i a ^ 2 = M i a * M i a := sq _
          rw [this]
          exact single_le_sum (f := fun p : Fin _ × Fin 1 => M p.1 p.2 * M p.1 p.2)
            (fun p _ => mul_self_nonneg _) (mem_univ (i, a))
        constructor
        · rw [dist_eq_norm]
          calc ‖(fun i a => (L - L') i a)‖ ≤ √(frob (L - L') (L - L')) := hmat_le (L - L')
            _ ≤ dLR L L' R R' * √(n : ℝ) := dLR_left_le le_rfl hn
            _ = √(n : ℝ) * dLR L L' R R' := mul_comm _ _
            _ ≤ max (√(n : ℝ)) (√(p : ℝ)) * δ := mul_le_mul (le_max_left _ _) hd (by unfold dLR; positivity) (by positivity)
            _ < η := hδ_f
        · rw [dist_eq_norm]
          calc ‖(fun i a => (R - R') i a)‖ ≤ √(frob (R - R') (R - R')) := hmat_le (R - R')
            _ ≤ dLR L L' R R' * √(p : ℝ) := dLR_right_le le_rfl hp
            _ = √(p : ℝ) * dLR L L' R R' := mul_comm _ _
            _ ≤ max (√(n : ℝ)) (√(p : ℝ)) * δ := mul_le_mul (le_max_right _ _) hd (by unfold dLR; positivity) (by positivity)
            _ < η := hδ_f
      have h1 := hηf (L, R) ⟨hLs, hRs⟩ (L', R') ⟨hL's, hR's⟩ hdist
      rw [Real.dist_eq] at h1
      have : (n : ℝ) * (ε / (4 * n)) = ε / 4 := by field_simp [hnr.ne']
      linarith
    · have h1 := hBf' L hLs R hRs
      have h2 := hBf' L' hL's R' hR's
      have htri : |f L R - f L' R'| ≤ |f L R| + |f L' R'| := abs_sub _ _
      have h3 : 2 * Mf = (n : ℝ) * (2 * Mf / n) := by field_simp [hnr.ne']
      have h4 : (n : ℝ) * (2 * Mf / n) ≤ (n : ℝ) * max (ε / (4 * n)) (2 * Mf / n) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hnr.le
      linarith
  -- Bound `|EVc SL SR t - EVc NL NR t| ≤ ε / 2` for `t ∈ {0, 1}`
  have hnet_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |EVc Ah Bh SL SR f t - EVc Ah Bh (NL : Set (Mat n 1)) (NR : Set (Mat p 1)) f t| ≤ ε / 2 := fun t ht => by
    rw [EVc, EVc, ← integral_sub (hint_mm SL SR subset_rfl subset_rfl hL0 hR0 t ht)
      (hint_mm NL NR hNL_sub hNR_sub hNL0 hNR0 t ht)]
    have hpt : ∀ ω : Noise n p 1 → ℝ,
        |mmSet SL SR (Hc Ah Bh f t ω) - mmSet (NL : Set (Mat n 1)) (NR : Set (Mat p 1)) (Hc Ah Bh f t ω)| ≤
          δ * √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) * (√(trace QR) + √(trace QL)) +
            gN ω * √(frob Ah Ah) + hN ω * √(frob Bh Bh)) + ε / 4 := fun ω => by
      refine mmSet_net_le hNL_sub hNR_sub hNL0 hNR0 hNL_cov hNR_cov (hHc_bdd t ht ω) ?_
      intro L hLs L' hL's R hRs R' hR's hd
      have h := modulus_pt (Ah := Ah) (Bh := Bh) hn hp hL hR hϖ_mono hf_mod ht ω hLs hL's hRs hR's hd
      have heq : (n : ℝ) * ϖ δ = ε / 4 := by
        simp only [ϖ, le_refl, ite_true]; field_simp [hnr.ne']
      linarith
    have hi1 : Integrable (fun ω : Noise n p 1 → ℝ => opn (Xof fun e => ω (Sum.inl e)) * (√(trace QR) + √(trace QL))) (gaussV 1) :=
      hWi.mul_const _
    have hi2 : Integrable (fun ω : Noise n p 1 → ℝ => gN ω * √(frob Ah Ah)) (gaussV 1) := hgi.mul_const _
    have hi3 : Integrable (fun ω : Noise n p 1 → ℝ => hN ω * √(frob Bh Bh)) (gaussV 1) := hhi.mul_const _
    have hi12 : Integrable (fun ω : Noise n p 1 → ℝ =>
        opn (Xof fun e => ω (Sum.inl e)) * (√(trace QR) + √(trace QL)) + gN ω * √(frob Ah Ah)) (gaussV 1) :=
      hi1.add hi2
    have hi123 : Integrable (fun ω : Noise n p 1 → ℝ =>
        opn (Xof fun e => ω (Sum.inl e)) * (√(trace QR) + √(trace QL)) + gN ω * √(frob Ah Ah) +
          hN ω * √(frob Bh Bh)) (gaussV 1) :=
      hi12.add hi3
    have hi_mul : Integrable (fun ω : Noise n p 1 → ℝ =>
        δ * √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) * (√(trace QR) + √(trace QL)) +
          gN ω * √(frob Ah Ah) + hN ω * √(frob Bh Bh))) (gaussV 1) :=
      hi123.const_mul (δ * √(n : ℝ))
    have hint_rhs : Integrable (fun ω : Noise n p 1 → ℝ =>
        δ * √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) * (√(trace QR) + √(trace QL)) +
          gN ω * √(frob Ah Ah) + hN ω * √(frob Bh Bh)) + ε / 4) (gaussV 1) :=
      hi_mul.add (integrable_const (ε / 4))
    calc |∫ ω, (mmSet SL SR (Hc Ah Bh f t ω) - mmSet (NL : Set _) (NR : Set _) (Hc Ah Bh f t ω)) ∂(gaussV 1)|
        ≤ ∫ ω, |mmSet SL SR (Hc Ah Bh f t ω) - mmSet (NL : Set _) (NR : Set _) (Hc Ah Bh f t ω)| ∂(gaussV 1) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (δ * √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) * (√(trace QR) + √(trace QL)) +
            gN ω * √(frob Ah Ah) + hN ω * √(frob Bh Bh)) + ε / 4) ∂(gaussV 1) :=
          integral_mono ((hint_mm SL SR subset_rfl subset_rfl hL0 hR0 t ht).sub
            (hint_mm NL NR hNL_sub hNR_sub hNL0 hNR0 t ht)).abs hint_rhs hpt
      _ = δ * √(n : ℝ) * ((∫ ω, opn (Xof fun e => ω (Sum.inl e)) ∂(gaussV (E := Noise n p 1) 1)) *
            (√(trace QR) + √(trace QL)) +
            (∫ ω, gN ω ∂(gaussV (E := Noise n p 1) 1)) * √(frob Ah Ah) +
            (∫ ω, hN ω ∂(gaussV (E := Noise n p 1) 1)) * √(frob Bh Bh)) + ε / 4 := by
          rw [integral_add hi_mul (integrable_const (ε / 4)), integral_const_mul,
            integral_add hi12 hi3, integral_add hi1 hi2,
            integral_mul_const, integral_mul_const, integral_mul_const, integral_const]
          simp
      _ ≤ δ * En + ε / 4 := by
          have h1 : (∫ ω, opn (Xof fun e => ω (Sum.inl e)) ∂(gaussV (E := Noise n p 1) 1)) *
              (√(trace QR) + √(trace QL)) +
              (∫ ω, gN ω ∂(gaussV (E := Noise n p 1) 1)) * √(frob Ah Ah) +
              (∫ ω, hN ω ∂(gaussV (E := Noise n p 1) 1)) * √(frob Bh Bh) ≤
              √((32 * gm 1 + 1) * (n + p)) * (√(trace QR) + √(trace QL)) +
              √(p * 1 + 1) * √(frob Ah Ah) + √(n * 1 + 1) * √(frob Bh Bh) := by
            have hg' : ∫ ω, gN ω ∂(gaussV (E := Noise n p 1) 1) ≤ √((p : ℝ) * 1 + 1) := by simpa using hg
            have hh' : ∫ ω, hN ω ∂(gaussV (E := Noise n p 1) 1) ≤ √((n : ℝ) * 1 + 1) := by simpa using hh
            have ha := mul_le_mul_of_nonneg_right hW (by positivity : 0 ≤ √(trace QR) + √(trace QL))
            have hb := mul_le_mul_of_nonneg_right hg' (Real.sqrt_nonneg (frob Ah Ah))
            have hc := mul_le_mul_of_nonneg_right hh' (Real.sqrt_nonneg (frob Bh Bh))
            linarith
          have h2 : δ * √(n : ℝ) * ((∫ ω, opn (Xof fun e => ω (Sum.inl e)) ∂(gaussV (E := Noise n p 1) 1)) *
              (√(trace QR) + √(trace QL)) +
              (∫ ω, gN ω ∂(gaussV (E := Noise n p 1) 1)) * √(frob Ah Ah) +
              (∫ ω, hN ω ∂(gaussV (E := Noise n p 1) 1)) * √(frob Bh Bh)) ≤ δ * En := by
            have : δ * En = δ * √(n : ℝ) * (√((32 * gm 1 + 1) * (n + p)) * (√(trace QR) + √(trace QL)) +
                √(p * 1 + 1) * √(frob Ah Ah) + √(n * 1 + 1) * √(frob Bh Bh)) := by simp only [En]; ring
            rw [this]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith
      _ ≤ ε / 2 := by linarith
  -- Compare on the finite nets `NL`, `NR` via `gaussRep_concrete` and `thm_rsb_k1`
  have hnet_cmp : EVc Ah Bh (NL : Set (Mat n 1)) (NR : Set (Mat p 1)) f 0 ≤
      EVc Ah Bh (NL : Set (Mat n 1)) (NR : Set (Mat p 1)) f 1 := by
    have : Nonempty NL := hNL0.to_subtype
    have : Nonempty NR := hNR0.to_subtype
    obtain ⟨N, A, B, hGR, hlaw⟩ := gaussRep_concrete hn hp hAh hBh
      (fun x : NL => x.1) (fun y : NR => y.1)
    let f0 : NL × NR → ℝ := fun x => f x.1.1 x.2.1
    have hVmm_eq : ∀ t (ω : Noise n p 1 → ℝ),
        mmSet (NL : Set (Mat n 1)) (NR : Set (Mat p 1)) (Hc Ah Bh f t ω) =
          Vmm (fun x : NL × NR => √t * Zc x.1.1 x.2.1 ω + √(1 - t) * PsiC Ah Bh x.1.1 x.2.1 ω + f0 x) := by
      intro t ω
      have hsup : ∀ R : NR, supSet (NL : Set (Mat n 1)) (Hc Ah Bh f t ω) R.1 =
          univ.sup' univ_nonempty fun L : NL => Hc Ah Bh f t ω L.1 R.1 := fun R => by
        simp only [supSet]
        have himg : (fun L => Hc Ah Bh f t ω L R.1) '' (NL : Set (Mat n 1)) =
            (univ.image fun L : NL => Hc Ah Bh f t ω L.1 R.1 : Set ℝ) := by
          ext y; simp
        rw [himg, Finset.coe_image, ← Finset.sup'_eq_csSup_image]
      simp only [mmSet]
      have himg : supSet (NL : Set (Mat n 1)) (Hc Ah Bh f t ω) '' (NR : Set (Mat p 1)) =
          (univ.image fun R : NR => univ.sup' univ_nonempty fun L : NL => Hc Ah Bh f t ω L.1 R.1 : Set ℝ) := by
        ext y; simp only [Set.mem_image, Finset.mem_coe, Finset.coe_image, mem_univ, true_and, Subtype.exists]
        constructor
        · rintro ⟨R, hR', rfl⟩; exact ⟨R, hR', (hsup ⟨R, hR'⟩).symm⟩
        · rintro ⟨R, hR', rfl⟩; exact ⟨R, hR', hsup ⟨R, hR'⟩⟩
      rw [himg, Finset.coe_image, ← Finset.inf'_eq_csInf_image]; rfl
    have hVmm_cont : Continuous (Vmm (IL := NL) (IR := NR)) := continuous_Vmm
    have hEV_eq : ∀ t : ℝ, EVc Ah Bh (NL : Set (Mat n 1)) (NR : Set (Mat p 1)) f t =
        ∫ g, Vmm (Ht A B f0 t g) ∂(gaussPi (N + 1)) := fun t => by
      let ψt : ((NL × NR → ℝ) × (NL × NR → ℝ)) → ℝ :=
        fun p => Vmm (fun x => √t * p.1 x + √(1 - t) * p.2 x + f0 x)
      have hψc : Continuous ψt :=
        hVmm_cont.comp (continuous_pi fun x =>
          ((continuous_const.mul ((continuous_apply x).comp continuous_fst)).add
            (continuous_const.mul ((continuous_apply x).comp continuous_snd))).add continuous_const)
      have h1 : ∫ g, Vmm (Ht A B f0 t g) ∂(gaussPi (N + 1)) =
          ∫ p, ψt p ∂((gaussPi (N + 1)).map (fun g => (A *ᵥ g, B *ᵥ g))) := by
        have hmAB : Measurable (fun g : Fin (N + 1) → ℝ => (A *ᵥ g, B *ᵥ g)) :=
          (Lmat' A).continuous.measurable.prodMk (Lmat' B).continuous.measurable
        rw [integral_map hmAB.aemeasurable hψc.aestronglyMeasurable]
        rfl
      have h2 : EVc Ah Bh (NL : Set (Mat n 1)) (NR : Set (Mat p 1)) f t =
          ∫ p, ψt p ∂((gaussV 1).map (fun ω : Noise n p 1 → ℝ =>
            ((fun x : NL × NR => Zc x.1.1 x.2.1 ω), (fun x : NL × NR => PsiC Ah Bh x.1.1 x.2.1 ω)))) := by
        have hm : Measurable (fun ω : Noise n p 1 → ℝ =>
            ((fun x : NL × NR => Zc x.1.1 x.2.1 ω), (fun x : NL × NR => PsiC Ah Bh x.1.1 x.2.1 ω))) := by
          refine Measurable.prodMk (measurable_pi_iff.2 fun x => ?_) (measurable_pi_iff.2 fun x => ?_)
          · simp only [Zc, trace_eq_linform]
            exact measurable_const.mul (Finset.measurable_sum univ fun ij _ =>
              measurable_const.mul (measurable_pi_apply (Sum.inl ij)))
          · simp only [PsiC, PsiQ_eq]
            exact Finset.measurable_sum univ fun u _ =>
              measurable_const.mul (measurable_pi_apply (Sum.inr u))
        rw [integral_map hm.aemeasurable hψc.aestronglyMeasurable, EVc]
        congr 1; ext ω; exact hVmm_eq t ω
      rw [h1, h2, hlaw]
    rw [hEV_eq 0, hEV_eq 1]
    have h0' : (fun g => Vmm (Ht A B f0 0 g)) = (fun g => Vmm (B *ᵥ g + f0)) := by
      ext g; simp [Ht]
    have h1' : (fun g => Vmm (Ht A B f0 1 g)) = (fun g => Vmm (A *ᵥ g + f0)) := by
      ext g; simp [Ht]
    rw [h0', h1']
    exact thm_rsb_k1 (A := A) (B := B) f0 (m := 1) one_pos hnr hpr
      (fun x : NL => hL x.1 (hNL_sub x.2)) (fun y : NR => hR y.1 (hNR_sub y.2)) hGR
  have h0 := (abs_le.1 (hnet_diff 0 ⟨le_rfl, zero_le_one⟩)).2
  have h1 := (abs_le.1 (hnet_diff 1 ⟨zero_le_one, le_rfl⟩)).1
  linarith

end FrozenCGMT.Static

end
