/-
Paper II, `lem:tourn` (Stearns): every tournament on `2^{r-1}` vertices contains a transitive subtournament on `r`
vertices.

A tournament is a relation `T` on the vertices with `T u v ∨ T v u` for `u ≠ v` (antisymmetry is not needed for
existence). A transitive subtournament on `r + 1` vertices is an injective `f : Fin (r + 1) → V` with
`T (f i) (f j)` for all `i < j`. `exists_transitive` is the statement with `r + 1` in place of `r`.
-/
import Mathlib

open Finset

namespace FrozenCGMT.Static

/-- **`lem:tourn`**: a tournament on a set `s` of at least `2^r` vertices contains a transitive subtournament on
`r + 1` of them. -/
theorem exists_transitive {V : Type*} [DecidableEq V] (T : V → V → Prop) [DecidableRel T]
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u) (r : ℕ) (s : Finset V) (hs : 2 ^ r ≤ s.card) :
    ∃ f : Fin (r + 1) → V, Function.Injective f ∧ (∀ i, f i ∈ s) ∧ ∀ i j, i < j → T (f i) (f j) := by
  induction r generalizing s with
  | zero =>
    obtain ⟨v, hv⟩ := card_pos.1 (by simpa using hs)
    exact ⟨fun _ => v, fun i j _ => Fin.subsingleton_one.elim i j, fun _ => hv, fun i j hij => absurd hij (by omega)⟩
  | succ r ih =>
    have hpos : 0 < s.card := lt_of_lt_of_le (by positivity) hs
    obtain ⟨v, hv⟩ := card_pos.1 hpos
    set O := (s.erase v).filter (fun u => T v u)
    set I := (s.erase v).filter (fun u => ¬ T v u)
    have hsplit : O.card + I.card = s.card - 1 := by
      rw [card_filter_add_card_filter_not, card_erase_of_mem hv]
    have hbig : 2 ^ r ≤ O.card ∨ 2 ^ r ≤ I.card := by
      by_contra h
      push Not at h
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    rcases hbig with hO | hI
    · -- `v` is a source for the out-neighbours
      obtain ⟨g, ginj, gmem, gT⟩ := ih O hO
      have gO : ∀ i, g i ≠ v ∧ g i ∈ s ∧ T v (g i) := fun i => by
        have := gmem i
        simp only [O, mem_filter, mem_erase] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
      refine ⟨Fin.cons v g, ?_, ?_, ?_⟩
      · intro i j hij
        induction i using Fin.cases <;> induction j using Fin.cases
        · rfl
        · simp only [Fin.cons_zero, Fin.cons_succ] at hij; exact absurd hij.symm (gO _).1
        · simp only [Fin.cons_zero, Fin.cons_succ] at hij; exact absurd hij (gO _).1
        · simp only [Fin.cons_succ] at hij; rw [ginj hij]
      · intro i
        induction i using Fin.cases
        · simpa using hv
        · simpa using (gO _).2.1
      · intro i j hij
        induction j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j =>
          induction i using Fin.cases with
          | zero => simpa using (gO j).2.2
          | succ i => simpa using gT i j (Fin.succ_lt_succ_iff.1 hij)
    · -- `v` is a sink for the in-neighbours
      obtain ⟨g, ginj, gmem, gT⟩ := ih I hI
      have gI : ∀ i, g i ≠ v ∧ g i ∈ s ∧ T (g i) v := fun i => by
        have := gmem i
        simp only [I, mem_filter, mem_erase] at this
        exact ⟨this.1.1, this.1.2, (htot _ _ this.1.1).resolve_right this.2⟩
      refine ⟨Fin.snoc g v, ?_, ?_, ?_⟩
      · intro i j hij
        induction i using Fin.lastCases <;> induction j using Fin.lastCases
        · rfl
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact absurd hij.symm (gI _).1
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact absurd hij (gI _).1
        · simp only [Fin.snoc_castSucc] at hij; rw [ginj hij]
      · intro i
        induction i using Fin.lastCases
        · simpa using hv
        · simpa using (gI _).2.1
      · intro i j hij
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt.2 (Fin.le_last _))
        | cast i =>
          induction j using Fin.lastCases with
          | last => simpa using (gI i).2.2
          | cast j => simpa using gT i j (Fin.castSucc_lt_castSucc_iff.1 hij)

/-- **`lem:tourn`** in the paper's form: on `2^{r-1}` vertices (`r ≥ 1`) there is a transitive subtournament on
`r` vertices. -/
theorem exists_transitive' {V : Type*} [DecidableEq V] (T : V → V → Prop) [DecidableRel T]
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u) (r : ℕ) (hr : 1 ≤ r) (s : Finset V) (hs : 2 ^ (r - 1) ≤ s.card) :
    ∃ f : Fin r → V, Function.Injective f ∧ (∀ i, f i ∈ s) ∧ ∀ i j, i < j → T (f i) (f j) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  exact exists_transitive T htot r s (by simpa using hs)

end FrozenCGMT.Static
