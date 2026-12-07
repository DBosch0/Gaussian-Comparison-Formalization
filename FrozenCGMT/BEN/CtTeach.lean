/-
**`thm:reg` in continuous time with a linear teacher** (`rem:ridge-noreg`, `sec:convex`).

Labels `y = Xθ + ε`, `θ_j` i.i.d. with law `PR` and `ε_i` i.i.d. with law `PL`, independent of `X`; the gradient flow of
`Σ_i ℓ((Xw)_i − y_i) + Σ_j r(w_j)` from `w(0) = 0`. The Galerkin problems are those of `thm:reg` with the teacher shift
(`sideRregT`, with `R`-row input `θ_j` and no source), and `regFamT_exists` builds them, with their fixed points, at
every `K`. `reg_ct_teach` is `thm:ben-ct` for this flow (`GalFamT.ct`). Ridge regression with a linear teacher
(`rem:ridge-noreg`) is the case `r = λw²/2`.
-/
import FrozenCGMT.BEN.ContinuousT
import FrozenCGMT.BEN.CtInstances
import FrozenCGMT.BEN.SrcConcl
import FrozenCGMT.W2.Reindex

open MeasureTheory RealInnerProductSpace Filter Topology ProbabilityTheory FrozenCGMT.Bridge FrozenCGMT.Gauss
  FrozenCGMT.BENP

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

/-- The `R`-row input `θ ↦ (θ, 0)` (teacher coordinate, no source). -/
def eθ (K : ℕ) (θ : ℝ) : ℝ × EKg K := (θ, 0)

lemma continuous_eθ (K : ℕ) : Continuous (eθ K) := by unfold eθ; fun_prop

lemma norm_eθ (K : ℕ) (θ : ℝ) : ‖eθ K θ‖ = ‖θ‖ := by
  rw [eθ, Prod.norm_def]; simp

lemma int_map_eθ (K : ℕ) {PR : Measure ℝ} (k : ℕ) (h : Integrable (fun θ : ℝ => ‖θ‖ ^ k) PR) :
    Integrable (fun ς : ℝ × EKg K => ‖ς‖ ^ k) (PR.map (eθ K)) := by
  refine (integrable_map_measure (by fun_prop) (continuous_eθ K).measurable.aemeasurable).2 ?_
  refine h.congr (Eventually.of_forall fun θ => ?_)
  simp only [Function.comp, norm_eθ]

/-! ### The ridge regulariser -/

lemma iteratedDeriv_ridge {lam : ℝ} :
    iteratedDeriv 1 (fun w : ℝ => lam * w ^ 2 / 2) = (fun w => lam * w) ∧
    iteratedDeriv 2 (fun w : ℝ => lam * w ^ 2 / 2) = (fun _ => lam) ∧
    iteratedDeriv 3 (fun w : ℝ => lam * w ^ 2 / 2) = (fun _ => 0) ∧
    iteratedDeriv 4 (fun w : ℝ => lam * w ^ 2 / 2) = (fun _ => 0) := by
  have d1 : iteratedDeriv 1 (fun w : ℝ => lam * w ^ 2 / 2) = fun w => lam * w := by
    rw [iteratedDeriv_one]; funext w
    have : HasDerivAt (fun w : ℝ => lam * w ^ 2 / 2) (lam * w) w := by
      have := ((hasDerivAt_pow 2 w).const_mul lam).div_const 2
      convert this using 1; push_cast; ring
    exact this.deriv
  have d2 : iteratedDeriv 2 (fun w : ℝ => lam * w ^ 2 / 2) = fun _ => lam := by
    rw [iteratedDeriv_succ, d1]; funext w
    exact ((hasDerivAt_id w).const_mul lam |>.deriv).trans (mul_one lam)
  have d3 : iteratedDeriv 3 (fun w : ℝ => lam * w ^ 2 / 2) = fun _ => 0 := by
    rw [iteratedDeriv_succ, d2]; funext w; exact deriv_const w lam
  have d4 : iteratedDeriv 4 (fun w : ℝ => lam * w ^ 2 / 2) = fun _ => 0 := by
    rw [iteratedDeriv_succ, d3]; funext w; exact deriv_const w 0
  exact ⟨d1, d2, d3, d4⟩

/-- **The ridge regulariser satisfies `PsiHyp`**: `r = λw²/2` with `A = 1/λ`, `κ = λ`, `B₃ = B₄ = 0`. -/
theorem psiHyp_ridge {lam : ℝ} (hlam : 0 < lam) : PsiHyp (fun w : ℝ => lam * w ^ 2 / 2) (1 / lam) lam 0 0 where
  hc := by fun_prop
  hA := one_div_pos.2 hlam
  lo u := by rw [iteratedDeriv_ridge.2.1, one_div_one_div]
  hi u := by rw [iteratedDeriv_ridge.2.1]
  b3 u := by rw [iteratedDeriv_ridge.2.2.1]; simp
  b4 u := by rw [iteratedDeriv_ridge.2.2.2]; simp

section Inst

variable {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') {T : ℝ} (hT : 0 < T)
  {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄)

/-- **The `R`-rows of `thm:reg` with the teacher shift**, input `θ_j`: objective `f^R(y − θ(c_ρ − c_W))`. -/
noncomputable def sideRT (K : ℕ) : RowSide ℝ (Fin (K + 1) ⊕ Fin (K + 1)) :=
  (sideRregT Hr hT (Nat.succ_pos K) H.hA (Kg := K + 1)).reindex (eθ K) (continuous_eθ K)

lemma sideRT_g (K : ℕ) (θ : ℝ) (y : EKg K) :
    (sideRT H hT Hr K).g θ y = (sideRreg Hr T H.hA hT (Kg := K + 1)).g () (y - θ • cL T) := by
  rw [sideRT, RowSide.reindex_g, cL_eq hT (Nat.succ_pos K)]
  simp [sideRregT, RowSide.affine_g, eθ]

variable {α : ℝ} (hα : 0 < α) {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n) (hNM : ∀ n, (N n : ℝ) = α * M n)
  (PL PR : Measure ℝ) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
  (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL) (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL)
  (hθ2 : Integrable (fun θ : ℝ => θ ^ 2) PR) (hθ4 : Integrable (fun θ : ℝ => θ ^ 4) PR)

include hα hN hNM h2 hm4 hθ2 hθ4 in
/-- **The Galerkin problems of `thm:reg` with the teacher shift at all `K`, with their fixed points.** -/
theorem regFamT_exists :
    ∃ D : GalFamT ψ (iteratedDeriv 1 r) T α PL PR N M, (∀ K, D.FL K = sideL H hT Hr.inv_pos (Kg := K + 1)) ∧
      ∀ K, D.FR K = sideRT H hT Hr K := by
  let Q : ℕ → ∀ n, Est.Consts (Fin (N n)) (Fin (M n)) := fun K n =>
    mkQ (c₃ := max (c3L T B₃' (Kg := K + 1)) (c3R (Kg := K + 1) T B₃))
      (c₄ := max (c4L T B₄' (Kg := K + 1)) (c4R (Kg := K + 1) T B₄))
      (lt_min Hr.inv_pos (one_div_pos.2 H.hA))
      (le_max_of_le_left (H.c3L_nonneg hT.le (Kg := K + 1)))
      (le_max_of_le_left (H.c4L_nonneg hT.le (Kg := K + 1))) hα (hN n) (hNM n)
  have hR2 : ∀ K, Integrable (fun ς : ℝ × EKg K => ‖ς‖ ^ 2) (PR.map (eθ K)) := fun K =>
    int_map_eθ K 2 (hθ2.congr (Eventually.of_forall fun θ => by simp [Real.norm_eq_abs, sq_abs]))
  have hR4 : ∀ K, Integrable (fun ς : ℝ × EKg K => ‖ς‖ ^ 4) (PR.map (eθ K)) := fun K =>
    int_map_eθ K 4 (norm4 hθ4)
  have HP : ∀ K, PopHyp (Q K 0) (sideL H hT Hr.inv_pos (Kg := K + 1)) (sideRT H hT Hr K) PL PR := fun K => by
    have P := reg_teach_popHyp Hr hT (Nat.succ_pos K) H (Q K 0) rfl (le_max_left _ _) (le_max_left _ _)
      (le_max_right _ _) (le_max_right _ _) (mkQ_ok _ _ _ _ _ _) PL h2 (PR.map (eθ K)) (hR2 K)
    exact { regL := P.regL
            regR := P.regR.affine _ _ _ (continuous_eθ K) continuous_const continuous_const
            hμL := P.hμL
            hμR := P.hμR
            hJ := P.hJ
            probL := inferInstance
            probR := inferInstance
            hgL := P.hgL
            hgR := reindex_int (continuous_eθ K) 2 P.hgR
            hQ := P.hQ }
  have hS := fun K => popSol_exists (HP K)
  let S := fun K => (hS K).some
  exact ⟨{ Q := Q
           same := fun K n => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
           hα := fun K => rfl
           FL := fun K => sideL H hT Hr.inv_pos
           FR := fun K => sideRT H hT Hr K
           gR := fun K => (sideRreg Hr T H.hA hT (Kg := K + 1)).g ()
           H := HP
           S := S
           hgL := fun K => rfl
           hgR := fun K => rpair_reg (Hr.cont 1 (by norm_num)) hT
           hsh := fun K θ y => sideRT_g H hT Hr K θ y
           h4L := fun K => hg4L H hT Hr.inv_pos PL hm4
           h4R := fun K => reindex_int (continuous_eθ K) 4
             (hg4RregT Hr H hT (Nat.succ_pos K) (PR.map (eθ K)) (hR4 K)) }, fun K => rfl, fun K => rfl⟩

end Inst

section Thm

variable {ψ lp : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u)
  {T : ℝ} (hT : 0 < T) {α : ℝ} {N M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
  {PL PR : Measure ℝ} [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
  (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL) (hθ4 : Integrable (fun θ : ℝ => θ ^ 4) PR)

include hM hm4 hθ4

/-- **`thm:reg` in continuous time with a linear teacher** (`thm:ben-ct`, `rem:ridge-noreg`): the gradient flow of
`Σ_i ℓ((Xw)_i − ε_i − (Xθ)_i) + Σ_j r(w_j)` from `0`, with `μ = min(m_r, 1/A)`. -/
theorem reg_ct_teach {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄)
    (D : GalFamT ψ (iteratedDeriv 1 r) T α PL PR N M)
    (γ : ∀ n, Ωt (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm (prC ω)) lp (iteratedDeriv 1 r) (labT ω) (γ n ω)) :
    CtConclT hT (fun n => Pt (Fin (N n)) (Fin (M n)) PL PR) D.νL D.νR
      (fun n ω => trW hT (IsGF.cont (labT ω) (hγ n ω)))
      (fun n ω => trW hT ((dualV_contDiff (X := Xm (prC ω)) (labT ω) (H.lp_contDiff hlp)).continuous.comp
        (IsGF.cont (labT ω) (hγ n ω)))) (fun n ω j => γ n ω T j) :=
  D.ct hM hT H hlp (μ := min (1 / Ar) (1 / A)) (L := max Mr κ') (lt_min Hr.inv_pos (one_div_pos.2 H.hA))
    (lt_max_of_lt_left Hr.κ_pos) (H.ml.weaken (min_le_right _ _) (le_max_right _ _))
    (Hr.ml.weaken (min_le_left _ _) (le_max_left _ _)) (Hr.cd1.of_le (by norm_num)) (norm4 hm4) (norm4 hθ4) γ hγ

/-- **Ridge regression with a linear teacher** (`rem:ridge-noreg`): the gradient flow of
`Σ_i ℓ((Xw)_i − ε_i − (Xθ)_i) + λ|w|²/2` from `0` (the case `r = λw²/2`, `μ = min(λ, 1/A)`). -/
theorem ridge_ct_teach {lam : ℝ} (hlam : 0 < lam)
    (D : GalFamT ψ (iteratedDeriv 1 fun w => lam * w ^ 2 / 2) T α PL PR N M)
    (γ : ∀ n, Ωt (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm (prC ω)) lp (iteratedDeriv 1 fun w => lam * w ^ 2 / 2) (labT ω) (γ n ω)) :
    CtConclT hT (fun n => Pt (Fin (N n)) (Fin (M n)) PL PR) D.νL D.νR
      (fun n ω => trW hT (IsGF.cont (labT ω) (hγ n ω)))
      (fun n ω => trW hT ((dualV_contDiff (X := Xm (prC ω)) (labT ω) (H.lp_contDiff hlp)).continuous.comp
        (IsGF.cont (labT ω) (hγ n ω)))) (fun n ω j => γ n ω T j) :=
  reg_ct_teach H hlp hT hM hm4 hθ4 (psiHyp_ridge hlam) D γ hγ

end Thm

end FrozenCGMT.BENRow
