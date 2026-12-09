/-
Paper II: the concrete Gaussian model `(X, g, h)` and the values on arbitrary (compact) index sets.

**Status: proved, no `sorry`.** See the README, section "Paper II".

The finite-`n` results (`Static/Interp`, `Static/RsbGauss`) represent `Z` and `Ψ_Q` as `Ag`, `Bg` for one standard
Gaussian vector `g` (`GaussRep`). The asymptotic results (`thm:mgordon`, `thm:offshell`, `prop:counter`) are stated
for the concrete model of `sec:setting`:
* the noise is one standard Gaussian vector `ω` on `Noise n p k = (n × p) ⊕ ((p × k) ⊕ (n × k))`, read as
  `(√p X, g, h)`, so that `X_ij ~ N(0, 1/p)`;
* `Z(L,R) = tr(LᵀXR)` (`Zc`), `Ψ_Q(L,R) = √(n/p) tr(gᵀRÂ) + tr(hᵀLB̂)` (`PsiC`, with `ÂÂᵀ = Q_L`, `B̂B̂ᵀ = Q_R`);
* `H_t = √t Z + √(1−t) Ψ_Q + f` (`Hc`) and `V_t = min_{R ∈ I_R} max_{L ∈ I_L} H_t` (`mmSet`, read as `inf sup`).

`gaussRep_concrete` is the bridge: on finite index sets the concrete pair `(Z, Ψ_Q)` has the law of `(Ag, Bg)`
for matrices with `GaussRep`, so every finite-`n` theorem transfers to the concrete model.
-/
import FrozenCGMT.Static.RsbGauss
import FrozenCGMT.Static.Cov

open Finset Real MeasureTheory Matrix
open FrozenCGMT.Gauss

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Static

section MinMax

variable {E F : Type*}

/-- `max_{u ∈ S} f(u, v)` (as `sSup`). -/
def supSet (S : Set E) (f : E → F → ℝ) (v : F) : ℝ := sSup ((fun u => f u v) '' S)

/-- `min_{v ∈ S_v} max_{u ∈ S_u} f(u, v)` (as `sInf sSup`). No topology on `E`, `F` is needed for the definition. -/
def mmSet (Su : Set E) (Sv : Set F) (f : E → F → ℝ) : ℝ := sInf (supSet Su f '' Sv)

/-- Adding a constant shifts the min–max value (used for `k > 2` in `prop:counter`). -/
theorem mmSet_add_const {Su : Set E} {Sv : Set F} (hu : Su.Nonempty) (hv : Sv.Nonempty) (f : E → F → ℝ)
    (hb : BddAbove (Set.range fun q : E × F => f q.1 q.2)) (hb' : BddBelow (Set.range fun q : E × F => f q.1 q.2))
    (c : ℝ) : mmSet Su Sv (fun u v => f u v + c) = mmSet Su Sv f + c := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨b, hb⟩ := hb'
  have hcont : ∀ x : ℝ, ContinuousAt (fun y : ℝ => y + c) x := fun x => (continuous_id.add continuous_const).continuousAt
  have hmono : Monotone fun y : ℝ => y + c := fun _ _ h => by simpa using h
  have hbddU : ∀ v, BddAbove ((fun u => f u v) '' Su) := fun v =>
    ⟨B, by rintro _ ⟨u, -, rfl⟩; exact hB ⟨(u, v), rfl⟩⟩
  have hsup : ∀ v, supSet Su (fun u v => f u v + c) v = supSet Su f v + c := fun v => by
    simp only [supSet]
    rw [hmono.map_csSup_of_continuousAt (hcont _) (hu.image _) (hbddU v), Set.image_image]
  have himg : supSet Su (fun u v => f u v + c) '' Sv = (fun y => y + c) '' (supSet Su f '' Sv) := by
    rw [Set.image_image]; exact Set.image_congr fun v _ => hsup v
  have hbddV : BddBelow (supSet Su f '' Sv) := by
    obtain ⟨u0, hu0⟩ := hu
    refine ⟨b, ?_⟩
    rintro _ ⟨v, -, rfl⟩
    exact (hb ⟨(u0, v), rfl⟩).trans (le_csSup (hbddU v) ⟨u0, hu0, rfl⟩)
  simp only [mmSet]
  rw [himg, hmono.map_csInf_of_continuousAt (hcont _) (hv.image _) hbddV]

end MinMax

/-- The noise `ω = (√p X, g, h)`: one standard Gaussian vector on `(n × p) ⊕ ((p × k) ⊕ (n × k))`. -/
abbrev Noise (n p k : ℕ) := (Fin n × Fin p) ⊕ ((Fin p × Fin k) ⊕ (Fin n × Fin k))

/-- `n × k` real matrices. -/
abbrev Mat (n k : ℕ) := Matrix (Fin n) (Fin k) ℝ

variable {n p k : ℕ}

/-- The bilinear process `Z(L,R) = tr(LᵀXR)`, with `X = p^{-1/2}(ω_ij)`. -/
def Zc (L : Mat n k) (R : Mat p k) (ω : Noise n p k → ℝ) : ℝ :=
  (√(p : ℝ))⁻¹ * trace (Lᵀ * Xof (fun e => ω (Sum.inl e)) * R)

/-- The frozen auxiliary process `Ψ_Q(L,R) = √(n/p) tr(gᵀRÂ) + tr(hᵀLB̂)`. -/
def PsiC (Ah Bh : Matrix (Fin k) (Fin k) ℝ) (L : Mat n k) (R : Mat p k) (ω : Noise n p k → ℝ) : ℝ :=
  PsiQ (√((n : ℝ) / p)) Ah Bh L R (fun e => ω (Sum.inr e))

/-- The interpolation `H_t = √t Z + √(1−t) Ψ_Q + f`. -/
def Hc (Ah Bh : Matrix (Fin k) (Fin k) ℝ) (f : Mat n k → Mat p k → ℝ) (t : ℝ) (ω : Noise n p k → ℝ)
    (L : Mat n k) (R : Mat p k) : ℝ :=
  √t * Zc L R ω + √(1 - t) * PsiC Ah Bh L R ω + f L R

/-- `E V_t` on index sets `S_L`, `S_R`: `V₁` is the original value, `V₀` the auxiliary value. -/
def EVc (Ah Bh : Matrix (Fin k) (Fin k) ℝ) (SL : Set (Mat n k)) (SR : Set (Mat p k))
    (f : Mat n k → Mat p k → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, mmSet SL SR (Hc Ah Bh f t ω) ∂(gaussV 1)

/-- The distance `d((L,R),(L',R')) = ‖L − L'‖_F/√n + ‖R − R'‖_F/√p` of `thm:mgordon`. -/
def dLR (L L' : Mat n k) (R R' : Mat p k) : ℝ :=
  √(frob (L - L') (L - L')) / √(n : ℝ) + √(frob (R - R') (R - R')) / √(p : ℝ)

/-- Selecting coordinates preserves products of standard Gaussian laws. -/
theorem mp_sel' {σ τ : Type*} [Fintype σ] [Fintype τ] {e : τ → σ} (he : Function.Injective e) :
    MeasurePreserving (fun (g : σ → ℝ) (t : τ) => g (e t)) (Measure.pi fun _ : σ => ProbabilityTheory.gaussianReal 0 1)
      (Measure.pi fun _ : τ => ProbabilityTheory.gaussianReal 0 1) := by
  refine ⟨measurable_pi_iff.2 fun t => measurable_pi_apply (e t), ?_⟩
  have h0 : ProbabilityTheory.iIndepFun (fun (c : σ) (g : σ → ℝ) => g c)
      (Measure.pi fun _ : σ => ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : σ => ProbabilityTheory.gaussianReal 0 1) (X := fun _ x => x)
      fun _ => aemeasurable_id
  have h1 := h0.precomp he
  have h2 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun t => (measurable_pi_apply (e t)).aemeasurable).1 h1
  refine h2.trans ?_
  congr 1
  funext t
  exact (measurePreserving_eval (fun _ : σ => ProbabilityTheory.gaussianReal 0 1) (e t)).map_eq

/-- **The concrete construction of `A`, `B`.** For finite families of configurations `L_x`, `R_y` there are
`N` and matrices `A`, `B` with `GaussRep` (`p⁻¹`-covariances of `lem:cov`, `ABᵀ = 0`) such that
`g ↦ (Ag, Bg)` has the law of `ω ↦ (Z(L_x,R_y), Ψ_Q(L_x,R_y))_{(x,y)}`. -/
theorem gaussRep_concrete {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
    (hn : 0 < n) (hp : 0 < p) {QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ} (hAh : Ah * Ahᵀ = QL)
    (hBh : Bh * Bhᵀ = QR) (Lc : IL → Mat n k) (Rc : IR → Mat p k) :
    ∃ (N : ℕ) (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ), GaussRep A B (n : ℝ) (p : ℝ) QL QR Lc Rc ∧
      (gaussPi (N + 1)).map (fun g => (A *ᵥ g, B *ᵥ g)) =
        (gaussV 1).map (fun ω : Noise n p k → ℝ =>
          ((fun x : IL × IR => Zc (Lc x.1) (Rc x.2) ω), (fun x : IL × IR => PsiC Ah Bh (Lc x.1) (Rc x.2) ω))) := by
  classical
  have hcard : 0 < Fintype.card (Noise n p k) := Fintype.card_pos_iff.2 ⟨Sum.inl (⟨0, hn⟩, ⟨0, hp⟩)⟩
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = Fintype.card (Noise n p k) := ⟨_, Nat.sub_add_cancel hcard⟩
  let e : Fin (N + 1) ≃ Noise n p k := (finCongr hN).trans (Fintype.equivFin _).symm
  let zc : IL × IR → Noise n p k → ℝ := fun x u => Sum.elim
    (fun ij : Fin n × Fin p => (√(p : ℝ))⁻¹ * (Lc x.1 * (Rc x.2)ᵀ) ij.1 ij.2) (fun _ => 0) u
  let pc : IL × IR → Noise n p k → ℝ := fun x u => Sum.elim (fun _ => 0)
    (fun v => psiCoef (√((n : ℝ) / p)) Ah Bh (Lc x.1) (Rc x.2) v) u
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  -- the linear forms
  have hZ : ∀ x ω, Zc (Lc x.1) (Rc x.2) ω = ∑ u, zc x u * ω u := fun x ω => by
    rw [Fintype.sum_sum_type]
    simp only [zc, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, add_zero, Zc, trace_eq_linform,
      mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hP : ∀ x ω, PsiC Ah Bh (Lc x.1) (Rc x.2) ω = ∑ u, pc x u * ω u := fun x ω => by
    rw [Fintype.sum_sum_type]
    simp only [pc, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, zero_add, PsiC, PsiQ_eq]
  refine ⟨N, Matrix.of fun x j => zc x (e j), Matrix.of fun x j => pc x (e j), ⟨?_, ?_, ?_⟩, ?_⟩
  · ext x y
    simp only [Matrix.mul_apply, transpose_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [e.sum_comp (fun u => zc x u * pc y u), Fintype.sum_sum_type]
    simp [zc, pc]
  · intro x y
    simp only [Matrix.mul_apply, transpose_apply, Matrix.of_apply]
    rw [e.sum_comp (fun u => zc x u * zc y u), Fintype.sum_sum_type, frob_gram_swap, frob_eq_sum_prod]
    simp only [zc, Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero, mul_sum]
    refine sum_congr rfl fun ij _ => ?_
    have : (√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hpr.le]
    rw [← this]; ring
  · intro x y
    simp only [Matrix.mul_apply, transpose_apply, Matrix.of_apply]
    rw [e.sum_comp (fun u => pc x u * pc y u), Fintype.sum_sum_type]
    simp only [pc, Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, zero_add, Fintype.sum_sum_type, psiCoef]
    rw [← hAh, ← hBh, ← frob_mul_right, ← frob_mul_right, frob_eq_sum_prod, frob_eq_sum_prod, mul_sum]
    congr 1
    refine sum_congr rfl fun ij _ => ?_
    have : √((n : ℝ) / p) * √((n : ℝ) / p) = (n : ℝ) / p := Real.mul_self_sqrt (by positivity)
    linear_combination ((Rc x.2 * Ah) ij.1 ij.2 * (Rc y.2 * Ah) ij.1 ij.2) * this
  · have mp := mp_sel' (σ := Fin (N + 1)) (τ := Noise n p k) (e := e.symm) e.symm.injective
    have hfun : (fun g : Fin (N + 1) → ℝ => ((Matrix.of fun x j => zc x (e j)) *ᵥ g,
        (Matrix.of fun x j => pc x (e j)) *ᵥ g)) =
        (fun ω : Noise n p k → ℝ => ((fun x : IL × IR => Zc (Lc x.1) (Rc x.2) ω),
          (fun x : IL × IR => PsiC Ah Bh (Lc x.1) (Rc x.2) ω))) ∘ (fun g u => g (e.symm u)) := by
      funext g
      simp only [Function.comp_apply, hZ, hP]
      refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
      · simp only [mulVec, dotProduct, Matrix.of_apply]
        rw [← e.sum_comp (fun u => zc x u * g (e.symm u))]
        simp
      · simp only [mulVec, dotProduct, Matrix.of_apply]
        rw [← e.sum_comp (fun u => pc x u * g (e.symm u))]
        simp
    have hΦ : Measurable (fun ω : Noise n p k → ℝ => ((fun x : IL × IR => Zc (Lc x.1) (Rc x.2) ω),
        (fun x : IL × IR => PsiC Ah Bh (Lc x.1) (Rc x.2) ω))) := by
      simp only [hZ, hP]
      refine Measurable.prodMk (measurable_pi_iff.2 fun x => ?_) (measurable_pi_iff.2 fun x => ?_) <;>
        exact Finset.measurable_sum _ fun u _ => (measurable_pi_apply u).const_mul _
    rw [hfun, ← Measure.map_map hΦ mp.measurable, mp.map_eq]

/-- **`rem:frozen`**: on the shell the Onsager term is constant: `tr(LSLᵀ) = n tr(SQ)`. -/
theorem onsager_const {ι : Type*} [Fintype ι] {c : ℝ} {Q S : Matrix (Fin k) (Fin k) ℝ} {L : Matrix ι (Fin k) ℝ}
    (hL : OnShell c Q L) : trace (L * S * Lᵀ) = c * trace (S * Q) := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hL, Matrix.smul_mul, trace_smul, smul_eq_mul, trace_mul_comm]

end FrozenCGMT.Static

end
