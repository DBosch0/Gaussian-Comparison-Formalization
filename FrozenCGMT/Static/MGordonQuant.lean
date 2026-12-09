/-
Paper II, `thm:mgordon`, Step 5: the quantitative final display `mgordon_quant` and `thm_mgordon`.

**Status: proved** (with `fact:sync` as the hypothesis `hsync`). See the README, section "Paper II".

The pieces, in the order of the proof (`sec:mgordon-proof`):
* Step 2 (perturbation): `exists_pert` builds, for slots `θ < T`, independent Gaussian processes `Y_θ` on the
  outer net with covariances `Kslot`, the normalised kernels `C_θ(Γ_R)/C_θ(Q_R)` of an enumeration `thetaEnum` of
  the monomials `covMono` used by `mgordon_step4`. `Yu_mat`, `Yu_lip`: `Y_u` is linear with row norms `≤ 2`.
* Step 3 (GG identities): `fluct_Fpert` (Gaussian concentration of the perturbed free energy, `v = a + 2τ`),
  `gg_fixed`, `gg_avg` (`lem:gg` averaged over `(t, u)`), `gg_slot` (the form of the hypothesis of
  `mgordon_step4`).
* Step 5 on the nets: `chain_u` (`thm:rsb` with `m = 1` for the perturbed landscape, the skew term bounded by
  `tr Q_L · ‖skew Γ_R‖_F`, the perturbation by a Gaussian maximum), `chain_avg` (averaged over `u ∼ U[1,2]^ℕ`).
* Nets for general `k`: `integrable_mmSet_shell`, `EVc_net_le`, `EVc_net_eq` (as in `thm_rsb_k1_compact`, with
  `f` bounded from its modulus, `f_bdd_net`, instead of continuous).
* Assembly: `quant_j` (one size), `mgordon_quant`, `thm_mgordon`.
-/
import FrozenCGMT.Static.Crossing

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Gauss

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

namespace FrozenCGMT.Static

section Block
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A PSD kernel factors as `FᵀF`. -/
lemma psd_factor {K : Matrix S S ℝ} (hK : K.PosSemidef) : ∃ F : Matrix S S ℝ, K = Fᵀ * F := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.nonneg
  exact ⟨B, by rw [hB, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]⟩

/-- Entries of a PSD kernel with unit diagonal are bounded by `1` (Cauchy–Schwarz). -/
lemma psd_entry_le {K : Matrix S S ℝ} (hK : K.PosSemidef) (R R' : S) :
    |K R R'| ≤ √(K R R) * √(K R' R') := by
  obtain ⟨F, rfl⟩ := psd_factor hK
  simp only [Matrix.mul_apply, transpose_apply]
  rw [← Real.sqrt_mul (sum_nonneg fun i _ => mul_self_nonneg _), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by
    have := sum_mul_sq_le_sq_mul_sq univ (fun i => F i R) (fun i => F i R')
    simpa [sq] using this)

variable {T : ℕ}

/-- The block perturbation matrices: slot `θ` uses its own block of columns. -/
def blockB (F : Fin T → Matrix S S ℝ) (θ : Fin T) :
    Matrix S (Fin (Fintype.card (Fin T × S) + 1)) ℝ := fun R c =>
  if h : (c : ℕ) < Fintype.card (Fin T × S) then
    (if ((Fintype.equivFin (Fin T × S)).symm ⟨c, h⟩).1 = θ then
      F θ ((Fintype.equivFin (Fin T × S)).symm ⟨c, h⟩).2 R else 0)
  else 0

lemma blockB_mul (F : Fin T → Matrix S S ℝ) (θ θ' : Fin T) :
    blockB F θ * (blockB F θ')ᵀ = if θ = θ' then (F θ)ᵀ * F θ else 0 := by
  ext R R''
  simp only [Matrix.mul_apply, transpose_apply]
  rw [Fin.sum_univ_castSucc]
  have hlast : blockB F θ R (Fin.last _) * blockB F θ' R'' (Fin.last _) = 0 := by
    simp [blockB]
  rw [hlast, add_zero]
  have hcs : ∀ c : Fin (Fintype.card (Fin T × S)), blockB F θ R (Fin.castSucc c) * blockB F θ' R'' (Fin.castSucc c) =
      (fun z : Fin T × S => (if z.1 = θ then F θ z.2 R else 0) * (if z.1 = θ' then F θ' z.2 R'' else 0))
        ((Fintype.equivFin (Fin T × S)).symm c) := fun c => by
    simp only [blockB, Fin.val_castSucc, c.isLt, dite_true]
  simp_rw [hcs]
  rw [Equiv.sum_comp (Fintype.equivFin (Fin T × S)).symm
    (fun z : Fin T × S => (if z.1 = θ then F θ z.2 R else 0) * (if z.1 = θ' then F θ' z.2 R'' else 0)),
    Fintype.sum_prod_type]
  split_ifs with hθ
  · subst hθ
    rw [Finset.sum_eq_single θ (fun b _ hb => by simp [hb]) (by simp)]
    simp [Matrix.mul_apply, transpose_apply]
  · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases ha : a = θ
    · subst ha; simp [hθ]
    · simp [ha]

/-- A family of PSD kernels with `|K| ≤ 1` and constant diagonal is realised by independent blocks. -/
theorem exists_pertCov (K : Fin T → S → S → ℝ) (hpsd : ∀ θ, (Matrix.of (K θ)).PosSemidef)
    (hb : ∀ θ R R', |K θ R R'| ≤ 1) (hd : ∀ θ, ∃ c, ∀ R, K θ R R = c) :
    ∃ (N : ℕ) (Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ), PertCov Bθ K := by
  choose F hF using fun θ => psd_factor (hpsd θ)
  refine ⟨_, blockB F, ⟨fun θ θ' h => by rw [blockB_mul]; simp [h], fun θ => by
    rw [blockB_mul]; simp [← hF θ], hb, hd⟩⟩

end Block


section Slots

/-- The countable index set of the monomial covariances `(q, r, λ, n)`. -/
abbrev ThetaIdx (k : ℕ) := Σ qr : ℕ × ℕ, (Fin qr.2 → Fin k → ℚ) × (Fin qr.2 → ℕ)

instance (k : ℕ) : Nonempty (ThetaIdx k) := ⟨⟨(0, 0), (fun i => i.elim0, fun i => i.elim0)⟩⟩

/-- An enumeration of `ThetaIdx k` (every index occurs). -/
def thetaEnum (k : ℕ) : ℕ → ThetaIdx k := (exists_surjective_nat (ThetaIdx k)).choose

lemma thetaEnum_surj (k : ℕ) : Function.Surjective (thetaEnum k) := (exists_surjective_nat (ThetaIdx k)).choose_spec

/-- The covariance function of the index `θ`. -/
def covθ {k : ℕ} (θ : ThetaIdx k) (Γ : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  covMono θ.1.1 (fun i a => (θ.2.1 i a : ℝ)) θ.2.2 Γ

/-- The normalised kernel of slot `i`, on configurations `Rc` (zero if its diagonal vanishes). -/
def Kslot {k p : ℕ} {S : Type*} (QR : Matrix (Fin k) (Fin k) ℝ) (Rc : S → Mat p k) (i : ℕ) (R R' : S) : ℝ :=
  if 0 < covθ (thetaEnum k i) QR then covθ (thetaEnum k i) (cg (p : ℝ) (Rc R) (Rc R')) / covθ (thetaEnum k i) QR
  else 0

variable {k p : ℕ} {S : Type*} [Fintype S] [DecidableEq S] {QR : Matrix (Fin k) (Fin k) ℝ}

lemma Kslot_psd (Rc : S → Mat p k) (i : ℕ) : (Matrix.of (Kslot QR Rc i)).PosSemidef := by
  unfold Kslot
  split_ifs with h
  · have h1 := covMono_psd Rc (thetaEnum k i).1.1 (thetaEnum k i).1.2 (fun j a => ((thetaEnum k i).2.1 j a : ℝ))
      (thetaEnum k i).2.2
    have h2 := h1.smul (inv_nonneg.2 h.le)
    convert h2 using 1
    ext x y; simp [covθ, div_eq_inv_mul]
  · exact (PosSemidef.zero : (0 : Matrix S S ℝ).PosSemidef)

lemma Kslot_diag (hp : 0 < p) {Rc : S → Mat p k} (hR : ∀ x, OnShell (p : ℝ) QR (Rc x)) (i : ℕ) :
    ∃ c, ∀ R, Kslot QR Rc i R R = c := by
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨if 0 < covθ (thetaEnum k i) QR then 1 else 0, fun R => ?_⟩
  unfold Kslot
  rw [cg_self_of_shell hpr (hR R)]
  split_ifs with h
  · exact div_self h.ne'
  · rfl

lemma Kslot_bdd (hp : 0 < p) {Rc : S → Mat p k} (hR : ∀ x, OnShell (p : ℝ) QR (Rc x)) (i : ℕ) (R R' : S) :
    |Kslot QR Rc i R R'| ≤ 1 := by
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h := psd_entry_le (Kslot_psd (QR := QR) Rc i) R R'
  obtain ⟨c, hc⟩ := Kslot_diag hp hR i
  simp only [of_apply, hc] at h
  refine h.trans ?_
  have : c = 1 ∨ c = 0 := by
    have := hc R; unfold Kslot at this; rw [cg_self_of_shell hpr (hR R)] at this
    split_ifs at this with h'
    · left; rw [← this, div_self h'.ne']
    · right; exact this.symm
  rcases this with rfl | rfl <;> simp

/-- The perturbation for `T` slots on configurations on the shell `𝕊_R(Q_R)`. -/
theorem exists_pert (hp : 0 < p) {Rc : S → Mat p k} (hR : ∀ x, OnShell (p : ℝ) QR (Rc x)) (T : ℕ) :
    ∃ (N : ℕ) (Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ), PertCov Bθ (fun i => Kslot QR Rc i) :=
  exists_pertCov _ (fun i => Kslot_psd Rc i) (fun i => Kslot_bdd hp hR i) (fun i => Kslot_diag hp hR i)

end Slots


section Fluct

/-- Log-sum-exp is `1`-Lipschitz in the sup norm. -/
lemma lse_sub_le {S : Type*} [Fintype S] [Nonempty S] (a b : S → ℝ) {D : ℝ} (h : ∀ R, |a R - b R| ≤ D) :
    |log (∑ R, exp (a R)) - log (∑ R, exp (b R))| ≤ D := by
  have hpos : ∀ c : S → ℝ, 0 < ∑ R, exp (c R) := fun c => sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have key : ∀ a b : S → ℝ, (∀ R, a R ≤ b R + D) → log (∑ R, exp (a R)) ≤ log (∑ R, exp (b R)) + D :=
    fun a b hab => by
      have : ∑ R, exp (a R) ≤ exp D * ∑ R, exp (b R) := by
        rw [mul_sum]; exact sum_le_sum fun R _ => by rw [← exp_add]; exact exp_le_exp.2 (by linarith [hab R])
      calc log (∑ R, exp (a R)) ≤ log (exp D * ∑ R, exp (b R)) := log_le_log (hpos a) this
        _ = _ := by rw [log_mul (exp_pos _).ne' (hpos b).ne', log_exp]; ring
  rw [abs_le]; constructor
  · linarith [key b a fun R => by linarith [(abs_le.1 (h R)).1]]
  · linarith [key a b fun R => by linarith [(abs_le.1 (h R)).2]]

/-- Euclidean distance on `Fin D → ℝ`. -/
def edist2 {D : ℕ} (g g' : Fin D → ℝ) : ℝ := √(∑ i, (g i - g' i) ^ 2)

lemma abs_dot_le_edist {D : ℕ} (c g g' : Fin D → ℝ) :
    |∑ i, c i * g i - ∑ i, c i * g' i| ≤ √(∑ i, c i ^ 2) * edist2 g g' := by
  rw [← sum_sub_distrib, edist2, ← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have := sum_mul_sq_le_sq_mul_sq univ c (fun i => g i - g' i)
  simpa [mul_sub] using this

lemma edist2_le {D : ℕ} (g g' : Fin D → ℝ) : edist2 g g' ≤ D * ‖g - g'‖ := by
  rw [edist2]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∀ i, (g i - g' i) ^ 2 ≤ ‖g - g'‖ ^ 2 := fun i => by
    have := norm_le_pi_norm (g - g') i
    rw [Real.norm_eq_abs, Pi.sub_apply] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  calc ∑ i, (g i - g' i) ^ 2 ≤ ∑ _i : Fin D, ‖g - g'‖ ^ 2 := sum_le_sum fun i _ => h i
    _ = D * ‖g - g'‖ ^ 2 := by simp
    _ ≤ (D * ‖g - g'‖) ^ 2 := by
        have hD : (D : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) D
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hD (sq_nonneg _)

lemma geom_quarter (T : ℕ) : ∑ θ : Fin T, ((2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1)) ^ 2 ≤ 1 / 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((2 : ℝ)⁻¹ ^ (i + 1)) ^ 2)]
  have e : ∀ i, ((2 : ℝ)⁻¹ ^ (i + 1)) ^ 2 = (1 / 4) * (1 / 4 : ℝ) ^ i := fun i => by
    rw [← pow_mul, mul_comm, pow_mul, pow_succ]; norm_num; ring
  simp_rw [e]
  rw [← mul_sum]
  have := geom_sum_Ico_le_of_lt_one (x := (1 / 4 : ℝ)) (m := 0) (n := T) (by norm_num) (by norm_num)
  rw [Finset.range_eq_Ico]
  calc 1 / 4 * ∑ i ∈ Ico 0 T, (1 / 4 : ℝ) ^ i ≤ 1 / 4 * ((1 / 4) ^ 0 / (1 - 1 / 4)) :=
        mul_le_mul_of_nonneg_left this (by norm_num)
    _ = 1 / 3 := by norm_num

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {N T : ℕ}

/-- The perturbation is a linear form `A_u y` with row norms at most `2` for `|u| ≤ 3`. -/
lemma Yu_mat {Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ} {K : Fin T → S → S → ℝ} (hB : PertCov Bθ K)
    {u : Fin T → ℝ} (hu : ∀ θ, |u θ| ≤ 3) :
    ∃ Au : Matrix S (Fin (N + 1)) ℝ, (∀ y R, Yu Bθ u y R = ∑ i, Au R i * y i) ∧ ∀ R, (Au * Auᵀ) R R ≤ 2 ^ 2 := by
  set c : Fin T → ℝ := fun θ => (2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) * u θ
  set Au : Matrix S (Fin (N + 1)) ℝ := ∑ θ, c θ • Bθ θ
  refine ⟨Au, fun y R => ?_, fun R => ?_⟩
  · simp only [Yu, Au, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct, sum_mul, mul_sum]
    rw [Finset.sum_comm]; exact sum_congr rfl fun θ _ => sum_congr rfl fun i _ => by simp only [c]; ring
  have h2 : Au * Auᵀ = ∑ θ, c θ ^ 2 • Matrix.of (K θ) := by
    simp only [Au, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul]
    refine sum_congr rfl fun θ _ => ?_
    rw [Finset.sum_eq_single θ (fun θ' _ h => by rw [hB.indep θ' θ h]; simp) (by simp), hB.cov θ, smul_smul, sq]
  rw [h2]; simp only [Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
  have hg := geom_quarter T
  calc ∑ θ, c θ ^ 2 * K θ R R ≤ ∑ θ : Fin T, ((2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1)) ^ 2 * 9 := sum_le_sum fun θ _ => by
        have h1 : c θ ^ 2 ≤ ((2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1)) ^ 2 * 9 := by
          simp only [c, mul_pow]
          have : u θ ^ 2 ≤ 9 := by nlinarith [abs_le.1 (hu θ), sq_abs (u θ)]
          exact mul_le_mul_of_nonneg_left this (by positivity)
        have h3 : K θ R R ≤ 1 := (le_abs_self _).trans (hB.bdd θ R R)
        have h4 : 0 ≤ c θ ^ 2 := sq_nonneg _
        nlinarith [abs_nonneg (K θ R R), neg_abs_le (K θ R R)]
    _ = 9 * ∑ θ : Fin T, ((2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1)) ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ 2 ^ 2 := by linarith

/-- The perturbation is `2`-Lipschitz in the Gaussian vector for `|u| ≤ 3`. -/
lemma Yu_lip {Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ} {K : Fin T → S → S → ℝ} (hB : PertCov Bθ K)
    {u : Fin T → ℝ} (hu : ∀ θ, |u θ| ≤ 3) (y y' : Fin (N + 1) → ℝ) (R : S) :
    |Yu Bθ u y R - Yu Bθ u y' R| ≤ 2 * edist2 y y' := by
  obtain ⟨Au, hY, hAA⟩ := Yu_mat hB hu
  rw [hY, hY]
  refine (abs_dot_le_edist _ y y').trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h1 : ∑ i, Au R i ^ 2 = (Au * Auᵀ) R R := by simp [Matrix.mul_apply, sq]
  rw [h1]
  exact Real.sqrt_le_iff.2 ⟨by norm_num, hAA R⟩

lemma edist2_comm {D : ℕ} (g g' : Fin D → ℝ) : edist2 g g' = edist2 g' g := by
  unfold edist2; congr 1; exact sum_congr rfl fun i _ => by ring

lemma lip_edist_props {D : ℕ} {f : (Fin D → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x x', |f x - f x'| ≤ L * edist2 x x') :
    Continuous f ∧ Integrable f (gaussPi D) ∧ ∀ x, |f x| ≤ |f 0| + L * D * ‖x‖ := by
  have h' : ∀ x x', |f x - f x'| ≤ L * D * ‖x - x'‖ := fun x x' =>
    (h x x').trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (edist2_le x x') hL)
  have hc : Continuous f := by
    have : LipschitzWith (L * D).toNNReal f := LipschitzWith.of_dist_le_mul fun x x' => by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]; exact h' x x'
    exact this.continuous
  have hb : ∀ x, |f x| ≤ |f 0| + L * D * ‖x‖ := fun x => by
    have := h' x 0; rw [sub_zero] at this
    linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]
  refine ⟨hc, ?_, hb⟩
  refine Integrable.mono' ((integrable_const |f 0|).add
    (((integrable_one_add_norm_pow D 1).sub (integrable_const 1)).const_mul (L * D)))
    hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]; refine (hb x).trans (le_of_eq ?_); simp

/-- **`thm:mgordon`, Step 3 (iii)**: if `H` is `a`-Lipschitz (Euclidean) in the disorder, the perturbed outer
free energy fluctuates by at most `a + 2τ` for `|u| ≤ 3`. -/
theorem fluct_Fpert {M : ℕ} {Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ} {K : Fin T → S → S → ℝ} (hB : PertCov Bθ K)
    {H : (Fin (M + 1) → ℝ) → S → ℝ} {a : ℝ} (ha : 0 ≤ a) (hH : ∀ g g' R, |H g R - H g' R| ≤ a * edist2 g g')
    {τ : ℝ} (hτ : 0 ≤ τ) {u : Fin T → ℝ} (hu : ∀ θ, |u θ| ≤ 3) :
    ∫ z, |Fpert Bθ τ (H z.1) u z.2 - ∫ z', Fpert Bθ τ (H z'.1) u z'.2 ∂((gaussPi (M + 1)).prod (gaussPi (N + 1)))|
      ∂((gaussPi (M + 1)).prod (gaussPi (N + 1))) ≤ a + 2 * τ := by
  set P := gaussPi (M + 1)
  set γ' := gaussPi (N + 1)
  set F : (Fin (M + 1) → ℝ) → (Fin (N + 1) → ℝ) → ℝ := fun g y => Fpert Bθ τ (H g) u y
  have hFg : ∀ g g' y, |F g y - F g' y| ≤ a * edist2 g g' := fun g g' y =>
    lse_sub_le _ _ fun R => by
      have := hH g g' R; rw [show H g R + τ * Yu Bθ u y R - (H g' R + τ * Yu Bθ u y R) = H g R - H g' R by ring]
      exact this
  have hFy : ∀ g y y', |F g y - F g y'| ≤ 2 * τ * edist2 y y' := fun g y y' =>
    lse_sub_le _ _ fun R => by
      rw [show H g R + τ * Yu Bθ u y R - (H g R + τ * Yu Bθ u y' R) = τ * (Yu Bθ u y R - Yu Bθ u y' R) by ring,
        abs_mul, abs_of_nonneg hτ]
      exact (mul_le_mul_of_nonneg_left (Yu_lip hB hu y y' R) hτ).trans_eq (by ring)
  -- joint continuity and integrability
  set L := a * (M + 1 : ℕ) + 2 * τ * (N + 1 : ℕ)
  have hFz : ∀ z z' : (Fin (M + 1) → ℝ) × (Fin (N + 1) → ℝ), |F z.1 z.2 - F z'.1 z'.2| ≤ L * ‖z - z'‖ := by
    intro z z'
    have h1 := (hFg z.1 z'.1 z.2).trans (mul_le_mul_of_nonneg_left (edist2_le z.1 z'.1) ha)
    have h2 := (hFy z'.1 z.2 z'.2).trans (mul_le_mul_of_nonneg_left (edist2_le z.2 z'.2) (by positivity))
    have n1 : ‖z.1 - z'.1‖ ≤ ‖z - z'‖ := by rw [← Prod.fst_sub]; exact norm_fst_le _
    have n2 : ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := by rw [← Prod.snd_sub]; exact norm_snd_le _
    have : |F z.1 z.2 - F z'.1 z'.2| ≤ |F z.1 z.2 - F z'.1 z.2| + |F z'.1 z.2 - F z'.1 z'.2| := abs_sub_le _ _ _
    simp only [L]
    nlinarith [mul_le_mul_of_nonneg_left n1 (by positivity : (0 : ℝ) ≤ a * (M + 1 : ℕ)),
      mul_le_mul_of_nonneg_left n2 (by positivity : (0 : ℝ) ≤ 2 * τ * (N + 1 : ℕ))]
  have hL : 0 ≤ L := by positivity
  have hFc : Continuous fun z : (Fin (M + 1) → ℝ) × (Fin (N + 1) → ℝ) => F z.1 z.2 := by
    have : LipschitzWith L.toNNReal (fun z : (Fin (M + 1) → ℝ) × (Fin (N + 1) → ℝ) => F z.1 z.2) :=
      LipschitzWith.of_dist_le_mul fun z z' => by
        rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hFz z z'
    exact this.continuous
  have hnP : Integrable (fun g : Fin (M + 1) → ℝ => ‖g‖) P :=
    ((integrable_one_add_norm_pow (M + 1) 1).sub (integrable_const 1)).congr
      (Filter.Eventually.of_forall fun g => by simp)
  have hnγ : Integrable (fun y : Fin (N + 1) → ℝ => ‖y‖) γ' :=
    ((integrable_one_add_norm_pow (N + 1) 1).sub (integrable_const 1)).congr
      (Filter.Eventually.of_forall fun g => by simp)
  have hFi : Integrable (fun z : (Fin (M + 1) → ℝ) × (Fin (N + 1) → ℝ) => F z.1 z.2) (P.prod γ') := by
    refine Integrable.mono' ((integrable_const |F 0 0|).add (((hnP.comp_fst γ').add (hnγ.comp_snd P)).const_mul L))
      hFc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    have h1 := hFz z 0
    have h2 : ‖z - 0‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      rw [sub_zero, Prod.norm_def]; exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])
    have h3 := abs_sub_abs_le_abs_sub (F z.1 z.2) (F 0 0)
    simp only [Prod.fst_zero, Prod.snd_zero] at h1
    show |F z.1 z.2| ≤ |F 0 0| + L * (‖z.1‖ + ‖z.2‖)
    nlinarith [mul_le_mul_of_nonneg_left h2 hL]
  set c := ∫ z, F z.1 z.2 ∂(P.prod γ')
  set G : (Fin (M + 1) → ℝ) → ℝ := fun g => ∫ y, F g y ∂γ'
  have hFyi : ∀ g, Integrable (F g) γ' := fun g =>
    (lip_edist_props (by positivity) (fun y y' => hFy g y y')).2.1
  have hG : ∀ g g', |G g - G g'| ≤ a * edist2 g g' := fun g g' => by
    simp only [G]
    rw [← integral_sub (hFyi g) (hFyi g')]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ y, |F g y - F g' y| ∂γ' ≤ ∫ _y, a * edist2 g g' ∂γ' :=
          integral_mono (hFyi g |>.sub (hFyi g')).abs (integrable_const _) fun y => hFg g g' y
      _ = a * edist2 g g' := by simp
  have hc : c = ∫ g, G g ∂P := integral_prod _ hFi
  have hFc' : Integrable (fun z : (Fin (M + 1) → ℝ) × (Fin (N + 1) → ℝ) => |F z.1 z.2 - c|) (P.prod γ') :=
    (hFi.sub (integrable_const c)).abs
  have h1 : ∫ z, |F z.1 z.2 - c| ∂(P.prod γ') = ∫ g, ∫ y, |F g y - c| ∂γ' ∂P := integral_prod _ hFc'
  have hGi := (lip_edist_props ha hG).2.1
  have h2 : ∀ g, ∫ y, |F g y - c| ∂γ' ≤ 2 * τ + |G g - c| := fun g => by
    have hf := fluct_le_euclid_lip (F := F g) (K := 2 * τ) (by positivity) (fun y y' => hFy g y y')
    calc ∫ y, |F g y - c| ∂γ' ≤ ∫ y, (|F g y - G g| + |G g - c|) ∂γ' :=
          integral_mono ((hFyi g).sub (integrable_const c)).abs
            (((hFyi g).sub (integrable_const _)).abs.add (integrable_const _)) fun y => abs_sub_le _ _ _
      _ = ∫ y, |F g y - G g| ∂γ' + |G g - c| := by
          have hi : Integrable (fun y => |F g y - G g|) γ' := ((hFyi g).sub (integrable_const (G g))).abs
          rw [integral_add hi (integrable_const _)]; simp
      _ ≤ 2 * τ + |G g - c| := by linarith
  have h3 : ∫ g, |G g - c| ∂P ≤ a := by
    rw [hc]; exact fluct_le_euclid_lip ha (fun g g' => hG g g')
  show ∫ z, |F z.1 z.2 - c| ∂(P.prod γ') ≤ a + 2 * τ
  rw [h1]
  calc ∫ g, ∫ y, |F g y - c| ∂γ' ∂P ≤ ∫ g, (2 * τ + |G g - c|) ∂P :=
        integral_mono hFc'.integral_prod_left ((integrable_const _).add (hGi.sub (integrable_const c)).abs) h2
    _ = 2 * τ + ∫ g, |G g - c| ∂P := by
        have hi : Integrable (fun g => |G g - c|) P := (hGi.sub (integrable_const c)).abs
        rw [integral_add (integrable_const _) hi]; simp
    _ ≤ a + 2 * τ := by linarith

end Fluct


section Match

variable {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL] [Nonempty IR]

lemma lz_add_R (β : ℝ) (H : IL × IR → ℝ) (c : IR → ℝ) (R : IR) :
    lz β (fun x => H x + c x.2) R = lz β H R + β * c R := by
  simp only [lz]
  have : ∀ L : IL, exp (β * (H (L, R) + c R)) = exp (β * c R) * exp (β * H (L, R)) := fun L => by
    rw [← exp_add]; ring_nf
  simp_rw [this]
  rw [← mul_sum, log_mul (exp_pos _).ne' (zsum_pos β H R).ne', log_exp]; ring

variable {N T : ℕ}

/-- The outer weight of the perturbed landscape is the perturbed Gibbs measure of `lem:gg` (`m = 1`). -/
lemma pw_pert {β : ℝ} (hβ : β ≠ 0) (H : IL × IR → ℝ) (Bθ : Fin T → Matrix IR (Fin (N + 1)) ℝ) (τ : ℝ)
    (u : Fin T → ℝ) (y : Fin (N + 1) → ℝ) (R : IR) :
    pw β 1 (fun x => H x + -(τ / β) * Yu Bθ u y x.2) R = gibbsU Bθ τ (fun R => -lz β H R) u y R := by
  have hl : ∀ R, -1 * lz β (fun x => H x + -(τ / β) * Yu Bθ u y x.2) R = -lz β H R + τ * Yu Bθ u y R := fun R => by
    rw [lz_add_R β H (fun R => -(τ / β) * Yu Bθ u y R)]; field_simp; ring
  simp only [pw, lo, gibbsU, Fpert, hl]

lemma Ht_add_R (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (f : IL × IR → ℝ) (c : IR → ℝ) (t : ℝ)
    (g : Fin (N + 1) → ℝ) : Ht A B (fun x => f x + c x.2) t g = fun x => Ht A B f t g x + c x.2 := by
  funext x; simp only [Ht, Pi.add_apply, Pi.smul_apply]; ring

/-- `H_t` is Lipschitz in the disorder, with the row norm `√((AAᵀ)ₓₓ + (BBᵀ)ₓₓ)` (`ABᵀ = 0`). -/
lemma Ht_lip {A B : Matrix (IL × IR) (Fin (N + 1)) ℝ} (hAB : A * Bᵀ = 0) (f : IL × IR → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (g g' : Fin (N + 1) → ℝ) (x : IL × IR) :
    |Ht A B f t g x - Ht A B f t g' x| ≤ √((A * Aᵀ) x x + (B * Bᵀ) x x) * edist2 g g' := by
  set c : Fin (N + 1) → ℝ := fun i => √t * A x i + √(1 - t) * B x i
  have he : ∀ g : Fin (N + 1) → ℝ, Ht A B f t g x = ∑ i, c i * g i + f x := fun g => by
    simp only [Ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, c, mul_sum, add_mul, sum_add_distrib]
    congr 1; congr 1 <;> exact sum_congr rfl fun i _ => by ring
  rw [he, he, add_sub_add_right_eq_sub]
  refine (abs_dot_le_edist c g g').trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  have hst : √t ^ 2 = t := Real.sq_sqrt ht.1
  have hst' : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith [ht.2])
  have hAB0 : ∑ i, A x i * B x i = 0 := by
    have := congrFun (congrFun hAB x) x; simpa [Matrix.mul_apply] using this
  have hA : (A * Aᵀ) x x = ∑ i, A x i ^ 2 := by simp [Matrix.mul_apply, sq]
  have hB : (B * Bᵀ) x x = ∑ i, B x i ^ 2 := by simp [Matrix.mul_apply, sq]
  have e : ∑ i, c i ^ 2 = t * ∑ i, A x i ^ 2 + (1 - t) * ∑ i, B x i ^ 2 + 2 * √t * √(1 - t) * ∑ i, A x i * B x i := by
    simp only [c, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    linear_combination (A x i ^ 2) * hst + (B x i ^ 2) * hst'
  rw [e, hAB0, hA, hB]
  have h1 : 0 ≤ ∑ i, A x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i, B x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [ht.1, ht.2]

end Match

section Defect
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {Ω : Type*} [MeasurableSpace Ω]
  (P : Measure Ω) {N : ℕ}

lemma repAvg_mul_const (w : S → ℝ) (s : ℕ) (Φ : (Fin s → S) → ℝ) (c : ℝ) :
    repAvg w s (fun σ => Φ σ * c) = repAvg w s Φ * c := by
  simp only [repAvg, sum_mul]; exact sum_congr rfl fun σ _ => by ring

/-- The GG defect is linear in the covariance. -/
lemma ggDefect_const_mul (w : Ω × (Fin (N + 1) → ℝ) → S → ℝ) (s : ℕ) (Φ : (Fin s → S) → ℝ) (K : S → S → ℝ)
    (c : ℝ) : ggDefect P w s Φ (fun x y => c * K x y) = c * ggDefect P w s Φ K := by
  simp only [ggDefect]
  have h : ∀ (z : Ω × (Fin (N + 1) → ℝ)) (s' : ℕ) (F : (Fin s' → S) → ℝ),
      repAvg (w z) s' (fun σ => F σ * c) = repAvg (w z) s' F * c := fun z s' F => repAvg_mul_const _ _ _ _
  have e1 : ∀ (s' : ℕ) (F : (Fin s' → S) → ℝ) (G : (Fin s' → S) → ℝ),
      (∫ z, repAvg (w z) s' (fun σ => F σ * (c * G σ)) ∂(P.prod (gaussPi (N + 1)))) =
        c * ∫ z, repAvg (w z) s' (fun σ => F σ * G σ) ∂(P.prod (gaussPi (N + 1))) := fun s' F G => by
    rw [← integral_const_mul]; congr 1; funext z
    simp only [repAvg, mul_sum]; exact sum_congr rfl fun σ _ => by ring
  have e2 : (∫ z, repAvg (w z) 2 (fun σ => c * K (σ 0) (σ 1)) ∂(P.prod (gaussPi (N + 1)))) =
      c * ∫ z, repAvg (w z) 2 (fun σ => K (σ 0) (σ 1)) ∂(P.prod (gaussPi (N + 1))) := by
    rw [← integral_const_mul]; congr 1; funext z
    simp only [repAvg, mul_sum]; exact sum_congr rfl fun σ _ => by ring
  rw [e1, e2]
  simp_rw [e1]
  rw [mul_sub, mul_sub, mul_sum, mul_sum, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun _ _ => by ring


lemma ggDefectOv_eq {p k : ℕ} (Rc : S → Mat p k) (w : Ω × (Fin (N + 1) → ℝ) → S → ℝ) (s : ℕ)
    (Φ : (Fin s → Fin s → Matrix (Fin k) (Fin k) ℝ) → ℝ) (Cf : Matrix (Fin k) (Fin k) ℝ → ℝ) :
    ggDefectOv (P.prod (gaussPi (N + 1))) w Rc s Φ Cf =
      ggDefect P w s (fun σ => Φ (fun l l' => cg (p : ℝ) (Rc (σ l)) (Rc (σ l'))))
        (fun x y => Cf (cg (p : ℝ) (Rc x) (Rc y))) := rfl

end Defect

lemma covθ_eq_Kslot {k p : ℕ} {S : Type*} [Fintype S] [DecidableEq S] {QR : Matrix (Fin k) (Fin k) ℝ}
    (hp : 0 < p) {Rc : S → Mat p k} (hR : ∀ x, OnShell (p : ℝ) QR (Rc x)) (i : ℕ) (x y : S) :
    covθ (thetaEnum k i) (cg (p : ℝ) (Rc x) (Rc y)) =
      (if 0 < covθ (thetaEnum k i) QR then covθ (thetaEnum k i) QR else 0) * Kslot QR Rc i x y := by
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold Kslot
  split_ifs with h
  · field_simp
  · rw [zero_mul]
    have hpsd := covMono_psd Rc (thetaEnum k i).1.1 (thetaEnum k i).1.2
      (fun j a => ((thetaEnum k i).2.1 j a : ℝ)) (thetaEnum k i).2.2
    have he := psd_entry_le hpsd x y
    simp only [of_apply, cg_self_of_shell hpr (hR x), cg_self_of_shell hpr (hR y)] at he
    have h0 : √(covMono (thetaEnum k i).1.1 (fun j a => ((thetaEnum k i).2.1 j a : ℝ)) (thetaEnum k i).2.2 QR) = 0 :=
      Real.sqrt_eq_zero'.2 (not_lt.1 h)
    rw [h0, zero_mul] at he
    exact abs_nonpos_iff.1 he


section Glue

/-- Parametric integrals of bounded jointly continuous functions are continuous. -/
lemma continuous_integral_bdd {X Z : Type*} [TopologicalSpace X] [FirstCountableTopology X] [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ] {h : X → Z → ℝ}
    (hc : Continuous fun q : X × Z => h q.1 q.2) {C : ℝ} (hb : ∀ x z, |h x z| ≤ C) :
    Continuous fun x => ∫ z, h x z ∂μ :=
  continuous_of_dominated (bound := fun _ => C)
    (fun x => (hc.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb x z)
    (integrable_const C)
    (Filter.Eventually.of_forall fun z => hc.comp (Continuous.prodMk_left z))

/-- The uniform law on `[1, 2]`. -/
abbrev unif12 : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 2)

instance : IsProbabilityMeasure unif12 :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- The first `T` coordinates of `u ∼ U[1,2]^ℕ` are uniform on `[1,2]^T`. -/
lemma infinitePi_map_fin (T : ℕ) :
    (Measure.infinitePi fun _ : ℕ => unif12).map (fun u (i : Fin T) => u i) = unifU T := by
  have hm : Measurable (fun u : ℕ → ℝ => fun i : Fin T => u i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  set t : ℕ → Set ℝ := fun j => if h : j < T then s ⟨j, h⟩ else Set.univ
  have hpre : (fun u : ℕ → ℝ => fun i : Fin T => u i) ⁻¹' Set.pi Set.univ s = Set.pi (↑(Finset.range T)) t := by
    ext u; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_range, Set.mem_Iio, t]
    constructor
    · intro h j hj; rw [dif_pos hj]; exact h ⟨j, hj⟩
    · intro h i; have := h i i.isLt; rwa [dif_pos i.isLt] at this
  rw [hpre, Measure.infinitePi_pi (μ := fun _ : ℕ => unif12) (fun j _ => by simp only [t]; split_ifs <;> simp [hs _])]
  rw [Finset.prod_range (fun j => unif12 (t j))]
  exact Finset.prod_congr rfl fun i _ => by simp [t, i.isLt]

lemma ae_unifU (T : ℕ) : ∀ᵐ u ∂(unifU T), ∀ θ, u θ ∈ Set.Icc (1 : ℝ) 2 := by
  rw [ae_all_iff]
  intro θ
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin T => unif12) θ).ae
    (ae_restrict_mem measurableSet_Icc)

end Glue


section Outer

lemma abs_frob_le_sqrt {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) : |frob A B| ≤ √(frob A A) * √(frob B B) := by
  rw [← Real.sqrt_mul (frob_self_nonneg A), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (frob_sq_le A B)

/-- On the shell, `‖Γ_L¹²‖_F ≤ tr Q_L`. -/
lemma sqrt_frob_cg_le {k m : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ} {L1 L2 : Mat m k} (hm : 0 < m)
    (h1 : OnShell (m : ℝ) Q L1) (h2 : OnShell (m : ℝ) Q L2) : √(frob (cg (m : ℝ) L1 L2) (cg (m : ℝ) L1 L2)) ≤ trace Q := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hdiag : ∀ {L : Mat m k}, OnShell (m : ℝ) Q L → ∀ a, (∑ i, L i a * L i a) = m * Q a a := fun hL a => by
    have := congrFun (congrFun hL a) a
    simpa [Matrix.mul_apply, Matrix.smul_apply] using this
  have hQ0 : ∀ a, 0 ≤ Q a a := fun a => by
    have := hdiag h1 a
    have h0 : 0 ≤ ∑ i, L1 i a * L1 i a := sum_nonneg fun _ _ => mul_self_nonneg _
    nlinarith
  have hent : ∀ a b, cg (m : ℝ) L1 L2 a b ^ 2 ≤ Q a a * Q b b := fun a b => by
    have e : cg (m : ℝ) L1 L2 a b = (m : ℝ)⁻¹ * ∑ i, L1 i a * L2 i b := by
      simp [cg, Matrix.smul_apply, Matrix.mul_apply]
    rw [e, mul_pow]
    have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i => L1 i a) (fun i => L2 i b)
    have ha := hdiag h1 a; have hb := hdiag h2 b
    simp only [sq] at hcs ⊢
    rw [ha, hb] at hcs
    calc (m : ℝ)⁻¹ * (m : ℝ)⁻¹ * ((∑ i, L1 i a * L2 i b) * ∑ i, L1 i a * L2 i b) ≤
          (m : ℝ)⁻¹ * (m : ℝ)⁻¹ * (m * Q a a * (m * Q b b)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = Q a a * Q b b := by field_simp
  refine Real.sqrt_le_iff.2 ⟨sum_nonneg fun a _ => hQ0 a, ?_⟩
  rw [frob, trace, sq, sum_mul_sum]
  exact sum_le_sum fun a _ => sum_le_sum fun b _ => by rw [← sq]; exact hent a b

/-- `(Π_skew)₋ ≤ tr Q_L ‖skew Γ_R‖_F` on the left shell. -/
lemma skewNeg_le {k n p : ℕ} {IL IR : Type*} {QL : Matrix (Fin k) (Fin k) ℝ} (hn : 0 < n)
    {Lc : IL → Mat n k} {Rc : IR → Mat p k} (hL : ∀ x, OnShell (n : ℝ) QL (Lc x)) (x y : IL × IR) :
    skewNeg (n : ℝ) (p : ℝ) Lc Rc x y ≤
      trace QL * √(frob (skewPart (cg (p : ℝ) (Rc x.2) (Rc y.2))) (skewPart (cg (p : ℝ) (Rc x.2) (Rc y.2)))) := by
  have h1 : skewNeg (n : ℝ) (p : ℝ) Lc Rc x y ≤ |piSkew (n : ℝ) (p : ℝ) (Lc x.1) (Lc y.1) (Rc x.2) (Rc y.2)| :=
    max_le (abs_nonneg _) (neg_le_abs _)
  refine h1.trans ((abs_frob_le_sqrt _ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)))
  exact (Real.sqrt_le_sqrt (frob_skewPart_le _)).trans (sqrt_frob_cg_le hn (hL x.1) (hL y.1))

variable {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL] [Nonempty IR]

/-- If `D(x,y) ≤ c s(x.2, y.2)`, the nested average of `D` is at most `c` times the outer average of `s`. -/
lemma avgPair_le_outer (β m : ℝ) (H : IL × IR → ℝ) {D : IL × IR → IL × IR → ℝ} {c : ℝ} (sk : IR → IR → ℝ)
    (h : ∀ x y, D x y ≤ c * sk x.2 y.2) :
    avgPair β m H D ≤ c * ∑ R, ∑ R', pw β m H R * pw β m H R' * sk R R' := by
  have hw : ∀ x, 0 ≤ wt β m H x := fun x => wt_nonneg β m H x
  calc avgPair β m H D ≤ ∑ x, ∑ y, wt β m H x * wt β m H y * (c * sk x.2 y.2) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (hw x) (hw y))
    _ = c * ∑ R, ∑ R', pw β m H R * pw β m H R' * sk R R' := by
        have hsw : ∀ φ : IR → ℝ, ∑ x, wt β m H x * φ x.2 = ∑ R, pw β m H R * φ R := fun φ => by
          rw [Fintype.sum_prod_type_right]
          refine sum_congr rfl fun R _ => ?_
          simp only [wt]
          rw [show ∑ L, pw β m H R * om β H R L * φ R = pw β m H R * φ R * ∑ L, om β H R L by
            rw [mul_sum]; exact sum_congr rfl fun L _ => by ring, om_sum, mul_one]
        have e1 : ∀ x : IL × IR, ∑ y, wt β m H x * wt β m H y * (c * sk x.2 y.2) =
            wt β m H x * ∑ R', pw β m H R' * (c * sk x.2 R') := fun x => by
          rw [← hsw (fun R' => c * sk x.2 R'), mul_sum]; exact sum_congr rfl fun y _ => by ring
        simp_rw [e1]
        rw [hsw (fun R => ∑ R', pw β m H R' * (c * sk R R')), mul_sum]
        refine sum_congr rfl fun R _ => ?_
        rw [mul_sum, mul_sum]; exact sum_congr rfl fun R' _ => by ring

lemma repAvg_two {S : Type*} [Fintype S] (w : S → ℝ) (F : (Fin 2 → S) → ℝ) :
    repAvg w 2 F = ∑ R, ∑ R', w R * w R' * F ![R, R'] := by
  simp only [repAvg]
  rw [← (piFinTwoEquiv fun _ => S).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun R _ => sum_congr rfl fun R' _ => ?_
  simp [Fin.prod_univ_two, piFinTwoEquiv]
  left; rfl

lemma continuous_pw (β m : ℝ) (R : IR) : Continuous fun H : IL × IR → ℝ => pw β m H R := by
  have hlz : ∀ R, Continuous fun H : IL × IR → ℝ => lz β H R := fun R => by
    unfold lz
    exact (continuous_finsetSum _ fun L _ => (continuous_const.mul (continuous_apply _)).rexp).log
      fun H => (zsum_pos β H R).ne'
  unfold pw lo
  exact ((continuous_const.mul (hlz R)).sub ((continuous_finsetSum _ fun R' _ =>
    (continuous_const.mul (hlz R')).rexp).log fun H => (osum_pos β m H).ne')).rexp

end Outer


section Chain

variable {k p : ℕ} {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL]
  [Nonempty IR] {N N' T : ℕ}

/-- The perturbed landscape `f_u = f − (τ/β) Y_u(R)`. -/
def fP (Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ) (f0 : IL × IR → ℝ) (β τ : ℝ) (u : Fin T → ℝ)
    (y : Fin (N' + 1) → ℝ) : IL × IR → ℝ := fun x => f0 x + -(τ / β) * Yu Bθ u y x.2

/-- The outer weights of the perturbed problem at time `t`. -/
def Gw (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ) (f0 : IL × IR → ℝ)
    (β τ : ℝ) (u : Fin T → ℝ) (t : ℝ) (z : (Fin (N + 1) → ℝ) × (Fin (N' + 1) → ℝ)) (R : IR) : ℝ :=
  pw β 1 (Ht A B (fP Bθ f0 β τ u z.2) t z.1) R

/-- The skew functional of `thm:mgordon`, Step 4. -/
def skF {k : ℕ} (Γ : Fin 2 → Fin 2 → Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  √(frob (skewPart (Γ 0 1)) (skewPart (Γ 0 1)))

lemma continuous_Yu (Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ) (R : IR) :
    Continuous fun q : (Fin T → ℝ) × (Fin (N' + 1) → ℝ) => Yu Bθ q.1 q.2 R := by
  unfold Yu
  refine continuous_finsetSum _ fun θ _ => ?_
  refine (continuous_const.mul ((continuous_apply θ).comp
    (continuous_fst : Continuous fun q : (Fin T → ℝ) × (Fin (N' + 1) → ℝ) => q.1))).mul ?_
  simp only [mulVec, dotProduct]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp
    (continuous_snd : Continuous fun q : (Fin T → ℝ) × (Fin (N' + 1) → ℝ) => q.2))

lemma continuous_Gw (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ)
    (f0 : IL × IR → ℝ) (β τ : ℝ) (R : IR) :
    Continuous fun q : ((Fin T → ℝ) × ℝ) × ((Fin (N + 1) → ℝ) × (Fin (N' + 1) → ℝ)) =>
      Gw A B Bθ f0 β τ q.1.1 q.1.2 q.2 R := by
  unfold Gw
  refine (continuous_pw β 1 R).comp (continuous_pi fun x => ?_)
  simp only [Ht, fP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hA := (contMV A).comp (continuous_fst.comp continuous_snd :
    Continuous fun q : ((Fin T → ℝ) × ℝ) × ((Fin (N + 1) → ℝ) × (Fin (N' + 1) → ℝ)) => q.2.1)
  have hB := (contMV B).comp (continuous_fst.comp continuous_snd :
    Continuous fun q : ((Fin T → ℝ) × ℝ) × ((Fin (N + 1) → ℝ) × (Fin (N' + 1) → ℝ)) => q.2.1)
  have hY := (continuous_Yu Bθ x.2).comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd) :
    Continuous fun q : ((Fin T → ℝ) × ℝ) × ((Fin (N + 1) → ℝ) × (Fin (N' + 1) → ℝ)) => (q.1.1, q.2.2))
  have ht := (continuous_snd.comp continuous_fst :
    Continuous fun q : ((Fin T → ℝ) × ℝ) × ((Fin (N + 1) → ℝ) × (Fin (N' + 1) → ℝ)) => q.1.2)
  exact ((ht.sqrt.mul ((continuous_apply x).comp hA)).add
    ((continuous_const.sub ht).sqrt.mul ((continuous_apply x).comp hB))).add
    (continuous_const.add (continuous_const.mul hY))


/-- The integrand of `E⟨‖skew Γ_R^{12}‖⟩`: the two-replica average of `skF` under the outer weights. -/
def hk (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ) (f0 : IL × IR → ℝ)
    (β τ : ℝ) (Rc : IR → Mat p k) (u : Fin T → ℝ) (t : ℝ) (z : (Fin (N + 1) → ℝ) × (Fin (N' + 1) → ℝ)) : ℝ :=
  repAvg (Gw A B Bθ f0 β τ u t z) 2 (fun σ => skF (fun l l' => cg (p : ℝ) (Rc (σ l)) (Rc (σ l'))))

/-- The bound `Σ_{R,R'} ‖skew Γ_R‖`. -/
def hkB (Rc : IR → Mat p k) : ℝ :=
  ∑ R, ∑ R', skF (fun l l' => cg (p : ℝ) (Rc (![R, R'] l)) (Rc (![R, R'] l')))

lemma hk_eq (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ) (f0 : IL × IR → ℝ)
    (β τ : ℝ) (Rc : IR → Mat p k) (u t z) :
    hk A B Bθ f0 β τ Rc u t z = ∑ R, ∑ R', Gw A B Bθ f0 β τ u t z R * Gw A B Bθ f0 β τ u t z R' *
      skF (fun l l' => cg (p : ℝ) (Rc (![R, R'] l)) (Rc (![R, R'] l'))) := by
  rw [hk, repAvg_two]

lemma hk_bounds (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ)
    (f0 : IL × IR → ℝ) (β τ : ℝ) (Rc : IR → Mat p k) (u t z) :
    0 ≤ hk A B Bθ f0 β τ Rc u t z ∧ hk A B Bθ f0 β τ Rc u t z ≤ hkB Rc := by
  rw [hk_eq, hkB]
  have hw0 : ∀ R, 0 ≤ Gw A B Bθ f0 β τ u t z R := fun R => (pw_pos _ _ _ _).le
  have hw1 : ∀ R, Gw A B Bθ f0 β τ u t z R ≤ 1 := fun R => by
    have := pw_sum β 1 (Ht A B (fP Bθ f0 β τ u z.2) t z.1)
    exact this ▸ single_le_sum (fun R _ => (pw_pos _ _ _ _).le) (mem_univ R)
  have hs : ∀ R R', 0 ≤ skF (fun l l' => cg (p : ℝ) (Rc (![R, R'] l)) (Rc (![R, R'] l'))) :=
    fun R R' => Real.sqrt_nonneg _
  constructor
  · exact sum_nonneg fun R _ => sum_nonneg fun R' _ => mul_nonneg (mul_nonneg (hw0 R) (hw0 R')) (hs R R')
  · exact sum_le_sum fun R _ => sum_le_sum fun R' _ => by
      have := mul_le_one₀ (hw1 R) (hw0 R') (hw1 R')
      nlinarith [hs R R', mul_nonneg (hw0 R) (hw0 R')]

lemma continuous_hk (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ)
    (f0 : IL × IR → ℝ) (β τ : ℝ) (Rc : IR → Mat p k) :
    Continuous fun q : ((Fin T → ℝ) × ℝ) × ((Fin (N + 1) → ℝ) × (Fin (N' + 1) → ℝ)) =>
      hk A B Bθ f0 β τ Rc q.1.1 q.1.2 q.2 := by
  simp_rw [hk_eq]
  exact continuous_finsetSum _ fun R _ => continuous_finsetSum _ fun R' _ =>
    ((continuous_Gw A B Bθ f0 β τ R).mul (continuous_Gw A B Bθ f0 β τ R')).mul continuous_const


lemma continuous_Jhk (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ)
    (f0 : IL × IR → ℝ) (β τ : ℝ) (Rc : IR → Mat p k) (u : Fin T → ℝ) :
    Continuous fun y => ∫ t in (0 : ℝ)..1, ∫ g, hk A B Bθ f0 β τ Rc u t (g, y) ∂(gaussPi (N + 1)) := by
  have hemb : Continuous (fun q : ((Fin (N' + 1) → ℝ) × ℝ) × (Fin (N + 1) → ℝ) =>
      (((u, q.1.2), (q.2, q.1.1)) : ((Fin T → ℝ) × ℝ) × ((Fin (N + 1) → ℝ) × (Fin (N' + 1) → ℝ)))) := by
    fun_prop
  have hc : Continuous fun q : ((Fin (N' + 1) → ℝ) × ℝ) × (Fin (N + 1) → ℝ) =>
      hk A B Bθ f0 β τ Rc u q.1.2 (q.2, q.1.1) := by
    have := (continuous_hk A B Bθ f0 β τ Rc).comp hemb
    exact this
  have hG : Continuous fun q : (Fin (N' + 1) → ℝ) × ℝ =>
      ∫ g, hk A B Bθ f0 β τ Rc u q.2 (g, q.1) ∂(gaussPi (N + 1)) := by
    refine continuous_integral_bdd (μ := gaussPi (N + 1)) (X := (Fin (N' + 1) → ℝ) × ℝ)
      (h := fun q g => hk A B Bθ f0 β τ Rc u q.2 (g, q.1)) hc (C := hkB Rc) ?_
    intro q g
    rw [abs_of_nonneg (hk_bounds A B Bθ f0 β τ Rc u q.2 (g, q.1)).1]
    exact (hk_bounds A B Bθ f0 β τ Rc u q.2 (g, q.1)).2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun y t => ∫ g, hk A B Bθ f0 β τ Rc u t (g, y) ∂(gaussPi (N + 1))) hG 0 1

/-- **`thm:mgordon`, Step 5 at fixed `u`**: `thm:rsb` for the perturbed landscape, integrated over the
perturbation, compared with the unperturbed values. -/
theorem chain_u {n : ℕ} (hn : 0 < n) (hp : 0 < p) {QL QR : Matrix (Fin k) (Fin k) ℝ} (hQL : QLᵀ = QL)
    (hQR : QRᵀ = QR) (htr : 0 ≤ trace QL) {Lc : IL → Mat n k} {Rc : IR → Mat p k}
    (hL : ∀ x, OnShell (n : ℝ) QL (Lc x)) (hR : ∀ x, OnShell (p : ℝ) QR (Rc x))
    {A B : Matrix (IL × IR) (Fin (N + 1)) ℝ} (hGR : GaussRep A B (n : ℝ) (p : ℝ) QL QR Lc Rc)
    {Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ} {K : Fin T → IR → IR → ℝ} (hB : PertCov Bθ K) (f0 : IL × IR → ℝ)
    {β τ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) {u : Fin T → ℝ} (hu : ∀ θ, |u θ| ≤ 3) :
    ∫ g, Vmm (B *ᵥ g + f0) ∂(gaussPi (N + 1)) - ∫ g, Vmm (A *ᵥ g + f0) ∂(gaussPi (N + 1)) ≤
      2 * (τ / β * (2 * √(2 * log (2 * Fintype.card IR)))) +
      β * n / 2 * trace QL * ∫ y, (∫ t in (0 : ℝ)..1, ∫ g, hk A B Bθ f0 β τ Rc u t (g, y) ∂(gaussPi (N + 1)))
        ∂(gaussPi (N' + 1)) + epsBM IL IR β 1 := by
  set γ := gaussPi (N + 1)
  set γ' := gaussPi (N' + 1)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨Au, hY, hAA⟩ := Yu_mat hB hu
  set Mx : (Fin (N' + 1) → ℝ) → ℝ := fun y => τ / β * univ.sup' univ_nonempty fun R => |Yu Bθ u y R|
  set J : (Fin (N' + 1) → ℝ) → ℝ := fun y => ∫ t in (0 : ℝ)..1, ∫ g, hk A B Bθ f0 β τ Rc u t (g, y) ∂γ
  set c := β * n / 2 * trace QL
  have hc : 0 ≤ c := by positivity
  -- the deviation of the values
  have hdev : ∀ (C : Matrix (IL × IR) (Fin (N + 1)) ℝ) y,
      |∫ g, Vmm (C *ᵥ g + fP Bθ f0 β τ u y) ∂γ - ∫ g, Vmm (C *ᵥ g + f0) ∂γ| ≤ Mx y := fun C y => by
    rw [← integral_sub (integrable_Vmm _ hβ one_pos C) (integrable_Vmm _ hβ one_pos C)]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono ((integrable_Vmm _ hβ one_pos C).sub (integrable_Vmm _ hβ one_pos C)).abs
      (integrable_const (Mx y)) fun g => ?_).trans (by simp)
    have e : C *ᵥ g + fP Bθ f0 β τ u y = (C *ᵥ g + f0) + fun x => -(τ / β) * Yu Bθ u y x.2 := by
      funext x; simp [fP]; ring
    show |Vmm (C *ᵥ g + fP Bθ f0 β τ u y) - Vmm (C *ᵥ g + f0)| ≤ Mx y
    rw [e]
    refine (abs_Vmm_sub_le _ _).trans (Finset.sup'_le _ _ fun x _ => ?_)
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ τ / β)]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun R => |Yu Bθ u y R|) (mem_univ x.2)) (by positivity)
  -- `I ≤ tr Q_L · J`
  have hI : ∀ y, ∫ t in (0 : ℝ)..1, ∫ g, avgPair β 1 (Ht A B (fP Bθ f0 β τ u y) t g) (skewNeg n p Lc Rc) ∂γ ≤
      trace QL * J y := fun y => by
    have hemb : Continuous (fun q : ℝ × (Fin (N + 1) → ℝ) =>
        (((u, q.1), (q.2, y)) : ((Fin T → ℝ) × ℝ) × ((Fin (N + 1) → ℝ) × (Fin (N' + 1) → ℝ)))) := by fun_prop
    have hcq : Continuous fun q : ℝ × (Fin (N + 1) → ℝ) => hk A B Bθ f0 β τ Rc u q.1 (q.2, y) := by
      have := (continuous_hk A B Bθ f0 β τ Rc).comp hemb
      exact this
    have hcont : Continuous fun t => ∫ g, hk A B Bθ f0 β τ Rc u t (g, y) ∂γ := by
      refine continuous_integral_bdd (h := fun t g => hk A B Bθ f0 β τ Rc u t (g, y)) hcq (C := hkB Rc) fun t g => ?_
      rw [abs_of_nonneg (hk_bounds A B Bθ f0 β τ Rc u t (g, y)).1]; exact (hk_bounds A B Bθ f0 β τ Rc u t (g, y)).2
    simp only [J]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_EavgPair A B _ _).intervalIntegrable 0 1) ((continuous_const.mul hcont).intervalIntegrable 0 1)
      fun t _ => ?_
    rw [← integral_const_mul]
    refine integral_mono (integrable_avgPair_Ht (A := A) (B := B) _ _ t) ?_ fun g => ?_
    · have hcg : Continuous fun g : Fin (N + 1) → ℝ => hk A B Bθ f0 β τ Rc u t (g, y) := by
        have := hcq.comp (continuous_const.prodMk continuous_id : Continuous fun g : Fin (N + 1) → ℝ => (t, g))
        exact this
      exact (Integrable.of_bound hcg.aestronglyMeasurable (hkB Rc) (Filter.Eventually.of_forall fun g => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hk_bounds A B Bθ f0 β τ Rc u t (g, y)).1]
          exact (hk_bounds A B Bθ f0 β τ Rc u t (g, y)).2)).const_mul _
    · simp only
      rw [hk_eq]
      exact avgPair_le_outer β 1 _ _ fun x y' => skewNeg_le hn hL x y'
  -- `Mx` is Lipschitz, hence integrable; its mean is a Gaussian maximum
  have hMlip : ∀ y y', |Mx y - Mx y'| ≤ τ / β * 2 * edist2 y y' := fun y y' => by
    have hsup : ∀ a b : IR → ℝ, (∀ R, |a R - b R| ≤ 2 * edist2 y y') →
        univ.sup' univ_nonempty (fun R => |a R|) ≤ univ.sup' univ_nonempty (fun R => |b R|) + 2 * edist2 y y' :=
      fun a b hab => Finset.sup'_le _ _ fun R _ => by
        have h1 := Finset.le_sup' (fun R => |b R|) (mem_univ R)
        have h2 := abs_sub_abs_le_abs_sub (a R) (b R)
        linarith [hab R]
    have e1 := hsup (fun R => Yu Bθ u y R) (fun R => Yu Bθ u y' R) fun R => Yu_lip hB hu y y' R
    have e2 := hsup (fun R => Yu Bθ u y' R) (fun R => Yu Bθ u y R) fun R => by
      rw [edist2_comm]; exact Yu_lip hB hu y' y R
    simp only [Mx]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ τ / β), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) (by positivity)
  have hMint : Integrable Mx γ' := (lip_edist_props (by positivity) hMlip).2.1
  have hMmean : ∫ y, Mx y ∂γ' ≤ τ / β * (2 * √(2 * log (2 * Fintype.card IR))) := by
    simp only [Mx]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (gauss_max_le Au (by norm_num) hAA)) (by positivity)
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hY, mulVec, dotProduct]
  -- `J` is continuous and bounded, hence integrable
  have hJc : Continuous J := continuous_Jhk A B Bθ f0 β τ Rc u
  have hJb : ∀ y, |J y| ≤ hkB Rc := fun y => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := hkB Rc)
      (f := fun t => ∫ g, hk A B Bθ f0 β τ Rc u t (g, y) ∂γ) fun t _ => by
        rw [Real.norm_eq_abs]
        refine (abs_integral_le_integral_abs).trans ?_
        refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => abs_nonneg _)
          (integrable_const (hkB Rc)) (Filter.Eventually.of_forall fun g => ?_)).trans (by simp)
        show |hk A B Bθ f0 β τ Rc u t (g, y)| ≤ hkB Rc
        rw [abs_of_nonneg (hk_bounds A B Bθ f0 β τ Rc u t (g, y)).1]
        exact (hk_bounds A B Bθ f0 β τ Rc u t (g, y)).2
    simpa [J] using this
  have hJint : Integrable J γ' := Integrable.of_bound hJc.aestronglyMeasurable (hkB Rc)
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hJb y)
  -- the pointwise chain
  have hpt : ∀ y, ∫ g, Vmm (B *ᵥ g + f0) ∂γ - ∫ g, Vmm (A *ᵥ g + f0) ∂γ ≤
      2 * Mx y + c * J y + epsBM IL IR β 1 := fun y => by
    have hr := thm_rsb_lower (A := A) (B := B) (f := fP Bθ f0 β τ u y) hβ one_pos hnr hpr hQL hQR hL hR hGR
    have h1 := abs_le.1 (hdev B y)
    have h2 := abs_le.1 (hdev A y)
    have h3 := hI y
    have h4 : β * n * 1 / 2 * (∫ t in (0 : ℝ)..1, ∫ g, avgPair β 1 (Ht A B (fP Bθ f0 β τ u y) t g)
        (skewNeg n p Lc Rc) ∂γ) ≤ c * J y := by
      have hc' : 0 ≤ β * n * 1 / 2 := by positivity
      calc _ ≤ β * n * 1 / 2 * (trace QL * J y) := mul_le_mul_of_nonneg_left h3 hc'
        _ = c * J y := by simp only [c]; ring
    linarith
  have hRi : Integrable (fun y => 2 * Mx y + c * J y + epsBM IL IR β 1) γ' :=
    ((hMint.const_mul 2).add (hJint.const_mul c)).add (integrable_const _)
  have e : ∫ y, (2 * Mx y + c * J y + epsBM IL IR β 1) ∂γ' = 2 * ∫ y, Mx y ∂γ' + c * ∫ y, J y ∂γ' +
      epsBM IL IR β 1 := by
    have i1 : Integrable (fun y => 2 * Mx y) γ' := hMint.const_mul 2
    have i2 : Integrable (fun y => c * J y) γ' := hJint.const_mul c
    have i3 : Integrable (fun y => 2 * Mx y + c * J y) γ' := i1.add i2
    rw [integral_add i3 (integrable_const _), integral_add i1 i2, integral_const,
      show ∫ a, 2 * Mx a ∂γ' = 2 * ∫ a, Mx a ∂γ' from integral_const_mul 2 Mx,
      show ∫ a, c * J a ∂γ' = c * ∫ a, J a ∂γ' from integral_const_mul c J]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have hint := integral_mono (integrable_const _) hRi hpt
  rw [integral_const, e] at hint
  simp only [probReal_univ, smul_eq_mul, one_mul] at hint
  have : 2 * ∫ y, Mx y ∂γ' ≤ 2 * (τ / β * (2 * √(2 * log (2 * Fintype.card IR)))) := by linarith
  simp only [c, J] at hint ⊢
  linarith

end Chain

section NetCmp

variable {n p k : ℕ} {QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ}

/-- Integrability of the min–max on subsets of bounded-`f` shell sets (as in `thm_rsb_k1_compact`, any `k`). -/
theorem integrable_mmSet_shell (hn : 0 < n) (hp : 0 < p) {SL : Set (Mat n k)} {SR : Set (Mat p k)}
    (hL : ∀ L ∈ SL, OnShell (n : ℝ) QL L) (hR : ∀ R ∈ SR, OnShell (p : ℝ) QR R) {f : Mat n k → Mat p k → ℝ}
    {Mf : ℝ} (hBf' : ∀ L ∈ SL, ∀ R ∈ SR, |f L R| ≤ Mf) :
    ∀ (S₁ : Set (Mat n k)) (S₂ : Set (Mat p k)), S₁ ⊆ SL → S₂ ⊆ SR → S₁.Nonempty → S₂.Nonempty →
      ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        Integrable (fun ω : Noise n p k → ℝ => mmSet S₁ S₂ (Hc Ah Bh f t ω)) (gaussV 1) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hpr
  have hL_frob : ∀ L ∈ SL, √(frob L L) = √(n : ℝ) * √(trace QL) := fun L hLs => by
    have e : frob L L = n * trace QL := by
      rw [frob_eq_trace, hL L hLs, trace_smul, smul_eq_mul]
    rw [e, Real.sqrt_mul hnr.le]
  have hR_frob : ∀ R ∈ SR, √(frob R R) = √(p : ℝ) * √(trace QR) := fun R hRs => by
    have e : frob R R = p * trace QR := by
      rw [frob_eq_trace, hR R hRs, trace_smul, smul_eq_mul]
    rw [e, Real.sqrt_mul hpr.le]
  let Bnoise : (Noise n p k → ℝ) → ℝ := fun ω =>
    √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) * √(trace QL) * √(trace QR) +
      gN ω * √(frob Ah Ah) * √(trace QR) + hN ω * √(frob Bh Bh) * √(trace QL))
  have hBnoise_nn : ∀ ω, 0 ≤ Bnoise ω := fun ω => by
    have h1 : 0 ≤ opn (Xof fun e => ω (Sum.inl e)) := norm_nonneg _
    have h2 : 0 ≤ gN ω := Real.sqrt_nonneg _
    have h3 : 0 ≤ hN ω := Real.sqrt_nonneg _
    dsimp only [Bnoise]; positivity
  have hHP_pt : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ (ω : Noise n p k → ℝ) (L : Mat n k), L ∈ SL →
      ∀ (R : Mat p k), R ∈ SR → |√t * Zc L R ω + √(1 - t) * PsiC Ah Bh L R ω| ≤ Bnoise ω := by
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
  have hHc_bdd : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (ω : Noise n p k → ℝ),
      ∃ B, ∀ L ∈ SL, ∀ R ∈ SR, |Hc Ah Bh f t ω L R| ≤ B := fun t ht ω =>
    ⟨Bnoise ω + Mf, fun L hLs R hRs => by
      have h1 := hHP_pt t ht ω L hLs R hRs
      have h2 := hBf' L hLs R hRs
      have htri : |Hc Ah Bh f t ω L R| ≤ |√t * Zc L R ω + √(1 - t) * PsiC Ah Bh L R ω| + |f L R| :=
        abs_add_le _ _
      linarith⟩
  have hint_mm : ∀ (S₁ : Set (Mat n k)) (S₂ : Set (Mat p k)), S₁ ⊆ SL → S₂ ⊆ SR → S₁.Nonempty → S₂.Nonempty →
      ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        Integrable (fun ω : Noise n p k → ℝ => mmSet S₁ S₂ (Hc Ah Bh f t ω)) (gaussV 1) := by
    intro S₁ S₂ h1 h2 h10 h20 t ht
    obtain ⟨⟨hWi, _⟩, ⟨hgi, _⟩, ⟨hhi, _⟩⟩ := noise_expect (n := n) (p := p) (k := k) hn hp
    have hdom_pt : ∀ ω : Noise n p k → ℝ, |mmSet S₁ S₂ (Hc Ah Bh f t ω)| ≤ Bnoise ω + Mf := fun ω => by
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
    have hcont : Continuous (fun ω : Noise n p k → ℝ => mmSet S₁ S₂ (Hc Ah Bh f t ω)) := by
      refine continuous_iff_continuousAt.2 fun ω₀ => Metric.continuousAt_iff.2 fun r hr => ?_
      have hlin : ∀ ω L R, Hc Ah Bh f t ω L R - Hc Ah Bh f t ω₀ L R =
          √t * Zc L R (ω - ω₀) + √(1 - t) * PsiC Ah Bh L R (ω - ω₀) := fun ω L R => by
        simp only [Hc, Zc, PsiC, PsiQ, Xof]
        have h1' : trace (Lᵀ * Matrix.of (fun i j => ω (Sum.inl (i, j))) * R) -
            trace (Lᵀ * Matrix.of (fun i j => ω₀ (Sum.inl (i, j))) * R) =
            trace (Lᵀ * Matrix.of (fun i j => (ω - ω₀) (Sum.inl (i, j))) * R) := by
          rw [← trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2
        have h2' : (∑ e : Fin p × Fin k, ω (Sum.inr (Sum.inl e)) * (R * Ah) e.1 e.2) -
            (∑ e : Fin p × Fin k, ω₀ (Sum.inr (Sum.inl e)) * (R * Ah) e.1 e.2) =
            ∑ e : Fin p × Fin k, (ω - ω₀) (Sum.inr (Sum.inl e)) * (R * Ah) e.1 e.2 := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun e _ => by simp [sub_mul]
        have h3' : (∑ e : Fin n × Fin k, ω (Sum.inr (Sum.inr e)) * (L * Bh) e.1 e.2) -
            (∑ e : Fin n × Fin k, ω₀ (Sum.inr (Sum.inr e)) * (L * Bh) e.1 e.2) =
            ∑ e : Fin n × Fin k, (ω - ω₀) (Sum.inr (Sum.inr e)) * (L * Bh) e.1 e.2 := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun e _ => by simp [sub_mul]
        linear_combination √t * (√(p : ℝ))⁻¹ * h1' + √(1 - t) * √((n : ℝ) / p) * h2' + √(1 - t) * h3'
      have hcont_zero : ContinuousAt (fun ω : Noise n p k → ℝ => Bnoise (ω - ω₀)) ω₀ := by
        have hsub : Continuous (fun ω : Noise n p k → ℝ => ω - ω₀) := continuous_id.sub continuous_const
        have hc : Continuous (fun ω : Noise n p k → ℝ => Bnoise (ω - ω₀)) :=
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
      have hmm_mono : ∀ (H₁ H₂ : Mat n k → Mat p k → ℝ),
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
    have hdom_int : Integrable (fun ω : Noise n p k → ℝ => Bnoise ω + Mf) (gaussV 1) :=
      ((((hWi.mul_const _).mul_const _).add ((hgi.mul_const _).mul_const _)).add
        ((hhi.mul_const _).mul_const _)).const_mul _ |>.add (integrable_const Mf)
    exact hdom_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hdom_pt ω)
  exact hint_mm

/-- The net comparison `|E V(S) − E V(N)| ≤ δ E_n + n ϖ(δ)` (as in `thm_rsb_k1_compact`, any `k`). -/
theorem EVc_net_le (hn : 0 < n) (hp : 0 < p) {SL : Set (Mat n k)} {SR : Set (Mat p k)}
    (hL : ∀ L ∈ SL, OnShell (n : ℝ) QL L) (hR : ∀ R ∈ SR, OnShell (p : ℝ) QR R) (hL0 : SL.Nonempty)
    (hR0 : SR.Nonempty) {f : Mat n k → Mat p k → ℝ} {Mf : ℝ} (hBf' : ∀ L ∈ SL, ∀ R ∈ SR, |f L R| ≤ Mf)
    {ϖ : ℝ → ℝ} (hϖ_mono : Monotone ϖ) (hf_mod : ModCont ϖ SL SR f) {δ : ℝ}
    {NL : Finset (Mat n k)} {NR : Finset (Mat p k)} (hNL_sub : ↑NL ⊆ SL) (hNR_sub : ↑NR ⊆ SR)
    (hNL0 : (NL : Set (Mat n k)).Nonempty) (hNR0 : (NR : Set (Mat p k)).Nonempty)
    (hNL_cov : ∀ L ∈ SL, ∃ L' ∈ NL, √(frob (L - L') (L - L')) / √(n : ℝ) ≤ δ)
    (hNR_cov : ∀ R ∈ SR, ∃ R' ∈ NR, √(frob (R - R') (R - R')) / √(p : ℝ) ≤ δ) (hδ0 : 0 ≤ δ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |EVc Ah Bh SL SR f t - EVc Ah Bh (NL : Set (Mat n k)) (NR : Set (Mat p k)) f t| ≤
      δ * (√(n : ℝ) * (√((32 * gm 1 + 1) * (n + p)) * (√(trace QR) + √(trace QL)) +
        √(p * k + 1) * √(frob Ah Ah) + √(n * k + 1) * √(frob Bh Bh))) + n * ϖ δ := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hint_mm := integrable_mmSet_shell (Ah := Ah) (Bh := Bh) hn hp hL hR hBf'
  obtain ⟨⟨hWi, hW⟩, ⟨hgi, hg⟩, ⟨hhi, hh⟩⟩ := noise_expect (n := n) (p := p) (k := k) hn hp
  set En : ℝ := √(n : ℝ) * (√((32 * gm 1 + 1) * (n + p)) * (√(trace QR) + √(trace QL)) +
    √(p * k + 1) * √(frob Ah Ah) + √(n * k + 1) * √(frob Bh Bh))
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hpr
  have hL_frob : ∀ L ∈ SL, √(frob L L) = √(n : ℝ) * √(trace QL) := fun L hLs => by
    have e : frob L L = n * trace QL := by
      rw [frob_eq_trace, hL L hLs, trace_smul, smul_eq_mul]
    rw [e, Real.sqrt_mul hnr.le]
  have hR_frob : ∀ R ∈ SR, √(frob R R) = √(p : ℝ) * √(trace QR) := fun R hRs => by
    have e : frob R R = p * trace QR := by
      rw [frob_eq_trace, hR R hRs, trace_smul, smul_eq_mul]
    rw [e, Real.sqrt_mul hpr.le]
  let Bnoise : (Noise n p k → ℝ) → ℝ := fun ω =>
    √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) * √(trace QL) * √(trace QR) +
      gN ω * √(frob Ah Ah) * √(trace QR) + hN ω * √(frob Bh Bh) * √(trace QL))
  have hBnoise_nn : ∀ ω, 0 ≤ Bnoise ω := fun ω => by
    have h1 : 0 ≤ opn (Xof fun e => ω (Sum.inl e)) := norm_nonneg _
    have h2 : 0 ≤ gN ω := Real.sqrt_nonneg _
    have h3 : 0 ≤ hN ω := Real.sqrt_nonneg _
    dsimp only [Bnoise]; positivity
  have hHP_pt : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ (ω : Noise n p k → ℝ) (L : Mat n k), L ∈ SL →
      ∀ (R : Mat p k), R ∈ SR → |√t * Zc L R ω + √(1 - t) * PsiC Ah Bh L R ω| ≤ Bnoise ω := by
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
  have hHc_bdd : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (ω : Noise n p k → ℝ),
      ∃ B, ∀ L ∈ SL, ∀ R ∈ SR, |Hc Ah Bh f t ω L R| ≤ B := fun t ht ω =>
    ⟨Bnoise ω + Mf, fun L hLs R hRs => by
      have h1 := hHP_pt t ht ω L hLs R hRs
      have h2 := hBf' L hLs R hRs
      have htri : |Hc Ah Bh f t ω L R| ≤ |√t * Zc L R ω + √(1 - t) * PsiC Ah Bh L R ω| + |f L R| :=
        abs_add_le _ _
      linarith⟩
  have hnet_diff : |EVc Ah Bh SL SR f t - EVc Ah Bh (NL : Set (Mat n k)) (NR : Set (Mat p k)) f t| ≤
      δ * En + n * ϖ δ := by
    rw [EVc, EVc, ← integral_sub (hint_mm SL SR subset_rfl subset_rfl hL0 hR0 t ht)
      (hint_mm NL NR hNL_sub hNR_sub hNL0 hNR0 t ht)]
    have hpt : ∀ ω : Noise n p k → ℝ,
        |mmSet SL SR (Hc Ah Bh f t ω) - mmSet (NL : Set (Mat n k)) (NR : Set (Mat p k)) (Hc Ah Bh f t ω)| ≤
          δ * √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) * (√(trace QR) + √(trace QL)) +
            gN ω * √(frob Ah Ah) + hN ω * √(frob Bh Bh)) + (n : ℝ) * ϖ δ := fun ω => by
      refine mmSet_net_le hNL_sub hNR_sub hNL0 hNR0 hNL_cov hNR_cov (hHc_bdd t ht ω) ?_
      intro L hLs L' hL's R hRs R' hR's hd
      have h := modulus_pt (Ah := Ah) (Bh := Bh) hn hp hL hR hϖ_mono hf_mod ht ω hLs hL's hRs hR's hd
      exact h
    have hi1 : Integrable (fun ω : Noise n p k → ℝ => opn (Xof fun e => ω (Sum.inl e)) * (√(trace QR) + √(trace QL))) (gaussV 1) :=
      hWi.mul_const _
    have hi2 : Integrable (fun ω : Noise n p k → ℝ => gN ω * √(frob Ah Ah)) (gaussV 1) := hgi.mul_const _
    have hi3 : Integrable (fun ω : Noise n p k → ℝ => hN ω * √(frob Bh Bh)) (gaussV 1) := hhi.mul_const _
    have hi12 : Integrable (fun ω : Noise n p k → ℝ =>
        opn (Xof fun e => ω (Sum.inl e)) * (√(trace QR) + √(trace QL)) + gN ω * √(frob Ah Ah)) (gaussV 1) :=
      hi1.add hi2
    have hi123 : Integrable (fun ω : Noise n p k → ℝ =>
        opn (Xof fun e => ω (Sum.inl e)) * (√(trace QR) + √(trace QL)) + gN ω * √(frob Ah Ah) +
          hN ω * √(frob Bh Bh)) (gaussV 1) :=
      hi12.add hi3
    have hi_mul : Integrable (fun ω : Noise n p k → ℝ =>
        δ * √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) * (√(trace QR) + √(trace QL)) +
          gN ω * √(frob Ah Ah) + hN ω * √(frob Bh Bh))) (gaussV 1) :=
      hi123.const_mul (δ * √(n : ℝ))
    have hint_rhs : Integrable (fun ω : Noise n p k → ℝ =>
        δ * √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) * (√(trace QR) + √(trace QL)) +
          gN ω * √(frob Ah Ah) + hN ω * √(frob Bh Bh)) + (n : ℝ) * ϖ δ) (gaussV 1) :=
      hi_mul.add (integrable_const ((n : ℝ) * ϖ δ))
    calc |∫ ω, (mmSet SL SR (Hc Ah Bh f t ω) - mmSet (NL : Set _) (NR : Set _) (Hc Ah Bh f t ω)) ∂(gaussV 1)|
        ≤ ∫ ω, |mmSet SL SR (Hc Ah Bh f t ω) - mmSet (NL : Set _) (NR : Set _) (Hc Ah Bh f t ω)| ∂(gaussV 1) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (δ * √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) * (√(trace QR) + √(trace QL)) +
            gN ω * √(frob Ah Ah) + hN ω * √(frob Bh Bh)) + (n : ℝ) * ϖ δ) ∂(gaussV 1) :=
          integral_mono ((hint_mm SL SR subset_rfl subset_rfl hL0 hR0 t ht).sub
            (hint_mm NL NR hNL_sub hNR_sub hNL0 hNR0 t ht)).abs hint_rhs hpt
      _ = δ * √(n : ℝ) * ((∫ ω, opn (Xof fun e => ω (Sum.inl e)) ∂(gaussV (E := Noise n p k) 1)) *
            (√(trace QR) + √(trace QL)) +
            (∫ ω, gN ω ∂(gaussV (E := Noise n p k) 1)) * √(frob Ah Ah) +
            (∫ ω, hN ω ∂(gaussV (E := Noise n p k) 1)) * √(frob Bh Bh)) + (n : ℝ) * ϖ δ := by
          rw [integral_add hi_mul (integrable_const ((n : ℝ) * ϖ δ)), integral_const_mul,
            integral_add hi12 hi3, integral_add hi1 hi2,
            integral_mul_const, integral_mul_const, integral_mul_const, integral_const]
          simp
      _ ≤ δ * En + (n : ℝ) * ϖ δ := by
          have h1 : (∫ ω, opn (Xof fun e => ω (Sum.inl e)) ∂(gaussV (E := Noise n p k) 1)) *
              (√(trace QR) + √(trace QL)) +
              (∫ ω, gN ω ∂(gaussV (E := Noise n p k) 1)) * √(frob Ah Ah) +
              (∫ ω, hN ω ∂(gaussV (E := Noise n p k) 1)) * √(frob Bh Bh) ≤
              √((32 * gm 1 + 1) * (n + p)) * (√(trace QR) + √(trace QL)) +
              √(p * k + 1) * √(frob Ah Ah) + √(n * k + 1) * √(frob Bh Bh) := by
            have hg' : ∫ ω, gN ω ∂(gaussV (E := Noise n p k) 1) ≤ √((p : ℝ) * k + 1) := by simpa using hg
            have hh' : ∫ ω, hN ω ∂(gaussV (E := Noise n p k) 1) ≤ √((n : ℝ) * k + 1) := by simpa using hh
            have ha := mul_le_mul_of_nonneg_right hW (by positivity : 0 ≤ √(trace QR) + √(trace QL))
            have hb := mul_le_mul_of_nonneg_right hg' (Real.sqrt_nonneg (frob Ah Ah))
            have hc := mul_le_mul_of_nonneg_right hh' (Real.sqrt_nonneg (frob Bh Bh))
            linarith
          have h2 : δ * √(n : ℝ) * ((∫ ω, opn (Xof fun e => ω (Sum.inl e)) ∂(gaussV (E := Noise n p k) 1)) *
              (√(trace QR) + √(trace QL)) +
              (∫ ω, gN ω ∂(gaussV (E := Noise n p k) 1)) * √(frob Ah Ah) +
              (∫ ω, hN ω ∂(gaussV (E := Noise n p k) 1)) * √(frob Bh Bh)) ≤ δ * En := by
            have : δ * En = δ * √(n : ℝ) * (√((32 * gm 1 + 1) * (n + p)) * (√(trace QR) + √(trace QL)) +
                √(p * k + 1) * √(frob Ah Ah) + √(n * k + 1) * √(frob Bh Bh)) := by simp only [En]; ring
            rw [this]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith
  exact hnet_diff

/-- On finite nets, `E V_t` is the min–max of the concrete Gaussian representation. -/
theorem EVc_net_eq (hn : 0 < n) (hp : 0 < p) (hAh : Ah * Ahᵀ = QL) (hBh : Bh * Bhᵀ = QR)
    (NL : Finset (Mat n k)) (NR : Finset (Mat p k)) [Nonempty NL] [Nonempty NR] (f : Mat n k → Mat p k → ℝ) :
    ∃ (N : ℕ) (A B : Matrix (NL × NR) (Fin (N + 1)) ℝ),
      GaussRep A B (n : ℝ) (p : ℝ) QL QR (fun x : NL => x.1) (fun y : NR => y.1) ∧
      ∀ t : ℝ, EVc Ah Bh (NL : Set (Mat n k)) (NR : Set (Mat p k)) f t =
        ∫ g, Vmm (Ht A B (fun x : NL × NR => f x.1.1 x.2.1) t g) ∂(gaussPi (N + 1)) := by
  obtain ⟨N, A, B, hGR, hlaw⟩ := gaussRep_concrete hn hp hAh hBh
    (fun x : NL => x.1) (fun y : NR => y.1)
  let f0 : NL × NR → ℝ := fun x => f x.1.1 x.2.1
  have hVmm_eq : ∀ t (ω : Noise n p k → ℝ),
      mmSet (NL : Set (Mat n k)) (NR : Set (Mat p k)) (Hc Ah Bh f t ω) =
        Vmm (fun x : NL × NR => √t * Zc x.1.1 x.2.1 ω + √(1 - t) * PsiC Ah Bh x.1.1 x.2.1 ω + f0 x) := by
    intro t ω
    have hsup : ∀ R : NR, supSet (NL : Set (Mat n k)) (Hc Ah Bh f t ω) R.1 =
        univ.sup' univ_nonempty fun L : NL => Hc Ah Bh f t ω L.1 R.1 := fun R => by
      simp only [supSet]
      have himg : (fun L => Hc Ah Bh f t ω L R.1) '' (NL : Set (Mat n k)) =
          (univ.image fun L : NL => Hc Ah Bh f t ω L.1 R.1 : Set ℝ) := by
        ext y; simp
      rw [himg, Finset.coe_image, ← Finset.sup'_eq_csSup_image]
    simp only [mmSet]
    have himg : supSet (NL : Set (Mat n k)) (Hc Ah Bh f t ω) '' (NR : Set (Mat p k)) =
        (univ.image fun R : NR => univ.sup' univ_nonempty fun L : NL => Hc Ah Bh f t ω L.1 R.1 : Set ℝ) := by
      ext y; simp only [Set.mem_image, Finset.mem_coe, Finset.coe_image, mem_univ, true_and, Subtype.exists]
      constructor
      · rintro ⟨R, hR', rfl⟩; exact ⟨R, hR', (hsup ⟨R, hR'⟩).symm⟩
      · rintro ⟨R, hR', rfl⟩; exact ⟨R, hR', hsup ⟨R, hR'⟩⟩
    rw [himg, Finset.coe_image, ← Finset.inf'_eq_csInf_image]; rfl
  have hVmm_cont : Continuous (Vmm (IL := NL) (IR := NR)) := continuous_Vmm
  have hEV_eq : ∀ t : ℝ, EVc Ah Bh (NL : Set (Mat n k)) (NR : Set (Mat p k)) f t =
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
    have h2 : EVc Ah Bh (NL : Set (Mat n k)) (NR : Set (Mat p k)) f t =
        ∫ p, ψt p ∂((gaussV 1).map (fun ω : Noise n p k → ℝ =>
          ((fun x : NL × NR => Zc x.1.1 x.2.1 ω), (fun x : NL × NR => PsiC Ah Bh x.1.1 x.2.1 ω)))) := by
      have hm : Measurable (fun ω : Noise n p k → ℝ =>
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
  exact ⟨N, A, B, hGR, hEV_eq⟩

end NetCmp

section GGFixed

variable {k p : ℕ} {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL]
  [Nonempty IR] {N N' T : ℕ}

/-- **`thm:mgordon`, Step 3 at a fixed size**: `lem:gg` for the outer weights of the perturbed problem at time `t`,
with the fluctuation bound `v = βρ + 2τ` from Gaussian concentration (`ρ²` bounds the row norms). -/
theorem gg_fixed {A B : Matrix (IL × IR) (Fin (N + 1)) ℝ} (hAB : A * Bᵀ = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrow : ∀ x, (A * Aᵀ) x x + (B * Bᵀ) x x ≤ ρ ^ 2) {Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ}
    {K : Fin T → IR → IR → ℝ} (hB : PertCov Bθ K) (f0 : IL × IR → ℝ) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (θ : Fin T) {s : ℕ} (hs : 2 ≤ s) (Φ : (Fin s → IR) → ℝ)
    (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    ∫ u, |ggDefect (gaussPi (N + 1)) (fun z => Gw A B Bθ f0 β τ u t z) s Φ (K θ)| ∂(unifU T) ≤
      22 * 2 ^ ((θ : ℕ) + 1) * (1 + √(β * ρ + 2 * τ)) / τ := by
  set H : (Fin (N + 1) → ℝ) → IR → ℝ := fun g R => -lz β (Ht A B f0 t g) R
  have hw : ∀ u, (fun z => Gw A B Bθ f0 β τ u t z) = fun z => gibbsU Bθ τ (H z.1) u z.2 := fun u => by
    funext z R
    simp only [Gw]
    rw [show fP Bθ f0 β τ u z.2 = fun x => f0 x + (fun R => -(τ / β) * Yu Bθ u z.2 R) x.2 from rfl,
      Ht_add_R A B f0 (fun R => -(τ / β) * Yu Bθ u z.2 R) t z.1]
    exact pw_pert hβ.ne' _ Bθ τ u z.2 R
  have hHlip : ∀ g g' R, |H g R - H g' R| ≤ β * ρ * edist2 g g' := fun g g' R => by
    simp only [H, lz]
    rw [show -log (∑ L, exp (β * Ht A B f0 t g (L, R))) - -log (∑ L, exp (β * Ht A B f0 t g' (L, R))) =
      log (∑ L, exp (β * Ht A B f0 t g' (L, R))) - log (∑ L, exp (β * Ht A B f0 t g (L, R))) by ring]
    refine lse_sub_le (fun L => β * Ht A B f0 t g' (L, R)) (fun L => β * Ht A B f0 t g (L, R)) fun L => ?_
    rw [← mul_sub, abs_mul, abs_of_pos hβ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    refine (Ht_lip hAB f0 ht g' g (L, R)).trans ?_
    rw [edist2_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.2 ⟨hρ, hrow (L, R)⟩
  have hHR : ∀ R, Continuous (fun g => H g R) ∧ Integrable (fun g => H g R) (gaussPi (N + 1)) := fun R => by
    have := lip_edist_props (f := fun g => H g R) (by positivity) fun g g' => hHlip g g' R
    exact ⟨this.1, this.2.1⟩
  have hHm : Measurable H := measurable_pi_iff.2 fun R => (hHR R).1.measurable
  have hv : ∀ u : Fin T → ℝ, (∀ θ, u θ ∈ Set.Icc (1 / 2 : ℝ) 3) →
      ∫ z, |Fpert Bθ τ (H z.1) u z.2 - ∫ z', Fpert Bθ τ (H z'.1) u z'.2 ∂((gaussPi (N + 1)).prod (gaussPi (N' + 1)))|
        ∂((gaussPi (N + 1)).prod (gaussPi (N' + 1))) ≤ β * ρ + 2 * τ := fun u hu =>
    fluct_Fpert hB (by positivity) hHlip hτ.le fun θ => abs_le.2 ⟨by linarith [(hu θ).1], (hu θ).2⟩
  have e : (fun u => |ggDefect (gaussPi (N + 1)) (fun z => Gw A B Bθ f0 β τ u t z) s Φ (K θ)|) =
      fun u => |ggDefect (gaussPi (N + 1)) (fun z => gibbsU Bθ τ (H z.1) u z.2) s Φ (K θ)| := by
    funext u; rw [hw u]
  rw [e]
  exact lem_gg (P := gaussPi (N + 1)) hB hHm (fun R => (hHR R).2) hτ (by positivity) hv θ hs Φ hΦ

end GGFixed

section Avg

variable {k p : ℕ} {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL]
  [Nonempty IR] {N N' T : ℕ}

lemma integrable_cb {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {h : X → ℝ} (hc : Continuous h) {C : ℝ} (hb : ∀ x, |h x| ≤ C) :
    Integrable h μ :=
  Integrable.of_bound hc.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hb x)

/-- The uniform law on `[0, 1]`. -/
abbrev unif01' : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unif01' :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

variable (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ) (f0 : IL × IR → ℝ)
  (β τ : ℝ) (Rc : IR → Mat p k)

/-- `E_{g,y} hk` as a function of `(u, t)`. -/
def Phk (u : Fin T → ℝ) (t : ℝ) : ℝ :=
  ∫ z, hk A B Bθ f0 β τ Rc u t z ∂((gaussPi (N + 1)).prod (gaussPi (N' + 1)))

lemma hk_abs_le (u t z) : |hk A B Bθ f0 β τ Rc u t z| ≤ hkB Rc := by
  rw [abs_of_nonneg (hk_bounds A B Bθ f0 β τ Rc u t z).1]; exact (hk_bounds A B Bθ f0 β τ Rc u t z).2

lemma continuous_Phk : Continuous fun q : (Fin T → ℝ) × ℝ => Phk A B Bθ f0 β τ Rc q.1 q.2 := by
  have hc : Continuous fun q : ((Fin T → ℝ) × ℝ) × ((Fin (N + 1) → ℝ) × (Fin (N' + 1) → ℝ)) =>
      hk A B Bθ f0 β τ Rc q.1.1 q.1.2 q.2 := continuous_hk A B Bθ f0 β τ Rc
  exact continuous_integral_bdd (μ := (gaussPi (N + 1)).prod (gaussPi (N' + 1))) (X := (Fin T → ℝ) × ℝ)
    (h := fun q z => hk A B Bθ f0 β τ Rc q.1 q.2 z) hc (C := hkB Rc) fun q z => hk_abs_le A B Bθ f0 β τ Rc _ _ _

lemma abs_Phk_le (u t) : |Phk A B Bθ f0 β τ Rc u t| ≤ hkB Rc := by
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
    (integrable_const (hkB Rc)) (Filter.Eventually.of_forall fun z => hk_abs_le A B Bθ f0 β τ Rc u t z)).trans
    (by simp)

/-- Fubini: the `J` of `chain_u` is `E_t E_{g,y} hk`. -/
lemma J_eq (u : Fin T → ℝ) :
    ∫ y, (∫ t in (0 : ℝ)..1, ∫ g, hk A B Bθ f0 β τ Rc u t (g, y) ∂(gaussPi (N + 1))) ∂(gaussPi (N' + 1)) =
      ∫ t, Phk A B Bθ f0 β τ Rc u t ∂unif01' := by
  set γ := gaussPi (N + 1)
  set γ' := gaussPi (N' + 1)
  have hcg : Continuous fun q : ((Fin (N' + 1) → ℝ) × ℝ) × (Fin (N + 1) → ℝ) =>
      hk A B Bθ f0 β τ Rc u q.1.2 (q.2, q.1.1) := by
    have hemb : Continuous (fun q : ((Fin (N' + 1) → ℝ) × ℝ) × (Fin (N + 1) → ℝ) =>
        (((u, q.1.2), (q.2, q.1.1)) : ((Fin T → ℝ) × ℝ) × ((Fin (N + 1) → ℝ) × (Fin (N' + 1) → ℝ)))) := by
      fun_prop
    have := (continuous_hk A B Bθ f0 β τ Rc).comp hemb
    exact this
  have hG : Continuous fun q : (Fin (N' + 1) → ℝ) × ℝ => ∫ g, hk A B Bθ f0 β τ Rc u q.2 (g, q.1) ∂γ := by
    refine continuous_integral_bdd (μ := γ) (X := (Fin (N' + 1) → ℝ) × ℝ)
      (h := fun q g => hk A B Bθ f0 β τ Rc u q.2 (g, q.1)) hcg (C := hkB Rc) ?_
    intro q g; exact hk_abs_le A B Bθ f0 β τ Rc u q.2 (g, q.1)
  have hGb : ∀ q : (Fin (N' + 1) → ℝ) × ℝ, |∫ g, hk A B Bθ f0 β τ Rc u q.2 (g, q.1) ∂γ| ≤ hkB Rc := fun q => by
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
      (integrable_const (hkB Rc)) (Filter.Eventually.of_forall fun g =>
        hk_abs_le A B Bθ f0 β τ Rc u q.2 (g, q.1))).trans (by simp)
  have h1 : ∀ y, (∫ t in (0 : ℝ)..1, ∫ g, hk A B Bθ f0 β τ Rc u t (g, y) ∂γ) =
      ∫ t, (∫ g, hk A B Bθ f0 β τ Rc u t (g, y) ∂γ) ∂unif01' := fun y => by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  simp_rw [h1]
  rw [integral_integral_swap (f := fun y t => ∫ g, hk A B Bθ f0 β τ Rc u t (g, y) ∂γ)
    (integrable_cb (μ := γ'.prod unif01') (by exact hG) hGb)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hc : Continuous fun z : (Fin (N + 1) → ℝ) × (Fin (N' + 1) → ℝ) => hk A B Bθ f0 β τ Rc u t z := by
    have := (continuous_hk A B Bθ f0 β τ Rc).comp (continuous_const.prodMk continuous_id :
      Continuous fun z : (Fin (N + 1) → ℝ) × (Fin (N' + 1) → ℝ) => ((u, t), z))
    exact this
  have hint : Integrable (fun z => hk A B Bθ f0 β τ Rc u t z) (γ.prod γ') :=
    integrable_cb hc (hk_abs_le A B Bθ f0 β τ Rc u t)
  have := integral_prod_symm _ hint
  rw [Phk]
  exact this.symm

/-- The restriction `u ↦ (u_θ)_{θ < T}`. -/
abbrev rT (T : ℕ) (v : ℕ → ℝ) : Fin T → ℝ := fun i => v i

lemma continuous_rT (T : ℕ) : Continuous (rT T) := continuous_pi fun i => continuous_apply _

/-- `E_{u,t,g,y} hk`, with `u ∼ U[1,2]^ℕ` restricted to its first `T` coordinates. -/
def Sk : ℝ := ∫ q, Phk A B Bθ f0 β τ Rc (rT T q.2) q.1 ∂(unif01'.prod (Measure.infinitePi fun _ : ℕ => unif12))

variable {A B Bθ f0 β τ Rc}

/-- **`thm:mgordon`, Step 5**: `chain_u` averaged over `u`. -/
theorem chain_avg {n : ℕ} (hn : 0 < n) (hp : 0 < p) {QL QR : Matrix (Fin k) (Fin k) ℝ} (hQL : QLᵀ = QL)
    (hQR : QRᵀ = QR) (htr : 0 ≤ trace QL) {Lc : IL → Mat n k}
    (hL : ∀ x, OnShell (n : ℝ) QL (Lc x)) (hR : ∀ x, OnShell (p : ℝ) QR (Rc x))
    (hGR : GaussRep A B (n : ℝ) (p : ℝ) QL QR Lc Rc) {K : Fin T → IR → IR → ℝ} (hB : PertCov Bθ K)
    (hβ : 0 < β) (hτ : 0 ≤ τ) :
    ∫ g, Vmm (B *ᵥ g + f0) ∂(gaussPi (N + 1)) - ∫ g, Vmm (A *ᵥ g + f0) ∂(gaussPi (N + 1)) ≤
      2 * (τ / β * (2 * √(2 * log (2 * Fintype.card IR)))) +
      β * n / 2 * trace QL * Sk A B Bθ f0 β τ Rc + epsBM IL IR β 1 := by
  set ν := Measure.infinitePi fun _ : ℕ => unif12
  set D := ∫ g, Vmm (B *ᵥ g + f0) ∂(gaussPi (N + 1)) - ∫ g, Vmm (A *ᵥ g + f0) ∂(gaussPi (N + 1))
  set c0 := 2 * (τ / β * (2 * √(2 * log (2 * Fintype.card IR))))
  set c := β * n / 2 * trace QL
  set e := epsBM IL IR β 1
  set Ψ : (ℕ → ℝ) → ℝ := fun v => ∫ t, Phk A B Bθ f0 β τ Rc (rT T v) t ∂unif01'
  have hae : ∀ᵐ v ∂ν, ∀ θ : Fin T, |rT T v θ| ≤ 3 := by
    have h := ae_unifU T
    rw [← infinitePi_map_fin T] at h
    refine (ae_of_ae_map (continuous_rT T).measurable.aemeasurable h).mono fun v hv θ => ?_
    have := hv θ
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have hpt : ∀ᵐ v ∂ν, D ≤ c0 + c * Ψ v + e := hae.mono fun v hv => by
    have h := chain_u hn hp hQL hQR htr hL hR hGR hB f0 hβ hτ hv
    rw [J_eq] at h
    exact h
  have hc2 : Continuous fun q : (ℕ → ℝ) × ℝ => Phk A B Bθ f0 β τ Rc (rT T q.1) q.2 := by
    have := (continuous_Phk A B Bθ f0 β τ Rc).comp (((continuous_rT T).comp continuous_fst).prodMk continuous_snd)
    exact this
  have hΨc : Continuous Ψ :=
    continuous_integral_bdd (μ := unif01') (X := ℕ → ℝ) (h := fun v t => Phk A B Bθ f0 β τ Rc (rT T v) t) hc2
      (C := hkB Rc) fun v t => abs_Phk_le A B Bθ f0 β τ Rc _ _
  have hΨb : ∀ v, |Ψ v| ≤ hkB Rc := fun v => by
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
      (integrable_const (hkB Rc)) (Filter.Eventually.of_forall fun t => abs_Phk_le A B Bθ f0 β τ Rc _ t)).trans
      (by simp)
  have hΨi : Integrable Ψ ν := integrable_cb hΨc hΨb
  have hRi : Integrable (fun v => c0 + c * Ψ v + e) ν := ((integrable_const c0).add (hΨi.const_mul c)).add
    (integrable_const e)
  have hint := integral_mono_ae (integrable_const D) hRi hpt
  have e1 : ∫ v, (c0 + c * Ψ v + e) ∂ν = c0 + c * ∫ v, Ψ v ∂ν + e := by
    have i1 : Integrable (fun v => c * Ψ v) ν := hΨi.const_mul c
    have i2 : Integrable (fun v => c0 + c * Ψ v) ν := (integrable_const c0).add i1
    rw [integral_add i2 (integrable_const e), integral_add (integrable_const c0) i1, integral_const, integral_const,
      show ∫ v, c * Ψ v ∂ν = c * ∫ v, Ψ v ∂ν from integral_const_mul c Ψ]
    simp
  rw [integral_const, e1] at hint
  simp only [probReal_univ, smul_eq_mul, one_mul] at hint
  have e2 : ∫ v, Ψ v ∂ν = Sk A B Bθ f0 β τ Rc := by
    have hq : Continuous fun q : ℝ × (ℕ → ℝ) => Phk A B Bθ f0 β τ Rc (rT T q.2) q.1 := by
      have := hc2.comp (continuous_snd.prodMk continuous_fst : Continuous fun q : ℝ × (ℕ → ℝ) => (q.2, q.1))
      exact this
    have hi : Integrable (fun q : ℝ × (ℕ → ℝ) => Phk A B Bθ f0 β τ Rc (rT T q.2) q.1) (unif01'.prod ν) :=
      integrable_cb hq fun q => abs_Phk_le A B Bθ f0 β τ Rc _ _
    rw [Sk, integral_prod_symm _ hi]
  rw [← e2]
  exact hint

end Avg

section GGAvg

variable {k p : ℕ} {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL]
  [Nonempty IR] {N N' T : ℕ}

lemma continuous_int_repAvg {X Z S : Type*} [TopologicalSpace X] [FirstCountableTopology X] [TopologicalSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ] [Fintype S]
    (w : X → Z → S → ℝ) (hw : ∀ R, Continuous fun q : X × Z => w q.1 q.2 R) (h0 : ∀ x z R, 0 ≤ w x z R)
    (h1 : ∀ x z R, w x z R ≤ 1) (m : ℕ) (F : (Fin m → S) → ℝ) :
    Continuous fun x => ∫ z, repAvg (w x z) m F ∂μ := by
  refine continuous_integral_bdd (h := fun x z => repAvg (w x z) m F) ?_ (C := ∑ σ : Fin m → S, |F σ|) fun x z => ?_
  · simp only [repAvg]
    exact continuous_finsetSum _ fun σ _ => (continuous_finsetProd _ fun l _ => hw (σ l)).mul continuous_const
  · simp only [repAvg]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
    rw [abs_mul]
    have hp0 : 0 ≤ ∏ l, w x z (σ l) := prod_nonneg fun l _ => h0 x z (σ l)
    have hp1 : ∏ l, w x z (σ l) ≤ 1 := prod_le_one₀ (fun l _ => h0 x z (σ l)) fun l _ => h1 x z (σ l)
    rw [abs_of_nonneg hp0]
    exact mul_le_of_le_one_left (abs_nonneg _) hp1

lemma Gw_le_one (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ)
    (f0 : IL × IR → ℝ) (β τ : ℝ) (u t z R) : Gw A B Bθ f0 β τ u t z R ≤ 1 := by
  have := pw_sum β 1 (Ht A B (fP Bθ f0 β τ u z.2) t z.1)
  exact this ▸ single_le_sum (fun R _ => (pw_pos _ _ _ _).le) (mem_univ R)

lemma continuous_ggDefect_Gw (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ)
    (f0 : IL × IR → ℝ) (β τ : ℝ) (s : ℕ) (Φ : (Fin s → IR) → ℝ) (K : IR → IR → ℝ) :
    Continuous fun q : (Fin T → ℝ) × ℝ =>
      ggDefect (gaussPi (N + 1)) (fun z => Gw A B Bθ f0 β τ q.1 q.2 z) s Φ K := by
  have hc := fun m F => continuous_int_repAvg (μ := (gaussPi (N + 1)).prod (gaussPi (N' + 1)))
    (fun (q : (Fin T → ℝ) × ℝ) z => Gw A B Bθ f0 β τ q.1 q.2 z) (continuous_Gw A B Bθ f0 β τ)
    (fun _ _ _ => (pw_pos _ _ _ _).le) (fun _ _ _ => Gw_le_one A B Bθ f0 β τ _ _ _ _) m F
  show Continuous fun q : (Fin T → ℝ) × ℝ =>
    (∫ z, repAvg (Gw A B Bθ f0 β τ q.1 q.2 z) (s + 1)
      (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K (σ 0) (σ (Fin.last s))) ∂((gaussPi (N + 1)).prod (gaussPi (N' + 1)))) -
    1 / s * (∫ z, repAvg (Gw A B Bθ f0 β τ q.1 q.2 z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)))
      ∂((gaussPi (N + 1)).prod (gaussPi (N' + 1)))) *
      (∫ z, repAvg (Gw A B Bθ f0 β τ q.1 q.2 z) 2 (fun σ => K (σ 0) (σ 1)) ∂((gaussPi (N + 1)).prod (gaussPi (N' + 1)))) -
    1 / s * ∑ ℓ ∈ univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s),
      ∫ z, repAvg (Gw A B Bθ f0 β τ q.1 q.2 z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K (σ 0) (σ ℓ))
        ∂((gaussPi (N + 1)).prod (gaussPi (N' + 1)))
  have hsum : Continuous fun q : (Fin T → ℝ) × ℝ => ∑ ℓ ∈ univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s),
      ∫ z, repAvg (Gw A B Bθ f0 β τ q.1 q.2 z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K (σ 0) (σ ℓ))
        ∂((gaussPi (N + 1)).prod (gaussPi (N' + 1))) :=
    continuous_finsetSum _ fun ℓ _ => hc (s + 1) fun σ => (Φ fun l => σ l.castSucc) * K (σ 0) (σ ℓ)
  exact ((hc _ _).sub ((continuous_const.mul (hc _ _)).mul (hc _ _))).sub (continuous_const.mul hsum)

/-- **`thm:mgordon`, Step 3**: `gg_fixed` averaged over `(t, u) ∼ U[0,1] ⊗ U[1,2]^ℕ`. -/
theorem gg_avg {A B : Matrix (IL × IR) (Fin (N + 1)) ℝ} (hAB : A * Bᵀ = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrow : ∀ x, (A * Aᵀ) x x + (B * Bᵀ) x x ≤ ρ ^ 2) {Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ}
    {K : Fin T → IR → IR → ℝ} (hB : PertCov Bθ K) (f0 : IL × IR → ℝ) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    (θ : Fin T) {s : ℕ} (hs : 2 ≤ s) (Φ : (Fin s → IR) → ℝ) (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    ∫ q, |ggDefect (gaussPi (N + 1)) (fun z => Gw A B Bθ f0 β τ (rT T q.2) q.1 z) s Φ (K θ)|
        ∂(unif01'.prod (Measure.infinitePi fun _ : ℕ => unif12)) ≤
      22 * 2 ^ ((θ : ℕ) + 1) * (1 + √(β * ρ + 2 * τ)) / τ := by
  set ν := Measure.infinitePi fun _ : ℕ => unif12
  set bd := 22 * 2 ^ ((θ : ℕ) + 1) * (1 + √(β * ρ + 2 * τ)) / τ
  have hbd : 0 ≤ bd := by positivity
  set D : (Fin T → ℝ) → ℝ → ℝ := fun u t => |ggDefect (gaussPi (N + 1)) (fun z => Gw A B Bθ f0 β τ u t z) s Φ (K θ)|
  have hDc : Continuous fun q : (Fin T → ℝ) × ℝ => D q.1 q.2 :=
    (continuous_ggDefect_Gw A B Bθ f0 β τ s Φ (K θ)).abs
  show ∫ q, D (rT T q.2) q.1 ∂(unif01'.prod ν) ≤ bd
  by_cases hint : Integrable (fun q : ℝ × (ℕ → ℝ) => D (rT T q.2) q.1) (unif01'.prod ν)
  · rw [integral_prod _ hint]
    have hin : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ v, D (rT T v) t ∂ν ≤ bd := fun t ht => by
      have hcu : Continuous fun u : Fin T → ℝ => D u t := by
        have := hDc.comp (continuous_id.prodMk continuous_const : Continuous fun u : Fin T → ℝ => (u, t))
        exact this
      have hm : ∫ v, D (rT T v) t ∂ν = ∫ u, D u t ∂(unifU T) := by
        rw [← infinitePi_map_fin T, integral_map (continuous_rT T).measurable.aemeasurable
          hcu.aestronglyMeasurable]
      rw [hm]
      exact gg_fixed hAB hρ hrow hB f0 hβ hτ ht θ hs Φ hΦ
    calc ∫ t, ∫ v, D (rT T v) t ∂ν ∂unif01' ≤ ∫ t, bd ∂unif01' :=
          integral_mono_ae hint.integral_prod_left (integrable_const bd)
            ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hin t ht)
      _ = bd := by simp
  · rw [integral_undef hint]; exact hbd

/-- `gg_avg` in the form of the hypothesis of `mgordon_step4`, for the index `i < T` of `θ = (q, r, λ, n)`. -/
theorem gg_slot {QR : Matrix (Fin k) (Fin k) ℝ} (hp : 0 < p) {Rc : IR → Mat p k}
    (hR : ∀ x, OnShell (p : ℝ) QR (Rc x)) {A B : Matrix (IL × IR) (Fin (N + 1)) ℝ} (hAB : A * Bᵀ = 0) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hrow : ∀ x, (A * Aᵀ) x x + (B * Bᵀ) x x ≤ ρ ^ 2) {Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ}
    (hB : PertCov Bθ (fun i => Kslot QR Rc i)) (f0 : IL × IR → ℝ) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    {s : ℕ} (hs : 2 ≤ s) (Φ : (Fin s → Fin s → Matrix (Fin k) (Fin k) ℝ) → ℝ) (hΦ : ∀ w, |Φ w| ≤ 1)
    {q r : ℕ} {lam : Fin r → Fin k → ℚ} {ns : Fin r → ℕ} {i : ℕ} (hi : i < T)
    (hθ : thetaEnum k i = ⟨(q, r), (lam, ns)⟩) :
    ∫ q', |ggDefectOv ((gaussPi (N + 1)).prod (gaussPi (N' + 1)))
        (fun z => Gw A B Bθ f0 β τ (rT T q'.2) q'.1 z) Rc s Φ (covMono q (fun i a => (lam i a : ℝ)) ns)|
        ∂(unif01'.prod (Measure.infinitePi fun _ : ℕ => unif12)) ≤
      |covθ (thetaEnum k i) QR| * (22 * 2 ^ (i + 1) * (1 + √(β * ρ + 2 * τ)) / τ) := by
  set c := if 0 < covθ (thetaEnum k i) QR then covθ (thetaEnum k i) QR else 0
  have hc : |c| ≤ |covθ (thetaEnum k i) QR| := by
    simp only [c]; split_ifs <;> simp
  have hcov : (fun x y : IR => covMono q (fun i a => (lam i a : ℝ)) ns (cg (p : ℝ) (Rc x) (Rc y))) =
      fun x y => c * Kslot QR Rc i x y := by
    funext x y
    have := covθ_eq_Kslot hp hR i x y
    simp only [c]
    rw [← this, hθ]
    rfl
  have e : ∀ q' : ℝ × (ℕ → ℝ), |ggDefectOv ((gaussPi (N + 1)).prod (gaussPi (N' + 1)))
      (fun z => Gw A B Bθ f0 β τ (rT T q'.2) q'.1 z) Rc s Φ (covMono q (fun i a => (lam i a : ℝ)) ns)| =
      |c| * |ggDefect (gaussPi (N + 1)) (fun z => Gw A B Bθ f0 β τ (rT T q'.2) q'.1 z) s
        (fun σ => Φ (fun l l' => cg (p : ℝ) (Rc (σ l)) (Rc (σ l')))) ((fun i : Fin T => Kslot QR Rc i) ⟨i, hi⟩)| :=
    fun q' => by
      rw [ggDefectOv_eq, hcov, ggDefect_const_mul, abs_mul]
  simp_rw [e]
  rw [integral_const_mul]
  have hg := gg_avg hAB hρ hrow hB f0 hβ hτ ⟨i, hi⟩ hs (fun σ => Φ (fun l l' => cg (p : ℝ) (Rc (σ l)) (Rc (σ l'))))
    (fun σ => hΦ _)
  exact mul_le_mul hc hg (integral_nonneg fun _ => abs_nonneg _) (abs_nonneg _)

end GGAvg

section Rates

/-- `a = n^{1/8}`. -/
def a8 (x : ℝ) : ℝ := √(√(√x))

lemma a8_sq4 {x : ℝ} (hx : 0 ≤ x) : a8 x ^ 4 = √x := by
  have h1 : a8 x ^ 2 = √(√x) := Real.sq_sqrt (by positivity)
  have h2 : √(√x) ^ 2 = √x := Real.sq_sqrt (by positivity)
  calc a8 x ^ 4 = (a8 x ^ 2) ^ 2 := by ring
    _ = √x := by rw [h1, h2]

lemma a8_sq8 {x : ℝ} (hx : 0 ≤ x) : a8 x ^ 8 = x := by
  calc a8 x ^ 8 = (a8 x ^ 4) ^ 2 := by ring
    _ = x := by rw [a8_sq4 hx, Real.sq_sqrt hx]

lemma one_le_a8 {x : ℝ} (hx : 1 ≤ x) : 1 ≤ a8 x := by
  unfold a8; exact Real.one_le_sqrt.2 (Real.one_le_sqrt.2 (Real.one_le_sqrt.2 hx))

lemma tendsto_a8 : Tendsto a8 atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop)

/-- The rate of `lem:gg`: `(1 + √(βρ + 2τ))/τ ≤ (1 + √(βc + 2))/a` for `ρ = c a⁴`, `τ = a³`, `a ≥ 1`. -/
lemma gg_rate {a β c : ℝ} (ha : 1 ≤ a) (hβ : 0 ≤ β) (hc : 0 ≤ c) :
    (1 + √(β * (a ^ 4 * c) + 2 * a ^ 3)) / a ^ 3 ≤ (1 + √(β * c + 2)) / a := by
  have ha0 : 0 < a := by linarith
  have h34 : a ^ 3 ≤ a ^ 4 := pow_le_pow_right₀ ha (by norm_num)
  have hs : √(β * (a ^ 4 * c) + 2 * a ^ 3) ≤ √(β * c + 2) * a ^ 2 := by
    rw [show √(β * c + 2) * a ^ 2 = √((β * c + 2) * (a ^ 2) ^ 2) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hβ hc])
  have h1 : 1 ≤ a ^ 2 := one_le_pow₀ ha
  rw [div_le_div_iff₀ (by positivity) ha0]
  have : (1 + √(β * (a ^ 4 * c) + 2 * a ^ 3)) * a ≤ (1 + √(β * c + 2)) * a ^ 3 := by
    have hK := Real.sqrt_nonneg (β * c + 2)
    nlinarith [mul_le_mul_of_nonneg_right hs ha0.le]
  exact this

/-- On the shells, the row norms are `(AAᵀ)ₓₓ + (BBᵀ)ₓₓ = 3n ⟨Q_L, Q_R⟩_F`. -/
lemma rows_shell {IL IR : Type*} [Fintype IL] [Fintype IR] {N n p k : ℕ} (hp : 0 < p)
    {QL QR : Matrix (Fin k) (Fin k) ℝ} {Lc : IL → Mat n k} {Rc : IR → Mat p k}
    (hL : ∀ x, OnShell (n : ℝ) QL (Lc x)) (hR : ∀ x, OnShell (p : ℝ) QR (Rc x))
    {A B : Matrix (IL × IR) (Fin (N + 1)) ℝ} (hGR : GaussRep A B (n : ℝ) (p : ℝ) QL QR Lc Rc) (x : IL × IR) :
    (A * Aᵀ) x x + (B * Bᵀ) x x = 3 * n * frob QL QR := by
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [hGR.covZ, hGR.covPsi, hL x.1, hR x.2, frob_smul_left, frob_smul_right, frob_smul_right, frob_comm QR QL]
  field_simp
  ring

end Rates

section QuantJ

/-- **`thm:mgordon` at a fixed size**: nets, the perturbed `thm:rsb`, and the averages over `u` and `t`. -/
theorem quant_j {n p k : ℕ} (hn : 0 < n) (hp : 0 < p) {QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ}
    (hQL : QLᵀ = QL) (hQR : QRᵀ = QR) (htr : 0 ≤ trace QL)
    {SL : Set (Mat n k)} {SR : Set (Mat p k)} (hL : ∀ L ∈ SL, OnShell (n : ℝ) QL L)
    (hR : ∀ R ∈ SR, OnShell (p : ℝ) QR R) (hL0 : SL.Nonempty) (hR0 : SR.Nonempty)
    {f : Mat n k → Mat p k → ℝ} {Mf : ℝ} (hBf : ∀ L ∈ SL, ∀ R ∈ SR, |f L R| ≤ Mf)
    {ϖ : ℝ → ℝ} (hϖ : Monotone ϖ) (hf : ModCont ϖ SL SR f) {δ : ℝ} (hδ0 : 0 ≤ δ)
    {NL : Finset (Mat n k)} {NR : Finset (Mat p k)} [Nonempty NL] [Nonempty NR] (hNL : ↑NL ⊆ SL)
    (hNR : ↑NR ⊆ SR)
    (hNLc : ∀ L ∈ SL, ∃ L' ∈ NL, √(frob (L - L') (L - L')) / √(n : ℝ) ≤ δ)
    (hNRc : ∀ R ∈ SR, ∃ R' ∈ NR, √(frob (R - R') (R - R')) / √(p : ℝ) ≤ δ)
    {N : ℕ} {A B : Matrix (NL × NR) (Fin (N + 1)) ℝ}
    (hGR : GaussRep A B (n : ℝ) (p : ℝ) QL QR (fun x : NL => x.1) (fun y : NR => y.1))
    (hEV : ∀ t : ℝ, EVc Ah Bh (NL : Set (Mat n k)) (NR : Set (Mat p k)) f t =
        ∫ g, Vmm (Ht A B (fun x : NL × NR => f x.1.1 x.2.1) t g) ∂(gaussPi (N + 1)))
    {N' T : ℕ} {Bθ : Fin T → Matrix NR (Fin (N' + 1)) ℝ} {K : Fin T → NR → NR → ℝ} (hB : PertCov Bθ K)
    {β τ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) :
    EVc Ah Bh SL SR f 0 - EVc Ah Bh SL SR f 1 ≤
      2 * (δ * (√(n : ℝ) * (√((32 * gm 1 + 1) * (n + p)) * (√(trace QR) + √(trace QL)) +
        √(p * k + 1) * √(frob Ah Ah) + √(n * k + 1) * √(frob Bh Bh))) + n * ϖ δ) +
      2 * (τ / β * (2 * √(2 * log (2 * Fintype.card NR)))) +
      β * n / 2 * trace QL * Sk A B Bθ (fun x : NL × NR => f x.1.1 x.2.1) β τ (fun y : NR => y.1) +
      epsBM NL NR β 1 := by
  have hNL0 : (NL : Set (Mat n k)).Nonempty := by
    obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty NL); exact ⟨x, hx⟩
  have hNR0 : (NR : Set (Mat p k)).Nonempty := by
    obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty NR); exact ⟨x, hx⟩
  have hc0 := EVc_net_le (Ah := Ah) (Bh := Bh) hn hp hL hR hL0 hR0 hBf hϖ hf hNL hNR hNL0 hNR0 hNLc hNRc hδ0
    (t := 0) ⟨le_rfl, zero_le_one⟩
  have hc1 := EVc_net_le (Ah := Ah) (Bh := Bh) hn hp hL hR hL0 hR0 hBf hϖ hf hNL hNR hNL0 hNR0 hNLc hNRc hδ0
    (t := 1) ⟨zero_le_one, le_rfl⟩
  have h0' : (fun g => Vmm (Ht A B (fun x : NL × NR => f x.1.1 x.2.1) 0 g)) =
      fun g => Vmm (B *ᵥ g + fun x : NL × NR => f x.1.1 x.2.1) := by
    ext g; simp [Ht]
  have h1' : (fun g => Vmm (Ht A B (fun x : NL × NR => f x.1.1 x.2.1) 1 g)) =
      fun g => Vmm (A *ᵥ g + fun x : NL × NR => f x.1.1 x.2.1) := by
    ext g; simp [Ht]
  have hch := chain_avg (A := A) (B := B) (Bθ := Bθ) (f0 := fun x : NL × NR => f x.1.1 x.2.1)
    (Rc := fun y : NR => y.1) hn hp hQL hQR htr (fun x => hL x.1 (hNL x.2)) (fun y => hR y.1 (hNR y.2)) hGR hB hβ hτ
  have e0 : ∫ g, Vmm (Ht A B (fun x : NL × NR => f x.1.1 x.2.1) 0 g) ∂(gaussPi (N + 1)) =
      ∫ g, Vmm (B *ᵥ g + fun x : NL × NR => f x.1.1 x.2.1) ∂(gaussPi (N + 1)) := by rw [h0']
  have e1 : ∫ g, Vmm (Ht A B (fun x : NL × NR => f x.1.1 x.2.1) 1 g) ∂(gaussPi (N + 1)) =
      ∫ g, Vmm (A *ᵥ g + fun x : NL × NR => f x.1.1 x.2.1) ∂(gaussPi (N + 1)) := by rw [h1']
  rw [hEV 0, e0] at hc0
  rw [hEV 1, e1] at hc1
  have a0 := (abs_le.1 hc0).2
  have a1 := (abs_le.1 hc1).1
  linarith

/-- `E_n ≤ n C_m` once `p ≤ (1/α + 1) n`. -/
lemma En_le {n p k : ℕ} {α : ℝ} (hα : 0 < α) (hn : 1 ≤ (n : ℝ)) (hpn : (p : ℝ) ≤ (1 / α + 1) * n)
    {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    √(n : ℝ) * (√((32 * gm 1 + 1) * (n + p)) * X + √(p * k + 1) * Y + √(n * k + 1) * Z) ≤
      n * (√((32 * gm 1 + 1) * (2 + 1 / α)) * X + √((1 / α + 1) * k + 1) * Y + √(k + 1) * Z) := by
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hg : 0 ≤ 32 * gm 1 + 1 := by
    have : 0 ≤ gm 1 := gm_nonneg 1
    linarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0
  have key : ∀ {a b : ℝ}, 0 ≤ b → a ≤ n * b → √a ≤ √(n : ℝ) * √b := fun {a b} hb h => by
    rw [← Real.sqrt_mul hn0]; exact Real.sqrt_le_sqrt h
  have h1 := key (a := (32 * gm 1 + 1) * (n + p)) (b := (32 * gm 1 + 1) * (2 + 1 / α)) (by positivity) (by
    have : (n : ℝ) + p ≤ n * (2 + 1 / α) := by nlinarith
    nlinarith)
  have h2 := key (a := p * k + 1) (b := (1 / α + 1) * k + 1) (by positivity) (by nlinarith)
  have h3 := key (a := n * k + 1) (b := k + 1) (by positivity) (by nlinarith)
  have hs := Real.sqrt_nonneg (n : ℝ)
  calc √(n : ℝ) * (√((32 * gm 1 + 1) * (n + p)) * X + √(p * k + 1) * Y + √(n * k + 1) * Z)
      ≤ √(n : ℝ) * (√(n : ℝ) * √((32 * gm 1 + 1) * (2 + 1 / α)) * X +
          √(n : ℝ) * √((1 / α + 1) * k + 1) * Y + √(n : ℝ) * √(k + 1) * Z) := by
        refine mul_le_mul_of_nonneg_left ?_ hs
        have := mul_le_mul_of_nonneg_right h1 hX
        have := mul_le_mul_of_nonneg_right h2 hY
        have := mul_le_mul_of_nonneg_right h3 hZ
        linarith
    _ = (√(n : ℝ) * √(n : ℝ)) * (√((32 * gm 1 + 1) * (2 + 1 / α)) * X + √((1 / α + 1) * k + 1) * Y +
          √(k + 1) * Z) := by ring
    _ = _ := by rw [hsq]

/-- A bound for `f` on the shell sets from its values on the nets and its modulus. -/
lemma f_bdd_net {n p k : ℕ} {SL : Set (Mat n k)} {SR : Set (Mat p k)} {ϖ : ℝ → ℝ} (hϖ : Monotone ϖ)
    {f : Mat n k → Mat p k → ℝ} (hf : ModCont ϖ SL SR f) {δ : ℝ}
    {NL : Finset (Mat n k)} {NR : Finset (Mat p k)} (hNL : ↑NL ⊆ SL) (hNR : ↑NR ⊆ SR)
    (hNLc : ∀ L ∈ SL, ∃ L' ∈ NL, √(frob (L - L') (L - L')) / √(n : ℝ) ≤ δ)
    (hNRc : ∀ R ∈ SR, ∃ R' ∈ NR, √(frob (R - R') (R - R')) / √(p : ℝ) ≤ δ) :
    ∀ L ∈ SL, ∀ R ∈ SR, |f L R| ≤ (∑ L' ∈ NL, ∑ R' ∈ NR, |f L' R'|) + n * ϖ (2 * δ) := by
  intro L hL R hR
  obtain ⟨L', hL', hdL⟩ := hNLc L hL
  obtain ⟨R', hR', hdR⟩ := hNRc R hR
  have hd : dLR L L' R R' ≤ 2 * δ := by unfold dLR; linarith
  have h1 := hf L hL L' (hNL hL') R hR R' (hNR hR')
  have h2 : (n : ℝ) * ϖ (dLR L L' R R') ≤ n * ϖ (2 * δ) :=
    mul_le_mul_of_nonneg_left (hϖ hd) (Nat.cast_nonneg n)
  have h3 : |f L' R'| ≤ ∑ L' ∈ NL, ∑ R' ∈ NR, |f L' R'| :=
    (single_le_sum (f := fun R'' => |f L' R''|) (fun _ _ => abs_nonneg _) hR').trans
      (single_le_sum (f := fun L'' => ∑ R'' ∈ NR, |f L'' R''|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hL')
  have := abs_sub_abs_le_abs_sub (f L R) (f L' R')
  linarith

end QuantJ

section Final

set_option maxHeartbeats 1000000 in
/-- **`thm:mgordon`, the quantitative final display**: there is `C` (depending on `k`, `α`, `Q`) such that, for
any non-decreasing non-negative `ϖ` (no limit at `0` needed), every `β ≥ 1` and `δ ∈ (0,1)`,
`liminf_n (E V₁ − E V₀)/n ≥ −k log(C/δ)(1/β + 1/(αβ)) − 2(Cδ + ϖ(δ))`.

Proof (`sec:mgordon-proof`): `δ`-nets of the shell sets (`net_exists`, `EVc_net_le`, `EVc_net_eq`); on the nets the
perturbed `thm:rsb` with `m = 1`, `τ = n^{3/8}` and slots `T = j` (`exists_pert`, `chain_avg`); `lem:gg` for the
perturbed outer measure (`gg_slot`) feeds `mgordon_step4`, which kills the skew term; the entropy and the
perturbation give the remaining terms. -/
theorem mgordon_quant (hsync : SyncFact) {k : ℕ} {α : ℝ} {QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ}
    {n p : ℕ → ℕ} {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)}
    (hS : ShellSeq k α QL QR Ah Bh n p SL SR) :
    ∃ C > 0, ∀ (ϖ : ℝ → ℝ), Monotone ϖ → (∀ x, 0 ≤ ϖ x) →
      ∀ f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ, (∀ j, ModCont ϖ (SL j) (SR j) (f j)) →
      ∀ β ≥ (1 : ℝ), ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ j in atTop,
        -(k * log (C / δ) * (1 / β + 1 / (α * β)) + 2 * (C * δ + ϖ δ)) - ε ≤
          (EVc Ah Bh (SL j) (SR j) (f j) 1 - EVc Ah Bh (SL j) (SR j) (f j) 0) / n j := by
  obtain ⟨CL, hCL, hnetL⟩ := net_exists k QL
  obtain ⟨CR, hCR, hnetR⟩ := net_exists k QR
  have hα := hS.hα
  set Cm : ℝ := √((32 * gm 1 + 1) * (2 + 1 / α)) * (√(trace QR) + √(trace QL)) +
    √((1 / α + 1) * k + 1) * √(frob Ah Ah) + √(k + 1) * √(frob Bh Bh)
  set C : ℝ := max (max CL CR) (max Cm 1)
  have hC1 : 1 ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨C, by linarith, ?_⟩
  intro ϖ hϖm hϖ0 f hf β hβ δ hδ ε hε
  have hβ0 : 0 < β := by linarith
  have hδ0 : 0 < δ := hδ.1
  have hQLt : QLᵀ = QL := by
    have := hS.hQL.1; rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hQRt : QRᵀ = QR := by
    have := hS.hQR.1; rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have htr : 0 ≤ trace QL := hS.hQL.posSemidef.trace_nonneg
  set Lg := log (C / δ)
  have hLg : 0 ≤ Lg := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith [hδ.2])
  -- nets
  have hnets : ∀ j, ∃ (NL : Finset (Mat (n j) k)) (NR : Finset (Mat (p j) k)), ↑NL ⊆ SL j ∧ ↑NR ⊆ SR j ∧
      (NL.card : ℝ) ≤ (CL / δ) ^ (n j * k) ∧ (NR.card : ℝ) ≤ (CR / δ) ^ (p j * k) ∧
      (∀ L ∈ SL j, ∃ L' ∈ NL, √(frob (L - L') (L - L')) / √(n j : ℝ) ≤ δ) ∧
      (∀ R ∈ SR j, ∃ R' ∈ NR, √(frob (R - R') (R - R')) / √(p j : ℝ) ≤ δ) := fun j => by
    obtain ⟨NL, h1, h2, h3⟩ := hnetL (n j) (hS.hpos j).1 (SL j) (hS.shL j) δ hδ
    obtain ⟨NR, h1', h2', h3'⟩ := hnetR (p j) (hS.hpos j).2 (SR j) (hS.shR j) δ hδ
    exact ⟨NL, NR, h1, h1', h2, h2', h3, h3'⟩
  choose NL NR hNL hNR hcardL hcardR hcovL hcovR using hnets
  have hneL : ∀ j, Nonempty (NL j) := fun j => by
    obtain ⟨L, hL⟩ := hS.neL j; obtain ⟨L', h', -⟩ := hcovL j L hL; exact ⟨⟨L', h'⟩⟩
  have hneR : ∀ j, Nonempty (NR j) := fun j => by
    obtain ⟨R, hR⟩ := hS.neR j; obtain ⟨R', h', -⟩ := hcovR j R hR; exact ⟨⟨R', h'⟩⟩
  have hrep := fun j => EVc_net_eq (hS.hpos j).1 (hS.hpos j).2 hS.hAh hS.hBh (NL j) (NR j) (f j)
  choose N A B hGR hEV using hrep
  have hpert := fun j => exists_pert (QR := QR) (hS.hpos j).2 (Rc := fun y : NR j => y.1)
    (fun y => hS.shR j y.1 (hNR j y.2)) j
  choose N' Bθ hB using hpert
  -- scales: `a = n^{1/8}`, `τ = a³`, `ρ = a⁴ √(3|⟨Q_L,Q_R⟩|)`
  have hn1 : ∀ j, (1 : ℝ) ≤ n j := fun j => by exact_mod_cast (hS.hpos j).1
  set aj : ℕ → ℝ := fun j => a8 (n j)
  have ha1 : ∀ j, 1 ≤ aj j := fun j => one_le_a8 (hn1 j)
  set τ : ℕ → ℝ := fun j => aj j ^ 3
  have hτ : ∀ j, 0 < τ j := fun j => by have := ha1 j; simp only [τ]; positivity
  set cF : ℝ := √(3 * |frob QL QR|)
  set ρ : ℕ → ℝ := fun j => aj j ^ 4 * cF
  have hρ : ∀ j, 0 ≤ ρ j := fun j => by have := ha1 j; simp only [ρ]; positivity
  have hrow : ∀ j (x : NL j × NR j), (A j * (A j)ᵀ) x x + (B j * (B j)ᵀ) x x ≤ ρ j ^ 2 := fun j x => by
    rw [rows_shell (Lc := fun y : NL j => y.1) (Rc := fun y : NR j => y.1) (hS.hpos j).2
      (fun y => hS.shL j y.1 (hNL j y.2)) (fun y => hS.shR j y.1 (hNR j y.2)) (hGR j) x]
    have e : ρ j ^ 2 = aj j ^ 8 * cF ^ 2 := by simp only [ρ]; ring
    rw [e, a8_sq8 (by linarith [hn1 j]), Real.sq_sqrt (by positivity)]
    nlinarith [le_abs_self (frob QL QR), hn1 j]
  set f0 : ∀ j, NL j × NR j → ℝ := fun j x => f j x.1.1 x.2.1
  set ν := Measure.infinitePi fun _ : ℕ => unif12
  set G : ∀ j, ℝ × (ℕ → ℝ) → (Fin (N j + 1) → ℝ) × (Fin (N' j + 1) → ℝ) → NR j → ℝ :=
    fun j q z R => Gw (A j) (B j) (Bθ j) (f0 j) β (τ j) (rT j q.2) q.1 z R
  have hp_tend : Tendsto p atTop atTop := by
    have h1 : ∀ᶠ j in atTop, (n j : ℝ) / p j ≤ 2 * α :=
      ((tendsto_order.1 hS.hnp).2 (2 * α) (by linarith)).mono fun j hj => hj.le
    have h2 : Tendsto (fun j => (n j : ℝ) / (2 * α)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hS.hn).atTop_div_const (by linarith)
    refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' atTop (h1.mono fun j hj => ?_) h2)
    have hp0 : (0 : ℝ) < p j := by exact_mod_cast (hS.hpos j).2
    rw [div_le_iff₀ hp0] at hj
    rw [div_le_iff₀ (by linarith)]
    linarith
  have ha_tend : Tendsto aj atTop atTop := tendsto_a8.comp (tendsto_natCast_atTop_atTop.comp hS.hn)
  have hinv : ∀ K : ℝ, Tendsto (fun j => K / aj j) atTop (𝓝 0) := fun K =>
    tendsto_const_nhds.div_atTop ha_tend
  -- Step 4: the skew term vanishes
  have hGm : ∀ j x, Measurable fun z : (ℝ × (ℕ → ℝ)) × ((Fin (N j + 1) → ℝ) × (Fin (N' j + 1) → ℝ)) =>
      G j z.1 z.2 x := fun j x => by
    have hc := continuous_Gw (A j) (B j) (Bθ j) (f0 j) β (τ j) x
    have hemb : Continuous fun z : (ℝ × (ℕ → ℝ)) × ((Fin (N j + 1) → ℝ) × (Fin (N' j + 1) → ℝ)) =>
        ((rT j z.1.2, z.1.1), z.2) :=
      (((continuous_rT j).comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_fst.comp continuous_fst)).prodMk continuous_snd
    exact (hc.comp hemb).measurable
  have hG0 : ∀ j u ω x, 0 ≤ G j u ω x := fun j u ω x => (pw_pos _ _ _ _).le
  have hG1 : ∀ j u ω, ∑ x, G j u ω x = 1 := fun j u ω => pw_sum _ _ _
  have hgg : ∀ s, 2 ≤ s → ∀ Φ : (Fin s → Fin s → Matrix (Fin k) (Fin k) ℝ) → ℝ, Continuous Φ →
      (∀ w, |Φ w| ≤ 1) → ∀ (q r : ℕ) (lam : Fin r → Fin k → ℚ) (ns : Fin r → ℕ), (∀ j a, |lam j a| ≤ 1) →
        Tendsto (fun j => ∫ u, |ggDefectOv ((gaussPi (N j + 1)).prod (gaussPi (N' j + 1))) (G j u)
          (fun y : NR j => y.1) s Φ (covMono q (fun i a => (lam i a : ℝ)) ns)| ∂(unif01'.prod ν))
          atTop (𝓝 0) := by
    intro s hs Φ _ hΦ q r lam ns _
    obtain ⟨i, hi⟩ := thetaEnum_surj k ⟨(q, r), (lam, ns)⟩
    set K : ℝ := |covθ (thetaEnum k i) QR| * (22 * 2 ^ (i + 1) * (1 + √(β * cF + 2)))
    refine squeeze_zero' (Filter.Eventually.of_forall fun j => integral_nonneg fun _ => abs_nonneg _) ?_ (hinv K)
    filter_upwards [eventually_gt_atTop i] with j hj
    have h1 := gg_slot (hS.hpos j).2 (fun y : NR j => hS.shR j y.1 (hNR j y.2)) (hGR j).indep (hρ j) (hrow j)
      (hB j) (f0 j) hβ0 (hτ j) hs Φ hΦ hj hi
    refine h1.trans ?_
    have hr := gg_rate (ha1 j) hβ0.le (Real.sqrt_nonneg (3 * |frob QL QR|))
    have e : 22 * 2 ^ (i + 1) * (1 + √(β * ρ j + 2 * τ j)) / τ j =
        22 * 2 ^ (i + 1) * ((1 + √(β * (aj j ^ 4 * cF) + 2 * aj j ^ 3)) / aj j ^ 3) := by
      simp only [ρ, τ]; ring
    rw [e]
    have e2 : K / aj j = |covθ (thetaEnum k i) QR| * (22 * 2 ^ (i + 1) * ((1 + √(β * cF + 2)) / aj j)) := by
      simp only [K]; ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity)) (abs_nonneg _)
  have hSk := mgordon_step4 hsync hS.hQR p hp_tend (fun j => NR j) (fun j y => y.1)
    (fun j y => hS.shR j y.1 (hNR j y.2)) (fun j => (Fin (N j + 1) → ℝ) × (Fin (N' j + 1) → ℝ))
    (fun j => (gaussPi (N j + 1)).prod (gaussPi (N' j + 1))) (unif01'.prod ν) G hGm hG0 hG1 hgg
  have hSk' : Tendsto (fun j => β / 2 * trace QL *
      Sk (A j) (B j) (Bθ j) (f0 j) β (τ j) (fun y : NR j => y.1)) atTop (𝓝 0) := by
    have := hSk.const_mul (β / 2 * trace QL)
    rw [mul_zero] at this
    exact this
  -- the eventual bounds
  set x0 : ℝ := k * Lg / β
  have hx0 : 0 ≤ x0 := by positivity
  set η : ℝ := min 1 (ε / (3 * (x0 + 1)))
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηx : η * x0 ≤ ε / 3 := by
    have h1 : η ≤ ε / (3 * (x0 + 1)) := min_le_right _ _
    calc η * x0 ≤ ε / (3 * (x0 + 1)) * x0 := mul_le_mul_of_nonneg_right h1 hx0
      _ ≤ ε / (3 * (x0 + 1)) * (x0 + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 3 := by field_simp
  have E1 : ∀ᶠ j in atTop, (p j : ℝ) / n j ≤ 1 / α + η := by
    have h := hS.hnp.inv₀ hα.ne'
    refine ((tendsto_order.1 h).2 (α⁻¹ + η) (by linarith)).mono fun j hj => ?_
    rw [inv_div] at hj; rw [one_div]; exact hj.le
  have E2 : ∀ᶠ j in atTop, β / 2 * trace QL * Sk (A j) (B j) (Bθ j) (f0 j) β (τ j) (fun y : NR j => y.1) < ε / 3 :=
    (tendsto_order.1 hSk').2 _ (by positivity)
  set W : ℝ := 2 + 2 * ((1 / α + 1) * k * Lg)
  have E3 : ∀ᶠ j in atTop, 4 * √W / β / aj j < ε / 3 := (tendsto_order.1 (hinv (4 * √W / β))).2 _ (by positivity)
  filter_upwards [E1, E2, E3] with j hj1 hj2 hj3
  haveI := hneL j
  haveI := hneR j
  have hnr : (0 : ℝ) < n j := by linarith [hn1 j]
  have hpn : (p j : ℝ) ≤ (1 / α + η) * n j := by rwa [div_le_iff₀ hnr] at hj1
  have hpn1 : (p j : ℝ) ≤ (1 / α + 1) * n j :=
    hpn.trans (mul_le_mul_of_nonneg_right (by linarith) hnr.le)
  have hq := quant_j (hS.hpos j).1 (hS.hpos j).2 hQLt hQRt htr (hS.shL j) (hS.shR j) (hS.neL j) (hS.neR j)
    (f_bdd_net hϖm (hf j) (hNL j) (hNR j) (hcovL j) (hcovR j)) hϖm (hf j) hδ0.le (hNL j) (hNR j) (hcovL j)
    (hcovR j) (hGR j) (hEV j) (hB j) hβ0 (hτ j).le
  -- B1: the net term
  have hEn := En_le (k := k) hα (hn1 j) hpn1 (X := √(trace QR) + √(trace QL)) (Y := √(frob Ah Ah))
    (Z := √(frob Bh Bh)) (by positivity) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hCm : Cm ≤ C := le_max_of_le_right (le_max_left _ _)
  have B1 : δ * (√(n j : ℝ) * (√((32 * gm 1 + 1) * (n j + p j)) * (√(trace QR) + √(trace QL)) +
      √(p j * k + 1) * √(frob Ah Ah) + √(n j * k + 1) * √(frob Bh Bh))) ≤ n j * (C * δ) := by
    have h := mul_le_mul_of_nonneg_left (hEn.trans (mul_le_mul_of_nonneg_left hCm hnr.le)) hδ0.le
    linarith
  -- card bounds
  have hlogL : log (NL j).card ≤ n j * k * Lg := by
    have hc : (0 : ℝ) < (NL j).card := by exact_mod_cast Finset.card_pos.2 (Finset.nonempty_coe_sort.1 (hneL j))
    have h1 := Real.log_le_log hc (hcardL j)
    rw [Real.log_pow] at h1
    have h2 : log (CL / δ) ≤ Lg := Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (le_max_of_le_left (le_max_left _ _)) hδ0.le)
    push_cast at h1
    nlinarith [Nat.cast_nonneg (α := ℝ) (n j), Nat.cast_nonneg (α := ℝ) k, mul_nonneg (Nat.cast_nonneg (α := ℝ) (n j)) (Nat.cast_nonneg (α := ℝ) k)]
  have hlogR : log (NR j).card ≤ p j * k * Lg := by
    have hc : (0 : ℝ) < (NR j).card := by exact_mod_cast Finset.card_pos.2 (Finset.nonempty_coe_sort.1 (hneR j))
    have h1 := Real.log_le_log hc (hcardR j)
    rw [Real.log_pow] at h1
    have h2 : log (CR / δ) ≤ Lg := Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) hδ0.le)
    push_cast at h1
    nlinarith [Nat.cast_nonneg (α := ℝ) (p j), Nat.cast_nonneg (α := ℝ) k, mul_nonneg (Nat.cast_nonneg (α := ℝ) (p j)) (Nat.cast_nonneg (α := ℝ) k)]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkL : 0 ≤ (k : ℝ) * Lg := mul_nonneg hk0 hLg
  -- B4: the entropy term
  have B4 : epsBM (NL j) (NR j) β 1 ≤ n j * (k * Lg * (1 / β + 1 / (α * β)) + ε / 3) := by
    simp only [epsBM, Fintype.card_coe, mul_one]
    have h1 : log (NR j).card ≤ (1 / α + η) * n j * k * Lg := by
      refine hlogR.trans ?_
      have := mul_le_mul_of_nonneg_right hpn hkL
      linarith
    have e : n j * (k * Lg * (1 / β + 1 / (α * β)) + ε / 3) =
        n j * k * Lg / β + (1 / α) * n j * k * Lg / β + n j * (ε / 3) := by field_simp
    rw [e, ← add_div]
    have h2 : (log (NL j).card + log (NR j).card) / β ≤ (n j * k * Lg + (1 / α + η) * n j * k * Lg) / β :=
      div_le_div_of_nonneg_right (by linarith) hβ0.le
    refine h2.trans ?_
    have h3 : η * (n j * k * Lg) / β ≤ n j * (ε / 3) := by
      have : η * (n j * k * Lg) / β = n j * (η * x0) := by simp only [x0]; ring
      rw [this]; exact mul_le_mul_of_nonneg_left hηx hnr.le
    have e2 : (n j * k * Lg + (1 / α + η) * n j * k * Lg) / β =
        n j * k * Lg / β + 1 / α * n j * k * Lg / β + η * (n j * k * Lg) / β := by ring
    rw [e2]; linarith
  -- B3: the skew term
  have B3 : β * n j / 2 * trace QL * Sk (A j) (B j) (Bθ j) (f0 j) β (τ j) (fun y : NR j => y.1) ≤
      n j * (ε / 3) := by
    have e : β * n j / 2 * trace QL * Sk (A j) (B j) (Bθ j) (f0 j) β (τ j) (fun y : NR j => y.1) =
        n j * (β / 2 * trace QL * Sk (A j) (B j) (Bθ j) (f0 j) β (τ j) (fun y : NR j => y.1)) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left hj2.le hnr.le
  -- B2: the perturbation term
  have B2 : 2 * (τ j / β * (2 * √(2 * log (2 * Fintype.card (NR j))))) ≤ n j * (ε / 3) := by
    have hc : (0 : ℝ) < (NR j).card := by exact_mod_cast Finset.card_pos.2 (Finset.nonempty_coe_sort.1 (hneR j))
    rw [Fintype.card_coe, Real.log_mul two_ne_zero hc.ne']
    have hl2 : log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2); linarith
    have hW : 2 * (log 2 + log (NR j).card) ≤ W * n j := by
      have h1 : (p j : ℝ) * k * Lg ≤ (1 / α + 1) * k * Lg * n j := by
        have := mul_le_mul_of_nonneg_right hpn1 hkL; linarith
      have h2 : (1 / α + 1) * k * Lg * n j ≥ 0 := by positivity
      simp only [W]; nlinarith [hn1 j]
    have hs : √(2 * (log 2 + log (NR j).card)) ≤ √W * aj j ^ 4 := by
      rw [a8_sq4 hnr.le, ← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hW
    have ha := ha1 j
    have ha0 : 0 < aj j := by linarith
    have h8 : (n j : ℝ) = aj j ^ 8 := (a8_sq8 hnr.le).symm
    have h3 : 4 * √W / β < aj j * (ε / 3) := by have := (div_lt_iff₀ ha0).1 hj3; linarith
    calc 2 * (τ j / β * (2 * √(2 * (log 2 + log (NR j).card))))
        ≤ 2 * (τ j / β * (2 * (√W * aj j ^ 4))) := by
          have : 0 ≤ τ j / β := by have := hτ j; positivity
          gcongr
      _ = aj j ^ 7 * (4 * √W / β) := by simp only [τ]; ring
      _ ≤ aj j ^ 7 * (aj j * (ε / 3)) := mul_le_mul_of_nonneg_left h3.le (by positivity)
      _ = n j * (ε / 3) := by rw [h8]; ring
  -- conclusion
  have hϖ0' := hϖ0 δ
  rw [le_div_iff₀ hnr]
  linarith [hq, B1, B2, B3, B4]

end Final


/-- **`thm:mgordon`** (with `fact:sync` as the hypothesis `hsync`), from `mgordon_quant`:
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

end FrozenCGMT.Static
