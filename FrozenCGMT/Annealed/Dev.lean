/-
**`thm:main`, first display, in `L²` over the row inputs and the Gaussian variables**: for every `s ∈ [0,1]`,

  `E |Γ_{L,R}(x_s) − Q|² + E |χ_{L,R}(H_s⁻¹) − χ⁰|² ≤ C/n`   (`dev_ann`, `eχ_ann`, `eΔ_ann`),

where `E` includes the row inputs. The quenched theorem has a constant `e^K` with `K` depending on
`S(w) = n⁻¹‖∇f_w(0)‖²`, so it is used on the event `S ≤ 2 E S + 1`. Off this event `1 + S ≤ 2(S − E S)`, and the
deviations are at most `C(1 + S)² ≤ 4C(S − E S)²`, whose mean is `O(1/n)`. So only `E‖∇f(0;ξ)‖⁴ < ∞` is needed.
All moments of `Z_s = 1 + ‖x_s‖/√n` are in `Zk_ann`.
-/
import FrozenCGMT.Annealed.RowAvg
import FrozenCGMT.Frozen.ObsSmooth

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts fro)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Annealed

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "W" => (ι → ΞL) × (κ → ΞR)
local notation "θs" => Frozen.Core.thS

/-- `‖g(ξ, 0)‖²`. -/
noncomputable def g0sq {Ξ : Type*} [TopologicalSpace Ξ] (G : RowSide Ξ K) (ξ : Ξ) : ℝ := ‖G.g ξ 0‖ ^ 2

lemma g0sq_nonneg {Ξ : Type*} [TopologicalSpace Ξ] (G : RowSide Ξ K) (ξ : Ξ) : 0 ≤ g0sq G ξ := sq_nonneg _

lemma continuous_g0sq {Ξ : Type*} [TopologicalSpace Ξ] (G : RowSide Ξ K) : Continuous (g0sq G) :=
  (G.hcont.comp (continuous_id.prodMk continuous_const)).norm.pow 2

/-- `S(w) = n⁻¹‖∇f_w(0)‖²`. -/
noncomputable abbrev Sg (FL : RowSide ΞL K) (FR : RowSide ΞR K) (w : W) : ℝ := RS (g0sq FL) (g0sq FR) w

lemma Sg_nonneg (w : W) : 0 ≤ Sg FL FR w := RS_nonneg (g0sq_nonneg FL) (g0sq_nonneg FR) w

/-- `‖∇f_w(0)‖ = √S √n`. -/
lemma gf0_Sg (F : IIDFam Q FL FR Λ N) (w : W) {c : ℝ} (hc : Sg FL FR w ≤ c) :
    ‖(F.m w).gf 0‖ ≤ Real.sqrt c * Real.sqrt nR := by
  have hn := nR_pos Q
  have hc0 : 0 ≤ c := (Sg_nonneg w).trans hc
  refine gf0_of_rows Q (F.RI w) (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt hc0]
  have e : ∑ i, ‖FL.g (w.1 i) 0‖ ^ 2 + ∑ j, ‖FR.g (w.2 j) 0‖ ^ 2 = Sg FL FR w * nR := by
    simp only [Sg, RS, g0sq]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hc hn.le

/-- `t₀ = tr Q_R + tr Q_L`. -/
noncomputable def t0 (F : IIDFam Q FL FR Λ N) : ℝ := trace F.C₀.QR + trace F.C₀.QL

lemma t0_bound (F : IIDFam Q FL FR Λ N) (w : W) : Tv (F.m w).nv ≤ t0 F * nR := by
  rw [Tv_eq (F.C w) (Q := Q), F.hQR w, F.hQL w, mul_comm]; rfl

lemma t0_nonneg (F : IIDFam Q FL FR Λ N) : 0 ≤ t0 F := by
  have hn := nR_pos Q
  have e := Tv_eq F.C₀ (Q := Q)
  have h := Tv_nonneg F.m₀.nv
  rw [e] at h
  exact nonneg_of_mul_nonneg_right h hn

/-! ### Moments of `Z` -/

/-- The constant of `Zk_quenched`. -/
noncomputable def cZ (F : IIDFam Q FL FR Λ N) (k : ℕ) : ℝ :=
  2 ^ (2 * k) * (2 ^ (2 * k) * (1 + (1 / F.m₀.μ) ^ (2 * k)) + (1 / F.m₀.μ) ^ (2 * k) * (oddFact k * t0 F ^ k))

lemma cZ_nonneg (F : IIDFam Q FL FR Λ N) (k : ℕ) : 0 ≤ cZ F k := by
  have := F.m₀.hμ; have := oddFact_nonneg k; have := t0_nonneg F
  unfold cZ; positivity

lemma add_pow_even_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ k ≤ (2 * b) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 2 ^ k * b ^ k := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · calc (a + b) ^ k ≤ (2 * a) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 2 ^ k * a ^ k := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- **`lem:apriori` for every row input**: `E_g Z_s^{2k} ≤ C_k (1 + S(w)^k)`. -/
theorem Zk_quenched (F : IIDFam Q FL FR Λ N) (k : ℕ) (w : W) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, (1 + ‖(F.m w).X (θs s g)‖ / Q.s) ^ (2 * k) ∂(gaussPi (N + 1)) ≤ cZ F k * (1 + Sg FL FR w ^ k) := by
  have hn := nR_pos Q
  have hμ := F.m₀.hμ
  have hS := Sg_nonneg (FL := FL) (FR := FR) w
  have ht := t0_nonneg F
  have ho := oddFact_nonneg k
  refine ((F.m w).aprioriK k hn (Real.sqrt_nonneg _) (gf0_Sg F w le_rfl) (t0_bound F w) hs).trans ?_
  rw [F.lin.hμ w]
  set S := Sg FL FR w
  set B := (1 / F.m₀.μ) ^ (2 * k) with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 : (1 + Real.sqrt S / F.m₀.μ) ^ (2 * k) ≤ 2 ^ (2 * k) * (1 + B * S ^ k) := by
    refine (add_pow_even_le zero_le_one (by positivity) (2 * k)).trans (le_of_eq ?_)
    rw [one_pow, div_eq_mul_one_div, mul_pow, ← hB, pow_mul (Real.sqrt S), Real.sq_sqrt hS, mul_comm B]
  have hSk : 0 ≤ S ^ k := pow_nonneg hS _
  have hT : 0 ≤ oddFact k * t0 F ^ k := by positivity
  unfold Frozen.Model.Mk cZ
  rw [← hB, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hP : (0:ℝ) ≤ 2 ^ (2 * k) := by positivity
  nlinarith [mul_nonneg hP hSk, mul_nonneg (mul_nonneg hP hB0) hSk, mul_nonneg hB0 hT,
    mul_nonneg (mul_nonneg hB0 hT) hSk, mul_nonneg hP hB0]

lemma cont_XS (F : IIDFam Q FL FR Λ N) (s : ℝ) :
    Continuous fun p : W × (Fin (N + 1) → ℝ) => (F.m p.1).X (θs s p.2) :=
  F.continuous_X.comp (continuous_fst.prodMk ((continuous_thS s).comp continuous_snd))

lemma cont_entS (F : IIDFam Q FL FR Λ N) (i : Fin 4 × K × K) (s : ℝ) :
    Continuous fun p : W × (Fin (N + 1) → ℝ) => ent (F.m p.1) i (θs s p.2) := by
  have h1 : Continuous fun p : W × (Fin (N + 1) → ℝ) => (p.1, (θs s p.2 : Frozen.Par N)) :=
    continuous_fst.prodMk ((continuous_thS s).comp continuous_snd)
  have h2 := (F.continuous_ent i).comp h1
  exact h2

variable (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

/-- The annealed law: row inputs and Gaussian variables. -/
noncomputable abbrev PA (ι κ : Type*) [Fintype ι] [Fintype κ] (PL : Measure ΞL) (PR : Measure ΞR) (N : ℕ) :
    Measure (((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ)) := (PW ι κ PL PR).prod (gaussPi (N + 1))

/-- The annealed moment constant of order `2k`. -/
noncomputable def MZ (F : IIDFam Q FL FR Λ N) (k : ℕ) : ℝ :=
  cZ F k * (1 + RSk PL PR Q.α (g0sq FL) (g0sq FR) k)

/-- **`lem:apriori`, annealed, every order.** -/
theorem Zk_ann (F : IIDFam Q FL FR Λ N) (k : ℕ) (hL : Integrable (fun ξ => g0sq FL ξ ^ k) PL)
    (hR : Integrable (fun ς => g0sq FR ς ^ k) PR) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun p : W × (Fin (N + 1) → ℝ) => (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ (2 * k)) (PA ι κ PL PR N) ∧
      ∫ p, (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ (2 * k) ∂(PA ι κ PL PR N) ≤ MZ PL PR F k := by
  have hs0 := Q.s_pos
  obtain ⟨i1, e1⟩ := RS_moment (ι := ι) (κ := κ) PL PR Q (g0sq_nonneg FL) (g0sq_nonneg FR)
    (continuous_g0sq FL).aestronglyMeasurable (continuous_g0sq FR).aestronglyMeasurable k hL hR
  have hc : Continuous fun p : W × (Fin (N + 1) → ℝ) => (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ (2 * k) :=
    (continuous_const.add ((cont_XS F s).norm.div_const _)).pow _
  have hb : Integrable (fun w : W => cZ F k * (1 + Sg FL FR w ^ k)) (PW ι κ PL PR) :=
    ((integrable_const _).add i1).const_mul _
  obtain ⟨h1, h2⟩ := prod_bound (P := PW ι κ PL PR) (ν := gaussPi (N + 1)) hc.aestronglyMeasurable
    (fun p => by positivity)
    (fun w => ((F.m w).pg_Zk nR s _).integrable ((F.m w).cont_Zk nR s _).aestronglyMeasurable) hb
    (fun w => Zk_quenched F k w hs)
  refine ⟨h1, h2.trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) i1]
  refine mul_le_mul_of_nonneg_left ?_ (cZ_nonneg F k)
  simpa using e1

/-! ### The deviations -/

/-- The mean of `S`. -/
noncomputable def mS (Q : Consts ι κ) (FL : RowSide ΞL K) (FR : RowSide ΞR K) : ℝ :=
  RSm PL PR Q.α (g0sq FL) (g0sq FR)

/-- The truncation level `c₀ = (2 E S + 1)^{1/2}`. -/
noncomputable def cT (Q : Consts ι κ) (FL : RowSide ΞL K) (FR : RowSide ΞR K) : ℝ :=
  Real.sqrt (2 * mS PL PR Q FL FR + 1)

lemma mS_nonneg (Q : Consts ι κ) : 0 ≤ mS PL PR Q FL FR :=
  add_nonneg (integral_nonneg (g0sq_nonneg FL))
    (mul_nonneg (inv_nonneg.2 Q.hα.le) (integral_nonneg (g0sq_nonneg FR)))

/-- The constant in front of `(1 + S)²` in the crude bound. -/
noncomputable def cD (F : IIDFam Q FL FR Λ N) (i : Fin 4 × K × K) : ℝ :=
  (2 * (1 + Q.α + F.m₀.μ⁻¹) ^ 2 + 2 * tgt F.C₀ i ^ 2) * cZ F 2

lemma cD_nonneg (F : IIDFam Q FL FR Λ N) (i : Fin 4 × K × K) : 0 ≤ cD F i :=
  mul_nonneg (by positivity) (cZ_nonneg F 2)

/-- **The crude bound, for every row input.** -/
theorem dev_crude (F : IIDFam Q FL FR Λ N) (i : Fin 4 × K × K) (w : W) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, (ent (F.m w) i (θs s g) - tgt F.C₀ i) ^ 2 ∂(gaussPi (N + 1)) ≤ cD F i * (1 + Sg FL FR w) ^ 2 := by
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have hα := Q.hα
  have hμ := F.m₀.hμ
  have hS := Sg_nonneg (FL := FL) (FR := FR) w
  set c := 2 * (1 + Q.α + F.m₀.μ⁻¹) ^ 2 + 2 * tgt F.C₀ i ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ g, (ent (F.m w) i (θs s g) - tgt F.C₀ i) ^ 2 ≤
      c * (1 + ‖(F.m w).X (θs s g)‖ / Q.s) ^ (2 * 2) := fun g => by
    have h := Ridge.abs_ent_le' (m := F.m w) Q i (θs s g)
    rw [F.lin.hμ w] at h
    set x := ‖(F.m w).X (θs s g)‖
    set Z := 1 + x / Q.s
    have hx : 0 ≤ x / Q.s := div_nonneg (norm_nonneg _) hs0.le
    have hZ : 1 ≤ Z := by simp only [Z]; linarith
    have hZ2 : 1 ≤ Z ^ 2 := one_le_pow₀ hZ
    have hxz : nR⁻¹ * x ^ 2 ≤ Z ^ 2 := by
      have : nR⁻¹ * x ^ 2 = (x / Q.s) ^ 2 := by rw [div_pow, Q.s_sq]; field_simp
      rw [this]
      exact pow_le_pow_left₀ hx (by simp only [Z]; linarith) 2
    have hi : 0 < F.m₀.μ⁻¹ := inv_pos.2 hμ
    have h2 : |ent (F.m w) i (θs s g)| ≤ (1 + Q.α + F.m₀.μ⁻¹) * Z ^ 2 := by
      refine h.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hxz (by positivity : 0 ≤ 1 + Q.α),
        mul_le_mul_of_nonneg_left hZ2 hi.le]
    have h3 : ent (F.m w) i (θs s g) ^ 2 ≤ (1 + Q.α + F.m₀.μ⁻¹) ^ 2 * Z ^ (2 * 2) := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans (le_of_eq ?_)
      rw [mul_pow, ← pow_mul]
    have h4 : tgt F.C₀ i ^ 2 ≤ tgt F.C₀ i ^ 2 * Z ^ (2 * 2) :=
      le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hZ)
    have h5 := sq_nonneg (ent (F.m w) i (θs s g) + tgt F.C₀ i)
    have e6 : c * Z ^ (2 * 2) = 2 * ((1 + Q.α + F.m₀.μ⁻¹) ^ 2 * Z ^ (2 * 2)) + 2 * (tgt F.C₀ i ^ 2 * Z ^ (2 * 2)) := by
      rw [hc]; ring
    rw [e6]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h3 zero_le_two)
      (mul_le_mul_of_nonneg_left h4 zero_le_two))
    nlinarith [h5]
  refine (integral_mono (int_ent_sq (m := F.m w) s i _)
    ((((F.m w).pg_Zk nR s (2 * 2)).integrable ((F.m w).cont_Zk nR s (2 * 2)).aestronglyMeasurable).const_mul c)
    hpt).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (Zk_quenched F 2 w hs) hc0).trans ?_
  rw [cD, ← hc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (cZ_nonneg F 2)) hc0
  nlinarith

/-- **The bound for every row input** by integrable quantities of size `1/n`. -/
theorem dev_quenched [Nonempty K] (F : IIDFam Q FL FR Λ N) (fp : PopFP F.C₀ Q FL FR PL PR)
    (i : Fin 4 × K × K) (w : W) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, (ent (F.m w) i (θs s g) - tgt F.C₀ i) ^ 2 ∂(gaussPi (N + 1)) ≤
      Vc F.C₀ Q (cT PL PR Q FL FR) / nR +
        2 * Real.exp (Kbc F.C₀ Q K (cT PL PR Q FL FR)) ^ 2 * (Sβ F PL PR w ^ 2 + nR⁻¹) +
        4 * cD F i * (Sg FL FR w - mS PL PR Q FL FR) ^ 2 := by
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have hm := mS_nonneg (FL := FL) (FR := FR) PL PR Q
  have hc₀ : 0 ≤ cT PL PR Q FL FR := Real.sqrt_nonneg _
  have hV := Vc_nonneg F.C₀ Q hc₀
  have hD := cD_nonneg F i
  have hS := Sg_nonneg (FL := FL) (FR := FR) w
  have hβ0 := Sβ_nonneg F PL PR w
  rcases le_or_gt (Sg FL FR w) (2 * mS PL PR Q FL FR + 1) with hg | hb
  · have hf0 := gf0_Sg F w hg
    have hstart : ‖βv (F.C w) 0‖ ≤ (Sβ F PL PR w * Q.s) * Q.s⁻¹ := by
      rw [mul_inv_cancel_right₀ hs0.ne']; exact beta0_Sβ F fp w
    have hB := hB_of_start (F.H w) hc₀ hf0 (by positivity) hstart s hs
    rw [F.Kbc_eq] at hB
    have hv := var_ent (F.H w) (g4_of_coords (F.H w)) hc₀ hf0 hs i
    have hv' : ∫ g, ent (F.m w) i (θs s g) ^ 2 ∂(gaussPi (N + 1)) -
        (∫ g, ent (F.m w) i (θs s g) ∂(gaussPi (N + 1))) ^ 2 ≤ Vc F.C₀ Q (cT PL PR Q FL FR) / nR := by
      rw [← F.Vc_eq w]; exact hv
    rw [sq_dev (int_ent s i) (int_ent_sq' s i), ← F.tgt_eq w, ← βv_ent]
    set e := Real.exp (Kbc F.C₀ Q K (cT PL PR Q FL FR))
    have he : 0 < e := Real.exp_pos _
    have hsi : 0 < Q.s⁻¹ := inv_pos.2 hs0
    have hβ : |βv (F.C w) s i| ≤ e * (Sβ F PL PR w + Q.s⁻¹) := by
      have h1 := norm_le_pi_norm (βv (F.C w) s) i
      rw [Real.norm_eq_abs] at h1
      have e1 : (1 + Sβ F PL PR w * Q.s) * e * Q.s⁻¹ = e * (Sβ F PL PR w + Q.s⁻¹) := by field_simp; ring
      rw [e1] at hB
      linarith
    have hβ2 : βv (F.C w) s i ^ 2 ≤ 2 * e ^ 2 * (Sβ F PL PR w ^ 2 + nR⁻¹) := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) hβ 2).trans ?_
      rw [← sq_s_inv Q, mul_pow]
      nlinarith [mul_nonneg (sq_nonneg e) (sq_nonneg (Sβ F PL PR w - Q.s⁻¹))]
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hD) (sq_nonneg (Sg FL FR w - mS PL PR Q FL FR))
    linarith
  · refine (dev_crude F i w hs).trans ?_
    have h1 : 1 + Sg FL FR w ≤ 2 * (Sg FL FR w - mS PL PR Q FL FR) := by linarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    have h3 := mul_le_mul_of_nonneg_left h2 hD
    have h4 : 0 ≤ Vc F.C₀ Q (cT PL PR Q FL FR) / nR := by positivity
    have h5 : 0 ≤ 2 * Real.exp (Kbc F.C₀ Q K (cT PL PR Q FL FR)) ^ 2 * (Sβ F PL PR w ^ 2 + nR⁻¹) := by
      positivity
    nlinarith

/-- `E S_β² ≤ V_β'/n`: the constant. -/
noncomputable def VB (F : IIDFam Q FL FR Λ N) : ℝ :=
  Fintype.card K ^ 2 * ∑ a, ∑ b, 4 * (variance (YQ FL F.C₀.QR a b) PL + variance (Yχ FL F.C₀.QR a b) PL +
    (Q.α * variance (YQ FR (Q.α • F.C₀.QL) a b) PR + Q.α * variance (Yχ FR (Q.α • F.C₀.QL) a b) PR))

theorem Sβ_sq [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR) :
    Integrable (fun w => Sβ F PL PR w ^ 2) (PW ι κ PL PR) ∧
      ∫ w, Sβ F PL PR w ^ 2 ∂(PW ι κ PL PR) ≤ VB PL PR F / nR := by
  have hn := nR_pos Q
  have hL : ∀ {Y : ΞL → ℝ}, MemLp Y 2 PL →
      Integrable (fun w : W => devLi PL Y w.1 ^ 2) (PW ι κ PL PR) ∧
      ∫ w : W, devLi PL Y w.1 ^ 2 ∂(PW ι κ PL PR) = variance Y PL / nR := fun {Y} hY => by
    obtain ⟨i, e⟩ := avg_sq_dev (τ := ι) PL hY
    simp only [devLi, sq_abs]
    refine ⟨i.comp_fst _, ?_⟩
    rw [integral_fun_fst (f := fun ξ : ι → ΞL => (nR⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂PL) ^ 2)]
    simpa using e
  have hR : ∀ {Y : ΞR → ℝ}, MemLp Y 2 PR →
      Integrable (fun w : W => devRi PR Y w.2 ^ 2) (PW ι κ PL PR) ∧
      ∫ w : W, devRi PR Y w.2 ^ 2 ∂(PW ι κ PL PR) = Q.α * variance Y PR / nR := fun {Y} hY => by
    obtain ⟨i, e⟩ := avg_sq_dev (τ := κ) PR hY
    simp only [devRi, sq_abs]
    refine ⟨i.comp_snd _, ?_⟩
    rw [integral_fun_snd (f := fun ξ : κ → ΞR => (pR⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂PR) ^ 2)]
    have hp := pR_pos Q
    have hα := Q.hα
    have e2 : variance Y PR / pR = Q.α * variance Y PR / nR := by rw [Q.hnp]; field_simp
    rw [← e2]; simpa using e
  have q1 := fun a b => hL (memLp_YQ FL F.C₀.QR PL hg4L a b)
  have q2 := fun a b => hL (memLp_Yχ FL F.C₀.QR PL a b)
  have q3 := fun a b => hR (memLp_YQ FR (Q.α • F.C₀.QL) PR hg4R a b)
  have q4 := fun a b => hR (memLp_Yχ FR (Q.α • F.C₀.QL) PR a b)
  set T : K → K → W → ℝ := fun a b w => 4 * (devLi PL (YQ FL F.C₀.QR a b) w.1 ^ 2 +
    devLi PL (Yχ FL F.C₀.QR a b) w.1 ^ 2 + (devRi PR (YQ FR (Q.α • F.C₀.QL) a b) w.2 ^ 2 +
      devRi PR (Yχ FR (Q.α • F.C₀.QL) a b) w.2 ^ 2)) with hT
  have hTi : ∀ a b, Integrable (T a b) (PW ι κ PL PR) := fun a b =>
    (((q1 a b).1.add (q2 a b).1).add ((q3 a b).1.add (q4 a b).1)).const_mul 4
  have hTe : ∀ a b, ∫ w, T a b w ∂(PW ι κ PL PR) = 4 * (variance (YQ FL F.C₀.QR a b) PL +
      variance (Yχ FL F.C₀.QR a b) PL + (Q.α * variance (YQ FR (Q.α • F.C₀.QL) a b) PR +
        Q.α * variance (Yχ FR (Q.α • F.C₀.QL) a b) PR)) / nR := fun a b => by
    have j1 : Integrable (fun w : W => devLi PL (YQ FL F.C₀.QR a b) w.1 ^ 2 +
      devLi PL (Yχ FL F.C₀.QR a b) w.1 ^ 2) (PW ι κ PL PR) := (q1 a b).1.add (q2 a b).1
    have j2 : Integrable (fun w : W => devRi PR (YQ FR (Q.α • F.C₀.QL) a b) w.2 ^ 2 +
      devRi PR (Yχ FR (Q.α • F.C₀.QL) a b) w.2 ^ 2) (PW ι κ PL PR) := (q3 a b).1.add (q4 a b).1
    simp only [hT]
    rw [integral_const_mul, integral_add j1 j2, integral_add (q1 a b).1 (q2 a b).1,
      integral_add (q3 a b).1 (q4 a b).1, (q1 a b).2, (q2 a b).2, (q3 a b).2, (q4 a b).2]
    ring
  have hpt : ∀ w, Sβ F PL PR w ^ 2 ≤ Fintype.card K ^ 2 * ∑ a, ∑ b, T a b w := fun w => by
    have h1 : Sβ F PL PR w ^ 2 ≤ Fintype.card K * ∑ a, (∑ b, tβ F PL PR w a b) ^ 2 :=
      sq_sum_le_card fun a => ∑ b, tβ F PL PR w a b
    have h2 : ∀ a, (∑ b, tβ F PL PR w a b) ^ 2 ≤ Fintype.card K * ∑ b, T a b w := fun a => by
      refine (sq_sum_le_card fun b => tβ F PL PR w a b).trans
        (mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => ?_) (by positivity))
      simp only [tβ, hT]
      set x := devLi PL (YQ FL F.C₀.QR a b) w.1
      set y := devLi PL (Yχ FL F.C₀.QR a b) w.1
      set z := devRi PR (YQ FR (Q.α • F.C₀.QL) a b) w.2
      set u := devRi PR (Yχ FR (Q.α • F.C₀.QL) a b) w.2
      nlinarith [sq_nonneg (x - y), sq_nonneg (z - u), sq_nonneg (x - z), sq_nonneg (x - u), sq_nonneg (y - z),
        sq_nonneg (y - u)]
    calc _ ≤ Fintype.card K * ∑ a, (∑ b, tβ F PL PR w a b) ^ 2 := h1
      _ ≤ Fintype.card K * ∑ a, (Fintype.card K * ∑ b, T a b w) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => h2 a) (by positivity)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hsum : Integrable (fun w => ∑ a, ∑ b, T a b w) (PW ι κ PL PR) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hTi a b
  have hi : Integrable (fun w => Sβ F PL PR w ^ 2) (PW ι κ PL PR) :=
    (hsum.const_mul _).mono' ((Sβ_int F PL PR hg4L hg4R).aestronglyMeasurable.pow 2)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt w)
  refine ⟨hi, (integral_mono hi (hsum.const_mul _) hpt).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hTi a b, VB,
    mul_div_assoc, Finset.sum_div]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hTi a b, Finset.sum_div]
  exact sum_congr rfl fun b _ => hTe a b

/-- The constant of `dev_ann`. -/
noncomputable def CE (F : IIDFam Q FL FR Λ N) (i : Fin 4 × K × K) : ℝ :=
  Vc F.C₀ Q (cT PL PR Q FL FR) + 2 * Real.exp (Kbc F.C₀ Q K (cT PL PR Q FL FR)) ^ 2 * (VB PL PR F + 1) +
    4 * cD F i * (2 * (variance (g0sq FL) PL + Q.α⁻¹ * variance (g0sq FR) PR))

/-- **`thm:main`, first display, annealed and in `L²`**: each entry of `Γ_{L,R}(x_s)`, `χ_{L,R}(H_s⁻¹)` satisfies
`E (entry − target)² ≤ C/n`, for every `s ∈ [0,1]`, with `E` over the row inputs and the Gaussian variables. -/
theorem dev_ann [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (i : Fin 4 × K × K) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun p : W × (Fin (N + 1) → ℝ) => (ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) ^ 2)
        (PA ι κ PL PR N) ∧
      ∫ p, (ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) ^ 2 ∂(PA ι κ PL PR N) ≤ CE PL PR F i / nR := by
  have hn := nR_pos Q
  obtain ⟨i1, e1⟩ := Sβ_sq PL PR F hg4L hg4R
  obtain ⟨i2, e2⟩ := RS_var (ι := ι) (κ := κ) PL PR Q (memLp_gsq FL PL hg4L) (memLp_gsq FR PR hg4R)
  set e := Real.exp (Kbc F.C₀ Q K (cT PL PR Q FL FR))
  have j1 : Integrable (fun w => 2 * e ^ 2 * (Sβ F PL PR w ^ 2 + nR⁻¹)) (PW ι κ PL PR) :=
    (i1.add (integrable_const _)).const_mul _
  have j2 : Integrable (fun w => 4 * cD F i * (Sg FL FR w - mS PL PR Q FL FR) ^ 2) (PW ι κ PL PR) :=
    i2.const_mul _
  have j0 : Integrable (fun w => Vc F.C₀ Q (cT PL PR Q FL FR) / nR + 2 * e ^ 2 * (Sβ F PL PR w ^ 2 + nR⁻¹))
      (PW ι κ PL PR) := (integrable_const _).add j1
  obtain ⟨h1, h2⟩ := prod_bound (P := PW ι κ PL PR) (ν := gaussPi (N + 1))
    (((cont_entS F i s).sub continuous_const).pow 2).aestronglyMeasurable (fun p => sq_nonneg _)
    (fun w => int_ent_sq (m := F.m w) s i _) (j0.add j2) (fun w => dev_quenched PL PR F fp i w hs)
  refine ⟨h1, h2.trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add j0 j2, integral_add (integrable_const _) j1, integral_const_mul, integral_const_mul,
    integral_add i1 (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  have hD := cD_nonneg F i
  have k1 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ 2 * e ^ 2)
  have k2 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 4 * cD F i)
  have hfin : CE PL PR F i / nR = Vc F.C₀ Q (cT PL PR Q FL FR) / nR +
      2 * e ^ 2 * (VB PL PR F / nR + nR⁻¹) +
      4 * cD F i * (2 * (variance (g0sq FL) PL + Q.α⁻¹ * variance (g0sq FR) PR) / nR) := by
    unfold CE; ring
  rw [hfin]
  have k2' : 4 * cD F i * ∫ w, (Sg FL FR w - mS PL PR Q FL FR) ^ 2 ∂(PW ι κ PL PR) ≤
    4 * cD F i * (2 * (variance (g0sq FL) PL + Q.α⁻¹ * variance (g0sq FR) PR) / nR) := k2
  linarith

/-! ### The norms `‖δχ‖` and `‖Δ‖` -/

/-- The constant of `eχ_ann`, `eΔ_ann`. -/
noncomputable def CD (F : IIDFam Q FL FR Λ N) : ℝ := 2 * (1 + Q.α ^ 2) * ∑ i, CE PL PR F i

lemma dev_D [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (j₁ j₂ : Fin 4) {D : W × (Fin (N + 1) → ℝ) → ℝ}
    (hD : ∀ p, D p = fro (fun a b => ent (F.m p.1) (j₁, a, b) (θs s p.2) - tgt F.C₀ (j₁, a, b)) +
      nR / pR * fro (fun a b => ent (F.m p.1) (j₂, a, b) (θs s p.2) - tgt F.C₀ (j₂, a, b)))
    (hDc : Continuous D) :
    Integrable (fun p => D p ^ 2) (PA ι κ PL PR N) ∧ ∫ p, D p ^ 2 ∂(PA ι κ PL PR N) ≤ CD PL PR F / nR := by
  set dv : Fin 4 × K × K → W × (Fin (N + 1) → ℝ) → ℝ := fun i p =>
    (ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) ^ 2 with hdv
  have hi := fun i => dev_ann PL PR F fp hg4L hg4R i hs
  have hpt : ∀ p, D p ^ 2 ≤ 2 * (1 + Q.α ^ 2) * ∑ i, dv i p := fun p => by
    rw [hD, np_eq Q]
    set A := fro (fun a b => ent (F.m p.1) (j₁, a, b) (θs s p.2) - tgt F.C₀ (j₁, a, b))
    set B := fro (fun a b => ent (F.m p.1) (j₂, a, b) (θs s p.2) - tgt F.C₀ (j₂, a, b))
    have hsum : ∀ j : Fin 4, ∑ a, ∑ b, dv (j, a, b) p ≤ ∑ i, dv i p := fun j => by
      rw [Fintype.sum_prod_type (f := fun i => dv i p)]
      simp only [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun j => ∑ a, ∑ b, dv (j, a, b) p)
        (fun j _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)
    have hA : A ^ 2 ≤ ∑ i, dv i p := by
      refine le_trans (le_of_eq ?_) (hsum j₁)
      simp only [A, fro, Est.froSq, dv]; exact Real.sq_sqrt (by positivity)
    have hB : B ^ 2 ≤ ∑ i, dv i p := by
      refine le_trans (le_of_eq ?_) (hsum j₂)
      simp only [B, fro, Est.froSq, dv]; exact Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (A - Q.α * B), mul_le_mul_of_nonneg_left hB (sq_nonneg Q.α)]
  have hs' : Integrable (fun p => 2 * (1 + Q.α ^ 2) * ∑ i, dv i p) (PA ι κ PL PR N) :=
    (integrable_finsetSum _ fun i _ => (hi i).1).const_mul _
  have hDi : Integrable (fun p => D p ^ 2) (PA ι κ PL PR N) :=
    hs'.mono' (hDc.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt p)
  refine ⟨hDi, (integral_mono hDi hs' hpt).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (hi i).1, CD, mul_div_assoc, Finset.sum_div]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hi i).2) (by positivity)

lemma cont_GS (F : IIDFam Q FL FR Λ N) (s : ℝ) :
    Continuous fun p : W × (Fin (N + 1) → ℝ) => Gm (ι := ι) (κ := κ) (K := K) (F.m p.1) (θs s p.2) := by
  have h1 : Continuous fun p : W × (Fin (N + 1) → ℝ) => (p.1, (θs s p.2 : Frozen.Par N)) :=
    continuous_fst.prodMk ((continuous_thS s).comp continuous_snd)
  have h2 := continuous_mat.comp (F.continuous_HiX.comp h1)
  exact h2

/-- `‖δχ‖` in terms of `F.C₀`. -/
lemma eχ_eq (F : IIDFam Q FL FR Λ N) (w : W) (G : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ) :
    eχ (F.C w) G = eχ F.C₀ G := by simp only [eχ, dχR, dχL, F.hχL w, F.hχR w]

lemma eΔ_eq (F : IIDFam Q FL FR Λ N) (w : W) (x : (ι ⊕ κ) × K → ℝ) :
    eΔ (F.C w) x = eΔ F.C₀ x := by simp only [eΔ, dΓR, dΓL, F.hQL w, F.hQR w]

theorem eχ_ann [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun p : W × (Fin (N + 1) → ℝ) => eχ F.C₀ (Gm (F.m p.1) (θs s p.2)) ^ 2) (PA ι κ PL PR N) ∧
      ∫ p, eχ F.C₀ (Gm (F.m p.1) (θs s p.2)) ^ 2 ∂(PA ι κ PL PR N) ≤ CD PL PR F / nR :=
  dev_D PL PR F fp hg4L hg4R hs 3 2 (fun p => rfl) ((continuous_eχ F.C₀).comp (cont_GS F s))

theorem eΔ_ann [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun p : W × (Fin (N + 1) → ℝ) => eΔ F.C₀ (ofLp ((F.m p.1).X (θs s p.2))) ^ 2)
        (PA ι κ PL PR N) ∧
      ∫ p, eΔ F.C₀ (ofLp ((F.m p.1).X (θs s p.2))) ^ 2 ∂(PA ι κ PL PR N) ≤ CD PL PR F / nR :=
  dev_D PL PR F fp hg4L hg4R hs 1 0 (fun p => rfl)
    ((continuous_eΔ F.C₀).comp ((PiLp.continuous_ofLp 2 _).comp (cont_XS F s)))

end FrozenCGMT.Annealed
