/-
**Moments of the operator norm of a Gaussian matrix, for every `n` and `p`.**

* `opnorm_tail_le`: for every `t ≥ 0`, `P(∃ unit v, t < ‖Gv‖) ≤ 2 P(t/2 < ‖g‖ + ‖h‖)`, with `g ∈ ℝ^p`, `h ∈ ℝ^n`
  standard Gaussian. This is Slepian's inequality (`slepian_net`) on `1/4`-nets. The extra variable `γ` of
  `slepian_net` is removed by the symmetry `γ ↦ -γ`, which gives the factor 2.
* `opnorm_moment`: `E‖G‖^{2q} ≤ 2·16^q·c_q (n^q + p^q)` for `q ≥ 1`, with `c_q = E γ^{2q}` (layer cake and Jensen).
  For `X = G/√p` and `n = αp` this bounds `E‖X‖^{2q}` by `2·16^q·c_q (α^q + 1)`.
-/
import FrozenCGMT.Gaussian.OpNorm

open MeasureTheory ProbabilityTheory Real Finset Matrix Filter Topology Metric

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

variable {n p : ℕ}

/-! ### Symmetry in the last coordinate -/

/-- `x ↦ x` with the sign of the last coordinate changed. -/
def flipLast {D : ℕ} (x : Fin (D + 1) → ℝ) : Fin (D + 1) → ℝ :=
  fun i => if i = Fin.last D then -x i else x i

lemma mp_flipLast (D : ℕ) : MeasurePreserving (flipLast (D := D)) (gaussPi (D + 1)) (gaussPi (D + 1)) := by
  have h : ∀ i : Fin (D + 1), MeasurePreserving (fun t : ℝ => if i = Fin.last D then -t else t)
      (gaussianReal 0 1) (gaussianReal 0 1) := fun i => by
    by_cases hi : i = Fin.last D
    · simp only [hi, if_true]
      exact ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    · simp only [hi, if_false]
      exact MeasurePreserving.id _
  exact measurePreserving_pi _ _ h

lemma flipLast_last {D : ℕ} (x : Fin (D + 1) → ℝ) : flipLast x (Fin.last D) = -x (Fin.last D) := by
  simp [flipLast]

lemma bil_flipLast (x : Fin (n * p + p + n + 1) → ℝ) (u : Fin n → ℝ) (v : Fin p → ℝ) :
    bil (flipLast x) u v = bil x u v := by
  have : ∀ i j, flipLast x (iG i j) = x (iG (n := n) (p := p) i j) := fun i j => by
    have h : (iG i j : Fin (n * p + p + n + 1)) ≠ Fin.last _ := (Fin.castSucc_lt_last _).ne
    simp [flipLast, h]
  simp [bil, this]

lemma measurable_bil (u : Fin n → ℝ) (v : Fin p → ℝ) :
    Measurable fun x : Fin (n * p + p + n + 1) → ℝ => bil x u v := by
  unfold bil; fun_prop

/-- `P(∃a, c < u_aᵀGv_a) ≤ 2 P(∃a, c < u_aᵀGv_a + γ)`. -/
lemma drop_last {m : ℕ} (u : Fin m → Fin n → ℝ) (v : Fin m → Fin p → ℝ) (c : ℝ) :
    (gaussPi (n * p + p + n + 1)).real {x | ∃ a, c < bil x (u a) (v a)} ≤
      2 * (gaussPi (n * p + p + n + 1)).real {x | ∃ a, c < bil x (u a) (v a) + x (Fin.last _)} := by
  set μ := gaussPi (n * p + p + n + 1)
  set S : Set (Fin (n * p + p + n + 1) → ℝ) := {x | ∃ a, c < bil x (u a) (v a) + x (Fin.last _)} with hS
  have hSm : MeasurableSet S := by
    have : S = ⋃ a, {x | c < bil x (u a) (v a) + x (Fin.last _)} := by
      ext x; simp [hS]
    rw [this]
    exact MeasurableSet.iUnion fun a =>
      measurableSet_lt measurable_const ((measurable_bil _ _).add (measurable_pi_apply _))
  have hsub : {x | ∃ a, c < bil x (u a) (v a)} ⊆ S ∪ flipLast ⁻¹' S := by
    rintro x ⟨a, ha⟩
    rcases le_total 0 (x (Fin.last _)) with h | h
    · exact Or.inl ⟨a, by linarith⟩
    · exact Or.inr ⟨a, by rw [bil_flipLast, flipLast_last]; linarith⟩
  have hflip : μ.real (flipLast ⁻¹' S) = μ.real S := by
    unfold Measure.real
    rw [(mp_flipLast _).measure_preimage hSm.nullMeasurableSet]
  calc _ ≤ μ.real (S ∪ flipLast ⁻¹' S) := measureReal_mono hsub
    _ ≤ μ.real S + μ.real (flipLast ⁻¹' S) := measureReal_union_le _ _
    _ = _ := by rw [hflip]; ring

/-! ### The tail bound -/

/-- **Tail of the operator norm, for every `n, p ≥ 1` and every `t`.** -/
theorem opnorm_tail_le (hn : 0 < n) (hp : 0 < p) (t : ℝ) :
    (gaussPi (n * p + p + n + 1)).real {x | ∃ v ∈ Sph p, t < enrm (Gv (n := n) x v)} ≤
      2 * (gaussPi (n * p + p + n + 1)).real
        {x | t / 2 < enrm (gB n x) + enrm (hB (n := n) p x)} := by
  obtain ⟨L, U, hUs, hU⟩ := exists_enet hn (δ := 1 / 4) (by norm_num)
  obtain ⟨K, V, hVs, hV⟩ := exists_enet hp (δ := 1 / 4) (by norm_num)
  let e := (finProdFinEquiv (m := L) (n := K))
  set u' : Fin (L * K) → Fin n → ℝ := fun a => U (e.symm a).1
  set v' : Fin (L * K) → Fin p → ℝ := fun a => V (e.symm a).2
  have hS := slepian_net u' v' (fun a => hUs _) (fun a => hVs _) (t / 2)
  have i1 : {x | ∃ v ∈ Sph p, t < enrm (Gv (n := n) x v)} ⊆ {x | ∃ a, t / 2 < bil x (u' a) (v' a)} := by
    rintro x ⟨v, hv, hlt⟩
    obtain ⟨l, k, hlk⟩ := net_bound hn hp x (δ := 1 / 4) (by norm_num) (by norm_num) U V hU hV hUs hVs v hv
    refine ⟨e (l, k), ?_⟩
    simp only [u', v', Equiv.symm_apply_apply]
    linarith
  have i2 : {x : Fin (n * p + p + n + 1) → ℝ |
        ∃ a, t / 2 < ∑ j, x (ig n j) * v' a j + ∑ i, x (ih p i) * u' a i} ⊆
      {x | t / 2 < enrm (gB n x) + enrm (hB (n := n) p x)} := by
    rintro x ⟨a, ha⟩
    have hg : ∑ j, x (ig n j) * v' a j ≤ enrm (gB n x) := by
      have := inner_le_enrm (gB n x) (v' a); rw [hVs _, mul_one] at this; exact this
    have hh : ∑ i, x (ih p i) * u' a i ≤ enrm (hB (n := n) p x) := by
      have := inner_le_enrm (hB (n := n) p x) (u' a); rw [hUs _, mul_one] at this; exact this
    exact lt_of_lt_of_le ha (add_le_add hg hh)
  calc _ ≤ _ := measureReal_mono i1
    _ ≤ _ := drop_last u' v' (t / 2)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hS.trans (measureReal_mono i2)) (by norm_num)

/-! ### The operator norm -/

/-- The Gaussian matrix `G`. -/
def Gx (x : Fin (n * p + p + n + 1) → ℝ) : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j => x (iG i j)

/-- `x ↦ G` as a linear map into the operators. -/
noncomputable def GxL : (Fin (n * p + p + n + 1) → ℝ) →ₗ[ℝ]
    (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun x := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Gx x))
  map_add' x y := by
    have : Gx (n := n) (p := p) (x + y) = Gx x + Gx y := rfl
    rw [this, map_add, map_add]
  map_smul' c x := by
    have : Gx (n := n) (p := p) (c • x) = c • Gx x := rfl
    rw [this, map_smul, map_smul]; rfl

/-- `‖G‖`. -/
noncomputable def gop (x : Fin (n * p + p + n + 1) → ℝ) : ℝ := ‖GxL (n := n) (p := p) x‖

lemma gop_nonneg (x : Fin (n * p + p + n + 1) → ℝ) : 0 ≤ gop (n := n) (p := p) x := norm_nonneg _

lemma continuous_gop : Continuous (gop (n := n) (p := p)) :=
  (LinearMap.continuous_of_finiteDimensional (GxL (n := n) (p := p))).norm

lemma norm_eq_enrm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ‖v‖ = enrm (WithLp.ofLp v) := by
  rw [EuclideanSpace.norm_eq]; simp [enrm, Real.norm_eq_abs, sq_abs]

lemma GxL_apply (x : Fin (n * p + p + n + 1) → ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    WithLp.ofLp (GxL (n := n) (p := p) x v) = Gv x (WithLp.ofLp v) := by
  funext i
  simp [GxL, Gx, Gv, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- If `t < ‖G‖` and `t ≥ 0`, some unit vector has `t < ‖Gv‖`. -/
lemma exists_of_lt_gop {x : Fin (n * p + p + n + 1) → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : t < gop (n := n) (p := p) x) : ∃ v ∈ Sph p, t < enrm (Gv (n := n) x v) := by
  by_contra hc
  push Not at hc
  refine absurd h (not_lt.2 (ContinuousLinearMap.opNorm_le_bound _ ht fun v => ?_))
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hs : WithLp.ofLp (‖v‖⁻¹ • v) ∈ Sph p := by
      show enrm _ = 1
      rw [← norm_eq_enrm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
    have h1 := hc _ hs
    rw [← GxL_apply, ← norm_eq_enrm, map_smul, norm_smul, norm_inv, norm_norm,
      inv_mul_le_iff₀ hv0] at h1
    linarith

/-! ### Moments -/

/-- **Layer cake**: if `P(t < X) ≤ 2 P(t < Y)` for all `t > 0`, then `E X^q ≤ 2 E Y^q`. -/
lemma moment_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX0 : ∀ ω, 0 ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y ω) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (h : ∀ t : ℝ, 0 < t → μ.real {ω | t < X ω} ≤ 2 * μ.real {ω | t < Y ω}) {q : ℕ} (hq : 0 < q)
    (hint : Integrable (fun ω => Y ω ^ q) μ) :
    ∫ ω, X ω ^ q ∂μ ≤ 2 * ∫ ω, Y ω ^ q ∂μ := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have lX := lintegral_rpow_eq_lintegral_meas_lt_mul μ (Filter.Eventually.of_forall hX0) hX hq'
  have lY := lintegral_rpow_eq_lintegral_meas_lt_mul μ (Filter.Eventually.of_forall hY0) hY hq'
  simp only [Real.rpow_natCast] at lX lY
  have hle : ∫⁻ ω, ENNReal.ofReal (X ω ^ q) ∂μ ≤ 2 * ∫⁻ ω, ENNReal.ofReal (Y ω ^ q) ∂μ := by
    rw [lX, lY, mul_left_comm, ← lintegral_const_mul' 2 _ (by norm_num)]
    refine mul_le_mul_right ?_ _
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    have h1 := h t ht
    have e : (2 : ENNReal) = ENNReal.ofReal 2 := by simp
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {a | t < X a}),
      ← ENNReal.ofReal_toReal (measure_ne_top μ {a | t < Y a}), e,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal h1
  have hYe := ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun ω => pow_nonneg (hY0 ω) q)
  rw [← hYe] at hle
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => pow_nonneg (hX0 ω) q)
    (hX.pow_const q).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by norm_num) (integral_nonneg fun ω => pow_nonneg (hY0 ω) q)) ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  simpa using hle

/-- `c_q = E γ^{2q}`. -/
noncomputable def gm (q : ℕ) : ℝ := ∫ t, t ^ (2 * q) ∂(gaussianReal 0 1)

lemma gm_nonneg (q : ℕ) : 0 ≤ gm q := integral_nonneg fun t => (even_two_mul q).pow_nonneg t

lemma integral_coord_pow {D : ℕ} (a : Fin D) (q : ℕ) :
    ∫ x, x a ^ (2 * q) ∂(gaussPi D) = gm q := by
  have hmp : MeasurePreserving (fun x : Fin D → ℝ => x a) (gaussPi D) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin D => gaussianReal 0 1) a
  rw [gm, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (by fun_prop : Continuous fun t : ℝ => t ^ (2 * q)).aestronglyMeasurable]

lemma integrable_coord_pow {D : ℕ} (a : Fin D) (q : ℕ) :
    Integrable (fun x => x a ^ q) (gaussPi D) := by
  refine PolyGrowth.integrable ⟨1, q, fun x => ?_⟩
    (by fun_prop : Continuous fun x : Fin D → ℝ => x a ^ q).aestronglyMeasurable
  rw [abs_pow, one_mul]
  have := norm_le_pi_norm x a
  rw [Real.norm_eq_abs] at this
  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) q

/-- **Jensen**: `E (Σ_{j<d} x_{f j}²)^q ≤ d^q c_q`, with the integrability. -/
lemma chi_moment {D d : ℕ} (f : Fin d → Fin D) {q : ℕ} (hq : 0 < q) :
    Integrable (fun x => enrm (fun j => x (f j)) ^ (2 * q)) (gaussPi D) ∧
    ∫ x, enrm (fun j => x (f j)) ^ (2 * q) ∂(gaussPi D) ≤ (d : ℝ) ^ q * gm q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hpt : ∀ x : Fin D → ℝ, enrm (fun j => x (f j)) ^ (2 * (r + 1)) ≤
      (d : ℝ) ^ r * ∑ j, x (f j) ^ (2 * (r + 1)) := fun x => by
    rw [pow_mul, enrm_sq]
    have h := pow_sum_div_card_le_sum_pow (s := (Finset.univ : Finset (Fin d)))
      (f := fun j => x (f j) ^ 2) (fun j _ => sq_nonneg _) r
    rw [Finset.card_univ, Fintype.card_fin] at h
    simp only [← pow_mul] at h
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; simp
    · have hd' : (0:ℝ) < (d:ℝ) ^ r := pow_pos (by exact_mod_cast hd) r
      rw [div_le_iff₀ hd'] at h
      linarith
  have hR : Integrable (fun x : Fin D → ℝ => (d : ℝ) ^ r * ∑ j, x (f j) ^ (2 * (r + 1))) (gaussPi D) :=
    (integrable_finsetSum _ fun j _ => integrable_coord_pow (f j) _).const_mul _
  have hc : Continuous fun x : Fin D → ℝ => enrm (fun j => x (f j)) ^ (2 * (r + 1)) := by
    unfold enrm; fun_prop
  have hL : Integrable (fun x : Fin D → ℝ => enrm (fun j => x (f j)) ^ (2 * (r + 1))) (gaussPi D) :=
    hR.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (enrm_nonneg _) _)]; exact hpt x)
  refine ⟨hL, (integral_mono hL hR hpt).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_coord_pow (f j) _]
  simp only [integral_coord_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `(a + b)^m ≤ 2^m (a^m + b^m)` for `a, b ≥ 0`. -/
lemma add_pow_le_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ m ≤ (2 * b) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = 2 ^ m * b ^ m := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg ha m]) (by positivity)
  · calc (a + b) ^ m ≤ (2 * a) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = 2 ^ m * a ^ m := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hb m]) (by positivity)

/-- **Moments of the operator norm**: `E‖G‖^{2q} ≤ 2·16^q·c_q (n^q + p^q)` for all `n, p, q ≥ 1`. -/
theorem opnorm_moment (hn : 0 < n) (hp : 0 < p) {q : ℕ} (hq : 0 < q) :
    ∫ x, gop (n := n) (p := p) x ^ (2 * q) ∂(gaussPi (n * p + p + n + 1)) ≤
      2 * 16 ^ q * gm q * ((n : ℝ) ^ q + (p : ℝ) ^ q) := by
  set μ := gaussPi (n * p + p + n + 1)
  obtain ⟨ig1, ig2⟩ := chi_moment (D := n * p + p + n + 1) (ig (p := p) n) hq
  obtain ⟨ih1, ih2⟩ := chi_moment (D := n * p + p + n + 1) (ih (n := n) p) hq
  set a : (Fin (n * p + p + n + 1) → ℝ) → ℝ := fun x => enrm (fun j => x (ig n j)) with ha
  set b : (Fin (n * p + p + n + 1) → ℝ) → ℝ := fun x => enrm (fun i => x (ih (n := n) p i)) with hb
  have ha0 : ∀ x, 0 ≤ a x := fun x => enrm_nonneg _
  have hb0 : ∀ x, 0 ≤ b x := fun x => enrm_nonneg _
  have hac : Continuous a := by simp only [ha, enrm]; fun_prop
  have hbc : Continuous b := by simp only [hb, enrm]; fun_prop
  have hR : Integrable (fun x => 16 ^ q * (a x ^ (2 * q) + b x ^ (2 * q))) μ :=
    (ig1.add ih1).const_mul _
  have hpt : ∀ x, (2 * (a x + b x)) ^ (2 * q) ≤ 16 ^ q * (a x ^ (2 * q) + b x ^ (2 * q)) := fun x => by
    have h := add_pow_le_two (ha0 x) (hb0 x) (2 * q)
    have e : (2:ℝ) ^ (2 * q) * 2 ^ (2 * q) = 16 ^ q := by
      rw [pow_mul, ← mul_pow]; norm_num
    calc (2 * (a x + b x)) ^ (2 * q) = 2 ^ (2 * q) * (a x + b x) ^ (2 * q) := mul_pow _ _ _
      _ ≤ 2 ^ (2 * q) * (2 ^ (2 * q) * (a x ^ (2 * q) + b x ^ (2 * q))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [← mul_assoc, e]
  have hY : Integrable (fun x => (2 * (a x + b x)) ^ (2 * q)) μ :=
    hR.mono' ((continuous_const.mul (hac.add hbc)).pow _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((even_two_mul q).pow_nonneg _)]; exact hpt x)
  have htail : ∀ t : ℝ, 0 < t → μ.real {x | t < gop (n := n) (p := p) x} ≤
      2 * μ.real {x | t < 2 * (a x + b x)} := fun t ht => by
    refine (measureReal_mono fun x hx => exists_of_lt_gop ht.le hx).trans
      ((opnorm_tail_le hn hp t).trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by norm_num)))
    intro x (hx : t / 2 < a x + b x)
    show t < 2 * (a x + b x)
    linarith
  have hm := moment_of_tail (μ := μ) gop_nonneg
    (fun x => mul_nonneg (by norm_num) (add_nonneg (ha0 x) (hb0 x)))
    continuous_gop.measurable.aemeasurable (continuous_const.mul (hac.add hbc)).measurable.aemeasurable
    htail (q := 2 * q) (by omega) hY
  have hI : ∫ x, (2 * (a x + b x)) ^ (2 * q) ∂μ ≤ 16 ^ q * ((p : ℝ) ^ q * gm q + (n : ℝ) ^ q * gm q) := by
    refine (integral_mono hY hR hpt).trans ?_
    rw [integral_const_mul, integral_add ig1 ih1]
    exact mul_le_mul_of_nonneg_left (add_le_add ig2 ih2) (by positivity)
  calc _ ≤ _ := hm
    _ ≤ 2 * (16 ^ q * ((p : ℝ) ^ q * gm q + (n : ℝ) ^ q * gm q)) :=
        mul_le_mul_of_nonneg_left hI (by norm_num)
    _ = _ := by ring

end FrozenCGMT.Gauss
