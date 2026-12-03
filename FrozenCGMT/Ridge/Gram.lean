/-
**The Gram matrices of a quadratic problem**: `E Γ(x_s) = E χ(H_s⁻¹ 𝔅_s H_s⁻¹)` (proof of `prop:mp`).

`x_s = −H_s⁻¹ c_s` with `c_s = √(1−s) ψ + ∇f(0)` (`x_eq`). `H_s⁻¹` (`Gi`) only depends on the `X`-coordinates, so it is
independent of `ψ` (`indep_split`); this gives the mean over the Gaussian variables for fixed row inputs (`int_xx`). For
row inputs with `E b(ξ) = 0` the average over the row inputs replaces `∇f(0)∇f(0)ᵀ` by its covariance (`int_bb`).
-/
import FrozenCGMT.Ridge.Anneal

open MeasureTheory RealInnerProductSpace Matrix Finset FrozenCGMT.Bridge FrozenCGMT.Gauss WithLp Filter Topology
  ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Ridge

open FrozenCGMT.Est (bd χL χR ΓL ΓR)

/-! ### Independence of two sets of coordinates -/

/-- Functions of disjoint sets of coordinates are independent. -/
lemma indep_split {D : ℕ} (A : Finset (Fin D)) {f h : (Fin D → ℝ) → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hfA : ∀ g g', (∀ c ∈ A, g c = g' c) → f g = f g') (hhA : ∀ g g', (∀ c ∉ A, g c = g' c) → h g = h g') :
    IndepFun f h (gaussPi D) := by
  have h0 : iIndepFun (fun (c : Fin D) (g : Fin D → ℝ) => g c) (gaussPi D) :=
    iIndepFun_pi (μ := fun _ : Fin D => gaussianReal 0 1) (X := fun _ x => x) fun _ => aemeasurable_id
  have h1 := h0.indepFun_finset A Aᶜ disjoint_compl_right fun c => measurable_pi_apply c
  let ext (B : Finset (Fin D)) (y : B → ℝ) : Fin D → ℝ := fun c => if hc : c ∈ B then y ⟨c, hc⟩ else 0
  have hext : ∀ B, Measurable (ext B) := fun B => by
    refine measurable_pi_iff.2 fun c => ?_
    by_cases hc : c ∈ B
    · simp only [ext, hc, dite_true]; exact measurable_pi_apply _
    · simp only [ext, hc, dite_false]; exact measurable_const
  have h2 := h1.comp (hf.comp (hext A)) (hh.comp (hext Aᶜ))
  have e1 : (f ∘ ext A) ∘ (fun (g : Fin D → ℝ) (i : A) => g i) = f := by
    funext g
    exact hfA _ _ fun c hc => by simp [ext, hc]
  have e2 : (h ∘ ext Aᶜ) ∘ (fun (g : Fin D → ℝ) (i : (Aᶜ : Finset (Fin D))) => g i) = h := by
    funext g
    exact hhA _ _ fun c hc => by simp [ext, hc]
  rwa [e1, e2] at h2

/-- `E[F (b u + β)(b v + β')] = E[F] (b² E[uv] + ββ')` for centred `u, v` independent of the bounded `F`. -/
lemma int_split {D : ℕ} (A : Finset (Fin D)) {F u v : (Fin D → ℝ) → ℝ} (hF : Measurable F) {c : ℝ}
    (hFb : ∀ g, |F g| ≤ c) (hu : Measurable u) (hv : Measurable v) (hu2 : MemLp u 2 (gaussPi D))
    (hv2 : MemLp v 2 (gaussPi D)) (hFA : ∀ g g', (∀ c ∈ A, g c = g' c) → F g = F g')
    (huA : ∀ g g', (∀ c ∉ A, g c = g' c) → u g = u g') (hvA : ∀ g g', (∀ c ∉ A, g c = g' c) → v g = v g')
    (hu0 : ∫ g, u g ∂(gaussPi D) = 0) (hv0 : ∫ g, v g ∂(gaussPi D) = 0) (b β β' : ℝ) :
    Integrable (fun g => F g * ((b * u g + β) * (b * v g + β'))) (gaussPi D) ∧
      ∫ g, F g * ((b * u g + β) * (b * v g + β')) ∂(gaussPi D) =
        (∫ g, F g ∂(gaussPi D)) * (b ^ 2 * ∫ g, u g * v g ∂(gaussPi D) + β * β') := by
  set q : (Fin D → ℝ) → ℝ := fun g => (b * u g + β) * (b * v g + β')
  have hqm : Measurable q := ((hu.const_mul b).add_const β).mul ((hv.const_mul b).add_const β')
  have hqi : Integrable q (gaussPi D) :=
    MemLp.integrable_mul ((hu2.const_mul b).add (memLp_const β)) ((hv2.const_mul b).add (memLp_const β'))
  have hind : IndepFun F q (gaussPi D) := indep_split A hF hqm hFA fun g g' hg => by
    simp only [q, huA g g' hg, hvA g g' hg]
  have huv : Integrable (fun g => u g * v g) (gaussPi D) := hu2.integrable_mul hv2
  have hui : Integrable u (gaussPi D) := hu2.integrable one_le_two
  have hvi : Integrable v (gaussPi D) := hv2.integrable one_le_two
  refine ⟨hqi.bdd_mul hF.aestronglyMeasurable (Eventually.of_forall hFb), ?_⟩
  rw [hind.integral_fun_mul_eq_mul_integral hF.aestronglyMeasurable hqm.aestronglyMeasurable]
  congr 1
  have e : q = fun g => b ^ 2 * (u g * v g) + (b * β' * u g + (b * β * v g + β * β')) := by
    funext g; simp only [q]; ring
  have i3 : Integrable (fun g => b * β * v g + β * β') (gaussPi D) := (hvi.const_mul _).add (integrable_const _)
  have i2 : Integrable (fun g => b * β' * u g + (b * β * v g + β * β')) (gaussPi D) := (hui.const_mul _).add i3
  rw [e, integral_add (huv.const_mul _) i2, integral_add (hui.const_mul _) i3,
    integral_add (hvi.const_mul _) (integrable_const _), integral_const_mul, integral_const_mul,
    integral_const_mul, hu0, hv0, integral_const, probReal_univ]
  simp

/-! ### The solution -/

section Sol

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {ΞL ΞR : Type*} [NormedAddCommGroup ΞL] [NormedSpace ℝ ΞL] [NormedAddCommGroup ΞR]
  [NormedSpace ℝ ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL]
  [OpensMeasurableSpace ΞR] [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Est.Consts ι κ} {FL : QuadSide ΞL K} {FR : QuadSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR}
  (S : PopSol Q FL.toSide FR.toSide PL PR) (H : PopHyp Q FL.toSide FR.toSide PL PR)

/-- `A_{L,s}`. -/
noncomputable def ALs (s : ℝ) : Matrix K K ℝ := AsL S (√(1 - s) ^ 2)
/-- `A_{R,s}`. -/
noncomputable def ARs (s : ℝ) : Matrix K K ℝ := AsR S (√(1 - s) ^ 2)

/-- `H_s⁻¹` as a function of the Gaussian variables. -/
noncomputable def Gi (s : ℝ) (g : Fin (NC ι κ K + 1) → ℝ) : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ :=
  (Hm (ALs S s) (ARs S s) (√s • Xg g))⁻¹

include H

/-- **`H_s⁻¹` does not depend on the row inputs.** -/
lemma Gm_eq (ξ : ι → ΞL) (ς : κ → ΞR) (s : ℝ) (g : Fin (NC ι κ K + 1) → ℝ) :
    Gm (S.mdl H ξ ς) (Frozen.Core.thS s g) = Gi S s g :=
  (Matrix.inv_eq_left_inv (Gm_mul S H ξ ς (Frozen.Core.thS s g))).symm

lemma Gi_mul (s : ℝ) (g : Fin (NC ι κ K + 1) → ℝ) :
    Gi S s g * Hm (ALs S s) (ARs S s) (√s • Xg g) = 1 := by
  rw [← Gm_eq S H 0 0]
  exact Gm_mul S H 0 0 (Frozen.Core.thS s g)

lemma Gi_symm (s : ℝ) (g : Fin (NC ι κ K + 1) → ℝ) : (Gi S s g)ᵀ = Gi S s g := by
  rw [← Gm_eq S H 0 0]; exact G_symm _ _

lemma continuous_Gi (s : ℝ) : Continuous (Gi (ι := ι) (κ := κ) S s) := by
  have h := continuous_G (m := S.mdl H 0 0) s
  exact h.congr fun g => Gm_eq S H 0 0 s g

lemma abs_Gi_le (s : ℝ) (g : Fin (NC ι κ K + 1) → ℝ) (p q : (ι ⊕ κ) × K) : |Gi S s g p q| ≤ Q.μ⁻¹ := by
  rw [← Gm_eq S H 0 0]
  exact abs_entry_le (opLe_mat ((S.mdl H 0 0).norm_HiX_le _)) p q

/-- The sources `ψ = Σ_c g_c n_c`. -/
noncomputable def psi (g : Fin (NC ι κ K + 1) → ℝ) : EuclideanSpace ℝ ((ι ⊕ κ) × K) :=
  linL (S.mdl H 0 0).nv g

/-- **`x_s = −H_s⁻¹(√(1−s) ψ + ∇f(0))`.** -/
theorem x_eq (ξ : ι → ΞL) (ς : κ → ΞR) (s : ℝ) (g : Fin (NC ι κ K + 1) → ℝ) (p : (ι ⊕ κ) × K) :
    (S.mdl H ξ ς).X (Frozen.Core.thS s g) p =
      -∑ k, Gi S s g p k * (√(1 - s) * psi S H g k + (S.mdl H ξ ς).gf 0 k) := by
  set m := S.mdl H ξ ς
  set θ := Frozen.Core.thS s g
  -- the row gradients are affine
  have haff : ∀ z, m.gf z = fderiv ℝ m.gf (m.X θ) z + m.gf 0 := fun z => by
    ext ⟨r, a⟩
    have h1 := congrArg (fun y : EuclideanSpace ℝ K => y a) ((H.rowData ξ ς).rowL_gf r z)
    have h2 := congrArg (fun y : EuclideanSpace ℝ K => y a) ((H.rowData ξ ς).rowL_gf r 0)
    have h3 := congrArg (fun y : EuclideanSpace ℝ K => y a) ((H.rowData ξ ς).rowL_D1 r (m.X θ) z)
    rw [PiLp.add_apply]
    refine h1.trans (Eq.trans ?_ (congrArg₂ (· + ·) h3 h2).symm)
    rcases r with i | j
    · show (FL.grad (ξ i) (rowL _ z)) a = fderiv ℝ (FL.grad (ξ i)) _ (rowL _ z) a + FL.grad (ξ i) (rowL _ 0) a
      rw [FL.fderiv_grad]; simp [QuadSide.grad]
    · show (FR.grad (ς j) (rowL _ z)) a = fderiv ℝ (FR.grad (ς j)) _ (rowL _ z) a + FR.grad (ς j) (rowL _ 0) a
      rw [FR.fderiv_grad]; simp [QuadSide.grad]
  have hψ : √(1 - s) • psi S H g = ∑ c, (θ.2.1 * θ.2.2 c) • m.nv c := by
    rw [psi, linL_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => smul_smul _ _ _
  have hgrad : m.HX θ (m.X θ) + (√(1 - s) • psi S H g + m.gf 0) = 0 := by
    have h0 := (m.X_spec θ).1
    rw [Frozen.Data.gradΩ, haff (m.X θ)] at h0
    refine Eq.trans ?_ h0
    rw [hψ]
    show m.Hop θ (m.X θ) (m.X θ) + _ = _
    rw [Frozen.Data.Hop_apply]
    abel
  have hx : m.X θ = -(m.HiX θ (√(1 - s) • psi S H g + m.gf 0)) := by
    have h1 : m.HiX θ (m.HX θ (m.X θ)) = m.X θ := by
      have := congrArg (fun A => A (m.X θ)) (m.HiX_comp_HX θ)
      exact this
    rw [← h1, eq_neg_of_add_eq_zero_left hgrad, map_neg]
  rw [hx]
  have h := congrFun (ofLp_HiX (m := m) θ (√(1 - s) • psi S H g + m.gf 0)) p
  rw [Gm_eq S H ξ ς] at h
  rw [PiLp.neg_apply]
  congr 1

/-! ### The mean over the Gaussian variables -/

/-- The `X`-coordinates. -/
noncomputable def Xco (ι κ K : Type*) [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ]
    [DecidableEq K] : Finset (Fin (NC ι κ K + 1)) :=
  univ.filter fun c => ((eC (ι := ι) (κ := κ) (K := K)) c).isLeft

omit H in
lemma Gi_dep (s : ℝ) (g g' : Fin (NC ι κ K + 1) → ℝ) (h : ∀ c ∈ Xco ι κ K, g c = g' c) :
    Gi S s g = Gi S s g' := by
  have : Xg (ι := ι) (κ := κ) (K := K) g = Xg g' := by
    funext i j
    simp only [Xg]
    rw [h _ (by simp [Xco])]
  rw [Gi, Gi, this]

lemma psi_sum (g : Fin (NC ι κ K + 1) → ℝ) (k : (ι ⊕ κ) × K) :
    psi S H g k = ∑ l, g (eC.symm (Sum.inr l)) * (S.onsData H 0 0).wS l k := by
  have h0 : psi S H g k = ∑ c, g c * ((S.mdl H 0 0).nv c) k := by
    rw [psi, linL_apply]; simp [Finset.sum_apply]
  rw [h0, ← eC.symm.sum_comp, Fintype.sum_sum_type]
  have e1 : ∀ ij : ι × κ, (S.mdl H 0 0).nv (eC.symm (Sum.inl ij)) = 0 := fun ij => (S.crd H 0 0).hnX ij.1 ij.2
  have e2 : ∀ l, (S.mdl H 0 0).nv (eC.symm (Sum.inr l)) = toLp 2 ((S.onsData H 0 0).wS l) :=
    fun l => (S.crd H 0 0).hnψ l
  simp [e1, e2]

lemma psi_dep (k : (ι ⊕ κ) × K) (g g' : Fin (NC ι κ K + 1) → ℝ) (h : ∀ c ∉ Xco ι κ K, g c = g' c) :
    psi S H g k = psi S H g' k := by
  rw [psi_sum, psi_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [h _ (by simp [Xco])]

omit H in
lemma coord_memLp {D : ℕ} (c : Fin D) : MemLp (fun g : Fin D → ℝ => g c) 2 (gaussPi D) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin D => gaussianReal 0 1) c)

omit H in
lemma coord_mean {D : ℕ} (c : Fin D) : ∫ g, g c ∂(gaussPi D) = 0 := by
  have hmp := measurePreserving_eval (fun _ : Fin D => gaussianReal 0 1) c
  have := integral_map (μ := gaussPi D) hmp.measurable.aemeasurable (f := fun t : ℝ => t) aestronglyMeasurable_id
  rw [hmp.map_eq, integral_id_gaussianReal] at this
  exact this.symm

omit H in
lemma coord_cov {D : ℕ} (c d : Fin D) : ∫ g, g c * g d ∂(gaussPi D) = if c = d then 1 else 0 := by
  by_cases h : c = d
  · subst h; simp only [ite_true]
    rw [← integral_coord_sq c]; simp only [sq]
  · rw [ite_eq_right h]
    have hind : IndepFun (fun g : Fin D → ℝ => g c) (fun g => g d) (gaussPi D) :=
      (iIndepFun_pi (μ := fun _ : Fin D => gaussianReal 0 1) (X := fun _ x => x)
        fun _ => aemeasurable_id).indepFun h
    rw [hind.integral_fun_mul_eq_mul_integral (coord_memLp c).aestronglyMeasurable
      (coord_memLp d).aestronglyMeasurable, coord_mean, zero_mul]

lemma psi_meas (k : (ι ⊕ κ) × K) : Measurable fun g => psi S H g k := by
  simp only [psi_sum]
  exact Finset.measurable_sum _ fun l _ => (measurable_pi_apply _).mul_const _

lemma psi_memLp (k : (ι ⊕ κ) × K) : MemLp (fun g => psi S H g k) 2 (gaussPi (NC ι κ K + 1)) := by
  simp only [psi_sum]
  exact memLp_finsetSum _ fun l _ => (coord_memLp _).mul_const _

lemma psi_mean (k : (ι ⊕ κ) × K) : ∫ g, psi S H g k ∂(gaussPi (NC ι κ K + 1)) = 0 := by
  simp only [psi_sum]
  rw [integral_finsetSum _ fun l _ => ((coord_memLp _).integrable one_le_two).mul_const _]
  simp [integral_mul_const, coord_mean]

/-- **`E ψψᵀ = 𝒢(Q)`.** -/
lemma psi_cov (k l : (ι ⊕ κ) × K) :
    ∫ g, psi S H g k * psi S H g l ∂(gaussPi (NC ι κ K + 1)) = bd S.QR (Q.α • S.QL) k l := by
  have e : ∀ g, psi S H g k * psi S H g l = ∑ a, ∑ b, (S.onsData H 0 0).wS a k * (S.onsData H 0 0).wS b l *
      (g (eC.symm (Sum.inr a)) * g (eC.symm (Sum.inr b))) := fun g => by
    rw [psi_sum, psi_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hi : ∀ a b, Integrable (fun g : Fin (NC ι κ K + 1) → ℝ => (S.onsData H 0 0).wS a k *
      (S.onsData H 0 0).wS b l * (g (eC.symm (Sum.inr a)) * g (eC.symm (Sum.inr b))))
      (gaussPi (NC ι κ K + 1)) := fun a b => ((coord_memLp _).integrable_mul (coord_memLp _)).const_mul _
  simp only [e]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  simp only [integral_finsetSum _ fun b _ => hi _ b, integral_const_mul, coord_cov]
  have hw := congrFun (congrFun (S.onsData H 0 0).hw k) l
  rw [np_ratio Q] at hw
  refine Eq.trans ?_ hw
  rw [Matrix.sum_apply]
  simp [vecMulVec_apply]

/-- `E G_pk G_ql`. -/
noncomputable def GG (s : ℝ) (p q k l : (ι ⊕ κ) × K) : ℝ :=
  ∫ g, Gi S s g p k * Gi S s g q l ∂(gaussPi (NC ι κ K + 1))

/-- **The mean over the Gaussian variables, for fixed row inputs.** -/
theorem int_xx (ξ : ι → ΞL) (ς : κ → ΞR) (s : ℝ) (p q : (ι ⊕ κ) × K) :
    Integrable (fun g => (S.mdl H ξ ς).X (Frozen.Core.thS s g) p * (S.mdl H ξ ς).X (Frozen.Core.thS s g) q)
      (gaussPi (NC ι κ K + 1)) ∧
    ∫ g, (S.mdl H ξ ς).X (Frozen.Core.thS s g) p * (S.mdl H ξ ς).X (Frozen.Core.thS s g) q
        ∂(gaussPi (NC ι κ K + 1)) =
      ∑ k, ∑ l, GG S s p q k l * (√(1 - s) ^ 2 * bd S.QR (Q.α • S.QL) k l +
        (S.mdl H ξ ς).gf 0 k * (S.mdl H ξ ς).gf 0 l) := by
  have hμ : 0 ≤ Q.μ⁻¹ := inv_nonneg.2 Q.hμ.le
  have hGm : ∀ p k, Measurable fun g => Gi (ι := ι) (κ := κ) S s g p k := fun p k =>
    ((continuous_apply k).comp ((continuous_apply p).comp (continuous_Gi S H s))).measurable
  have hterm := fun k l => int_split (Xco ι κ K) (F := fun g => Gi S s g p k * Gi S s g q l) (c := Q.μ⁻¹ * Q.μ⁻¹)
    ((hGm p k).mul (hGm q l))
    (fun g => by
      rw [abs_mul]
      exact mul_le_mul (abs_Gi_le S H s g p k) (abs_Gi_le S H s g q l) (abs_nonneg _) hμ)
    (psi_meas S H k) (psi_meas S H l) (psi_memLp S H k) (psi_memLp S H l)
    (fun g g' h => by rw [Gi_dep S s g g' h]) (psi_dep S H k) (psi_dep S H l) (psi_mean S H k) (psi_mean S H l)
    (√(1 - s)) ((S.mdl H ξ ς).gf 0 k) ((S.mdl H ξ ς).gf 0 l)
  have e : ∀ g, (S.mdl H ξ ς).X (Frozen.Core.thS s g) p * (S.mdl H ξ ς).X (Frozen.Core.thS s g) q =
      ∑ k, ∑ l, Gi S s g p k * Gi S s g q l * ((√(1 - s) * psi S H g k + (S.mdl H ξ ς).gf 0 k) *
        (√(1 - s) * psi S H g l + (S.mdl H ξ ς).gf 0 l)) := fun g => by
    rw [x_eq, x_eq, neg_mul_neg, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [e]
  refine ⟨integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hterm k l).1, ?_⟩
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hterm k l).1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (hterm k l).1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(hterm k l).2, psi_cov]
  rfl

/-! ### The average over the row inputs -/

omit H in
/-- The covariance of the row gradients at `0`. -/
noncomputable def Bf {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] [MeasurableSpace Ξ] (F : QuadSide Ξ K)
    (P : Measure Ξ) : Matrix K K ℝ := fun a b => ∫ ξ, F.b ξ a * F.b ξ b ∂P

omit H in
lemma b_memLp {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    [SecondCountableTopology Ξ] (F : QuadSide Ξ K) {P : Measure Ξ} (h : Integrable (fun ξ => ‖F.toSide.g ξ 0‖ ^ 2) P)
    (a : K) : MemLp (fun ξ => F.b ξ a) 2 P := by
  have hc : Continuous fun ξ => F.b ξ a := by
    have := F.b.continuous
    fun_prop
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 (h.mono' (hc.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_))
  rw [F.grad_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (F.b ξ) a) 2

lemma gf0_L (ξ : ι → ΞL) (ς : κ → ΞR) (i : ι) (a : K) :
    (S.mdl H ξ ς).gf 0 (Sum.inl i, a) = FL.b (ξ i) a := by
  have h := congrArg (fun y : EuclideanSpace ℝ K => y a) ((H.rowData ξ ς).rowL_gf (Sum.inl i) 0)
  refine Eq.trans h ?_
  show FL.grad (ξ i) (rowL _ 0) a = _
  simp [QuadSide.grad]

lemma gf0_R (ξ : ι → ΞL) (ς : κ → ΞR) (j : κ) (a : K) :
    (S.mdl H ξ ς).gf 0 (Sum.inr j, a) = FR.b (ς j) a := by
  have h := congrArg (fun y : EuclideanSpace ℝ K => y a) ((H.rowData ξ ς).rowL_gf (Sum.inr j) 0)
  refine Eq.trans h ?_
  show FR.grad (ς j) (rowL _ 0) a = _
  simp [QuadSide.grad]

omit H in
/-- Two different rows of the same side. -/
lemma pi_cross {τ Ξ : Type*} [Fintype τ] [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {f h : Ξ → ℝ} (hf : AEStronglyMeasurable f P) (hh : AEStronglyMeasurable h P) {i j : τ} (hij : i ≠ j) :
    ∫ w, f (w i) * h (w j) ∂(Measure.pi fun _ : τ => P) = (∫ x, f x ∂P) * ∫ x, h x ∂P := by
  have hmp := fun i : τ => measurePreserving_eval (fun _ : τ => P) i
  have hind : IndepFun (fun w : τ → Ξ => w i) (fun w => w j) (Measure.pi fun _ : τ => P) :=
    (iIndepFun_pi (μ := fun _ : τ => P) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hij
  have hind2 : IndepFun (fun w : τ → Ξ => f (w i)) (fun w => h (w j)) (Measure.pi fun _ : τ => P) :=
    hind.comp₀ (hmp i).measurable.aemeasurable (hmp j).measurable.aemeasurable
      (by rw [(hmp i).map_eq]; exact hf.aemeasurable) (by rw [(hmp j).map_eq]; exact hh.aemeasurable)
  have e : ∀ (i : τ) {f : Ξ → ℝ}, AEStronglyMeasurable f P →
      ∫ w, f (w i) ∂(Measure.pi fun _ : τ => P) = ∫ x, f x ∂P := fun i f hf => by
    have := integral_map (hmp i).measurable.aemeasurable (f := f) (by rw [(hmp i).map_eq]; exact hf)
    rw [(hmp i).map_eq] at this
    exact this.symm
  rw [hind2.integral_fun_mul_eq_mul_integral (hf.comp_measurePreserving (hmp i))
    (hh.comp_measurePreserving (hmp j)), e i hf, e j hh]

/-- **`E ∇f(0)∇f(0)ᵀ` is block diagonal** for centred row inputs. -/
theorem int_bb (hmL : ∀ a, ∫ ξ, FL.b ξ a ∂PL = 0) (hmR : ∀ a, ∫ ς, FR.b ς a ∂PR = 0) (k l : (ι ⊕ κ) × K) :
    Integrable (fun w : (ι → ΞL) × (κ → ΞR) => (S.mdl H w.1 w.2).gf 0 k * (S.mdl H w.1 w.2).gf 0 l)
      ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) ∧
    ∫ w, (S.mdl H w.1 w.2).gf 0 k * (S.mdl H w.1 w.2).gf 0 l
        ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) = bd (Bf FL PL) (Bf FR PR) k l := by
  have := H.probL; have := H.probR
  have hL := fun a => b_memLp FL H.hgL a
  have hR := fun a => b_memLp FR H.hgR a
  have hmpL : ∀ i : ι, MeasurePreserving (fun w : (ι → ΞL) × (κ → ΞR) => w.1 i)
      ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) PL := fun i =>
    (measurePreserving_eval (fun _ : ι => PL) i).comp measurePreserving_fst
  have hmpR : ∀ j : κ, MeasurePreserving (fun w : (ι → ΞL) × (κ → ΞR) => w.2 j)
      ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) PR := fun j =>
    (measurePreserving_eval (fun _ : κ => PR) j).comp measurePreserving_snd
  have hk : ∀ k : (ι ⊕ κ) × K, MemLp (fun w : (ι → ΞL) × (κ → ΞR) => (S.mdl H w.1 w.2).gf 0 k) 2
      ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) := fun k => by
    obtain ⟨i | j, a⟩ := k
    · simp only [gf0_L]; exact (hL a).comp_measurePreserving (hmpL i)
    · simp only [gf0_R]; exact (hR a).comp_measurePreserving (hmpR j)
  refine ⟨(hk k).integrable_mul (hk l), ?_⟩
  have hzL : ∀ i : ι, ∀ a, ∫ ξ : ι → ΞL, FL.b (ξ i) a ∂(Measure.pi fun _ : ι => PL) = 0 := fun i a => by
    have hmp := measurePreserving_eval (fun _ : ι => PL) i
    have := integral_map hmp.measurable.aemeasurable (f := fun ξ => FL.b ξ a)
      (by rw [hmp.map_eq]; exact (hL a).aestronglyMeasurable)
    rw [hmp.map_eq, hmL] at this
    exact this.symm
  obtain ⟨i | j, a⟩ := k <;> obtain ⟨i' | j', b⟩ := l
  · simp only [gf0_L]
    show _ = if i = i' then Bf FL PL a b else 0
    by_cases h : i = i'
    · subst h
      rw [ite_eq_left rfl]
      exact (row_int_L (b := κ) (PR := PR) ((hL a).integrable_mul (hL b)) i).2
    · rw [ite_eq_right h]
      have e := integral_prod_mul (μ := Measure.pi fun _ : ι => PL) (ν := Measure.pi fun _ : κ => PR)
        (fun ξ => FL.b (ξ i) a * FL.b (ξ i') b) (fun _ => 1)
      simp only [mul_one] at e
      rw [e, pi_cross (hL a).aestronglyMeasurable (hL b).aestronglyMeasurable h, hmL, zero_mul, zero_mul]
  · simp only [gf0_L, gf0_R]
    show _ = (0:ℝ)
    rw [integral_prod_mul (μ := Measure.pi fun _ : ι => PL) (ν := Measure.pi fun _ : κ => PR)
      (fun ξ => FL.b (ξ i) a) (fun ς => FR.b (ς j') b), hzL, zero_mul]
  · simp only [gf0_L, gf0_R]
    show _ = (0:ℝ)
    simp only [mul_comm (FR.b _ _)]
    rw [integral_prod_mul (μ := Measure.pi fun _ : ι => PL) (ν := Measure.pi fun _ : κ => PR)
      (fun ξ => FL.b (ξ i') b) (fun ς => FR.b (ς j) a), hzL, zero_mul]
  · simp only [gf0_R]
    show _ = if j = j' then Bf FR PR a b else 0
    by_cases h : j = j'
    · subst h
      rw [ite_eq_left rfl]
      exact (row_int_R (a := ι) (PL := PL) ((hR a).integrable_mul (hR b)) j).2
    · rw [ite_eq_right h]
      have e := integral_prod_mul (μ := Measure.pi fun _ : ι => PL) (ν := Measure.pi fun _ : κ => PR)
        (fun _ => 1) (fun ς => FR.b (ς j) a * FR.b (ς j') b)
      simp only [one_mul] at e
      rw [e, pi_cross (hR a).aestronglyMeasurable (hR b).aestronglyMeasurable h, hmR, zero_mul, mul_zero]

/-- `B_{s,L} = B_f + (1−s) Q_R`. -/
noncomputable def BLs (s : ℝ) : Matrix K K ℝ := Bf FL PL + √(1 - s) ^ 2 • S.QR
/-- `B_{s,R} = B_f + (1−s) α Q_L`. -/
noncomputable def BRs (s : ℝ) : Matrix K K ℝ := Bf FR PR + √(1 - s) ^ 2 • (Q.α • S.QL)

/-- `H_s⁻¹ 𝔅_s H_s⁻¹`. -/
noncomputable def GBG (s : ℝ) (g : Fin (NC ι κ K + 1) → ℝ) : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ :=
  Gi S s g * bd (BLs S s) (BRs S s) * Gi S s g

/-- **`E x xᵀ = E H_s⁻¹ 𝔅_s H_s⁻¹`**, entrywise, averaged over the row inputs. -/
theorem int_int_xx (hmL : ∀ a, ∫ ξ, FL.b ξ a ∂PL = 0) (hmR : ∀ a, ∫ ς, FR.b ς a ∂PR = 0) (s : ℝ)
    (p q : (ι ⊕ κ) × K) :
    Integrable (fun w : (ι → ΞL) × (κ → ΞR) => ∫ g, (S.mdl H w.1 w.2).X (Frozen.Core.thS s g) p *
        (S.mdl H w.1 w.2).X (Frozen.Core.thS s g) q ∂(gaussPi (NC ι κ K + 1)))
      ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) ∧
    Integrable (fun g => (GBG S s g) p q) (gaussPi (NC ι κ K + 1)) ∧
    ∫ w, ∫ g, (S.mdl H w.1 w.2).X (Frozen.Core.thS s g) p * (S.mdl H w.1 w.2).X (Frozen.Core.thS s g) q
        ∂(gaussPi (NC ι κ K + 1)) ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) =
      ∫ g, (GBG S s g) p q ∂(gaussPi (NC ι κ K + 1)) := by
  have := H.probL; have := H.probR
  have hμ : 0 ≤ Q.μ⁻¹ := inv_nonneg.2 Q.hμ.le
  have hb := fun k l => int_bb S H hmL hmR k l
  have hterm : ∀ k l, Integrable (fun w : (ι → ΞL) × (κ → ΞR) => GG S s p q k l *
      (√(1 - s) ^ 2 * bd S.QR (Q.α • S.QL) k l + (S.mdl H w.1 w.2).gf 0 k * (S.mdl H w.1 w.2).gf 0 l))
      ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) := fun k l =>
    ((integrable_const _).add (hb k l).1).const_mul _
  have hGc : ∀ p k, Continuous fun g => Gi (ι := ι) (κ := κ) S s g p k := fun p k =>
    (continuous_apply k).comp ((continuous_apply p).comp (continuous_Gi S H s))
  have hGi : ∀ k l, Integrable (fun g => Gi S s g p k * Gi S s g q l) (gaussPi (NC ι κ K + 1)) := fun k l =>
    Integrable.of_bound ((hGc p k).mul (hGc q l)).aestronglyMeasurable (Q.μ⁻¹ * Q.μ⁻¹)
      (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_Gi_le S H s g p k) (abs_Gi_le S H s g q l) (abs_nonneg _) hμ)
  have hB : ∀ k l, bd (ι := ι) (κ := κ) (BLs S s) (BRs S s) k l =
      √(1 - s) ^ 2 * bd S.QR (Q.α • S.QL) k l + bd (Bf FL PL) (Bf FR PR) k l := fun k l => by
    rw [BLs, BRs, ← bd_add, ← bd_smul', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_comm]
  have e2 : ∀ g, (GBG S s g) p q =
      ∑ k, ∑ l, Gi S s g p k * Gi S s g q l * bd (ι := ι) (κ := κ) (BLs S s) (BRs S s) k l := fun g => by
    rw [GBG, Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := congrFun (congrFun (Gi_symm S H s g) q) l
    rw [transpose_apply] at h
    rw [h]; ring
  have hGB : ∀ k l, Integrable (fun g => Gi S s g p k * Gi S s g q l *
      bd (ι := ι) (κ := κ) (BLs S s) (BRs S s) k l) (gaussPi (NC ι κ K + 1)) := fun k l => (hGi k l).mul_const _
  simp only [(int_xx S H _ _ s p q).2, e2]
  refine ⟨integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hterm k l,
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hGB k l, ?_⟩
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hterm k l,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hGB k l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hterm k l, integral_finsetSum _ fun l _ => hGB k l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, integral_add (integrable_const _) (hb k l).1, (hb k l).2, integral_const,
    probReal_univ, one_smul, integral_mul_const, hB]
  rfl

/-- **`E Γ_L(x_s) = E χ_L(H_s⁻¹ 𝔅_s H_s⁻¹)`.** -/
theorem gram_L (hmL : ∀ a, ∫ ξ, FL.b ξ a ∂PL = 0) (hmR : ∀ a, ∫ ς, FR.b ς a ∂PR = 0) (s : ℝ) (a b : K) :
    ∫ w, cm S H (0, a, b) s w ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) =
      ∫ g, χL (GBG S s g) a b ∂(gaussPi (NC ι κ K + 1)) := by
  have hX := fun i : ι => int_int_xx S H hmL hmR s (Sum.inl i, a) (Sum.inl i, b)
  have e : ∀ w : (ι → ΞL) × (κ → ΞR), cm S H (0, a, b) s w = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      ∫ g, (S.mdl H w.1 w.2).X (Frozen.Core.thS s g) (Sum.inl i, a) *
        (S.mdl H w.1 w.2).X (Frozen.Core.thS s g) (Sum.inl i, b) ∂(gaussPi (NC ι κ K + 1)) := fun w => by
    rw [← integral_finsetSum _ fun i _ => (int_xx S H w.1 w.2 s (Sum.inl i, a) (Sum.inl i, b)).1,
      ← integral_const_mul]
    rfl
  simp only [e, χL]
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => (hX i).1,
    integral_finsetSum _ fun i _ => (hX i).2.1]
  simp only [(hX _).2.2]

/-- **`E Γ_R(x_s) = E χ_R(H_s⁻¹ 𝔅_s H_s⁻¹)`.** -/
theorem gram_R (hmL : ∀ a, ∫ ξ, FL.b ξ a ∂PL = 0) (hmR : ∀ a, ∫ ς, FR.b ς a ∂PR = 0) (s : ℝ) (a b : K) :
    ∫ w, cm S H (1, a, b) s w ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) =
      ∫ g, χR (GBG S s g) a b ∂(gaussPi (NC ι κ K + 1)) := by
  have hX := fun i : κ => int_int_xx S H hmL hmR s (Sum.inr i, a) (Sum.inr i, b)
  have e : ∀ w : (ι → ΞL) × (κ → ΞR), cm S H (1, a, b) s w = (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ,
      ∫ g, (S.mdl H w.1 w.2).X (Frozen.Core.thS s g) (Sum.inr i, a) *
        (S.mdl H w.1 w.2).X (Frozen.Core.thS s g) (Sum.inr i, b) ∂(gaussPi (NC ι κ K + 1)) := fun w => by
    rw [← integral_finsetSum _ fun i _ => (int_xx S H w.1 w.2 s (Sum.inr i, a) (Sum.inr i, b)).1,
      ← integral_const_mul]
    rfl
  simp only [e, χR]
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => (hX i).1,
    integral_finsetSum _ fun i _ => (hX i).2.1]
  simp only [(hX _).2.2]

end Sol

end FrozenCGMT.Ridge
