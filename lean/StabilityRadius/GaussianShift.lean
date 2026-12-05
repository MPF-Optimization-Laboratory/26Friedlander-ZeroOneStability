import StabilityRadius.Regularization

/-!
# Gaussian shifts and radius identity

Proves the noncentered cone change-of-variables formula `gauss_shiftCone` and
`margin_identity`, matching (3.4) and Lemma 3.2.
Gaussian-null ties justify the selected-vertex expectation. General Gaussian
shift and integrability facts are supporting results. No cited input is assumed.
-/
open scoped RealInnerProductSpace ENNReal
open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace StabilityRadius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Gaussian facts -/

/--
Paper: Lemma 3.2.
One-dimensional Cameron–Martin: `N(m, 1) = e^{m y - m²/2} N(0, 1)`. -/
lemma gaussianReal_eq_withDensity (m : ℝ) :
    gaussianReal m 1 = (gaussianReal 0 1).withDensity
      (fun y => ENNReal.ofReal (Real.exp (m * y - m ^ 2 / 2))) := by
  rw [gaussianReal_of_var_ne_zero m one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  congr 1
  funext y
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

omit [DecidableEq ι] in
/--
Paper: Lemma 3.2.
Product form of Cameron–Martin on `ι → ℝ`, checked on boxes. -/
lemma pi_gaussianReal_eq_withDensity (m : ι → ℝ) :
    Measure.pi (fun i => gaussianReal (m i) 1) =
      (Measure.pi fun _ : ι => gaussianReal 0 1).withDensity
        (fun x => ∏ i, ENNReal.ofReal (Real.exp (m i * x i - m i ^ 2 / 2))) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  set f : ι → ℝ → ℝ≥0∞ := fun i y => ENNReal.ofReal (Real.exp (m i * y - m i ^ 2 / 2)) with hfdef
  have hf : ∀ i, Measurable (f i) := fun i => by fun_prop
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  have key : (Set.univ.pi s).indicator (fun x => ∏ i, f i (x i)) =
      fun x => ∏ i, (s i).indicator (f i) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [key]
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : ι → ℝ) => (s i).indicator (f i) (x i)) ?_ ?_).trans ?_
  rotate_left 2
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [(measurePreserving_eval (fun _ => gaussianReal 0 1) i).lintegral_comp
      ((hf i).indicator (hs i)), lintegral_indicator (hs i), gaussianReal_eq_withDensity (m i),
      withDensity_apply _ (hs i)]
  · exact iIndepFun_pi (X := fun i => (s i).indicator (f i))
      fun i => ((hf i).indicator (hs i)).aemeasurable
  · intro i; exact ((hf i).indicator (hs i)).comp (measurable_pi_apply i)

omit [DecidableEq ι] in
/--
Paper: (3.4).
Cameron–Martin / change of variables `c = y + s` in (3.4):
`γ(A + s) = ∫_A exp(-⟪y, s⟫ - ‖s‖²/2) dγ(y)`. -/
theorem gauss_preimage_sub (s : E ι) {A : Set (E ι)} (hA : MeasurableSet A) :
    gauss ι {g | g - s ∈ A} =
      ∫⁻ y in A, ENNReal.ofReal (Real.exp (-⟪y, s⟫ - ‖s‖ ^ 2 / 2)) ∂gauss ι := by
  classical
  have hT : Measurable (WithLp.toLp 2 : (ι → ℝ) → E ι) := (PiLp.continuous_toLp 2 _).measurable
  have hA' : MeasurableSet {g : E ι | g - s ∈ A} := hA.preimage (measurable_id.sub_const s)
  rw [gauss, ← map_pi_eq_stdGaussian, Measure.map_apply hT hA',
    setLIntegral_map hA (by fun_prop) hT]
  have h1 : WithLp.toLp 2 ⁻¹' {g : E ι | g - s ∈ A} =
      (fun (x : ι → ℝ) i => x i - s i) ⁻¹' (WithLp.toLp 2 ⁻¹' A) := by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rfl
  have hsub : Measurable (fun (x : ι → ℝ) i => x i - s i) := by fun_prop
  have hpm := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1)
    (f := fun i (y : ℝ) => y - s i) (fun i => by fun_prop)
  simp only [gaussianReal_map_sub_const] at hpm
  rw [h1, ← Measure.map_apply hsub (hT hA), hpm]
  rw [pi_gaussianReal_eq_withDensity, withDensity_apply _ (hT hA)]
  refine setLIntegral_congr_fun (hT hA) fun x _ => ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
  congr 2
  rw [inner_eq_sum, EuclideanSpace.norm_sq_eq, Finset.sum_div, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

omit [DecidableEq ι] in
/--
Paper: Lemma 3.2.
`⟪g, a⟫ ∼ N(0, ‖a‖²)`. -/
lemma map_inner_gauss (a : E ι) :
    (gauss ι).map (fun g => ⟪g, a⟫) = gaussianReal 0 (‖a‖ ^ 2).toNNReal := by
  classical
  have h := IsGaussian.map_eq_gaussianReal (μ := gauss ι) (innerSL ℝ a)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  have e : (fun g : E ι => ⟪g, a⟫) = ⇑(innerSL ℝ a) := by
    funext g; rw [innerSL_apply_apply, real_inner_comm]
  rw [e, h]

omit [DecidableEq ι] in
lemma coe_toNNReal_norm_sq (a : E ι) : (((‖a‖ ^ 2).toNNReal : NNReal) : ℝ) = ‖a‖ ^ 2 := by
  classical
  exact Real.coe_toNNReal _ (sq_nonneg _)

omit [DecidableEq ι] in
/--
Paper: Lemma 3.2.
The moment generating function: `𝔼 exp⟪g, a⟫ = exp(‖a‖²/2)`. -/
theorem integral_exp_inner (a : E ι) :
    ∫ g, Real.exp ⟪g, a⟫ ∂gauss ι = Real.exp (‖a‖ ^ 2 / 2) := by
  classical
  have h : ∫ x, Real.exp x ∂((gauss ι).map (fun g => ⟪g, a⟫)) = ∫ g, Real.exp ⟪g, a⟫ ∂gauss ι :=
    integral_map (by fun_prop) (by fun_prop)
  rw [← h, map_inner_gauss]
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := (‖a‖ ^ 2).toNNReal)) 1
  simp only [mgf, id, one_mul, zero_add, one_pow, mul_one,
    coe_toNNReal_norm_sq] at this
  exact this

omit [DecidableEq ι] in
theorem integrable_exp_inner (a : E ι) : Integrable (fun g => Real.exp ⟪g, a⟫) (gauss ι) := by
  classical
  have h : Integrable (fun x => Real.exp x) ((gauss ι).map (fun g => ⟪g, a⟫)) := by
    rw [map_inner_gauss]
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := (‖a‖ ^ 2).toNNReal) 1
  exact h.comp_aemeasurable (by fun_prop)

omit [DecidableEq ι] in
/--
Paper: Lemma 3.2.
`⟪g, a⟫` is centered Gaussian with variance `‖a‖²`; in particular it is integrable with
mean zero. -/
theorem integral_inner (a : E ι) : ∫ g, ⟪g, a⟫ ∂gauss ι = 0 := by
  classical
  have h : ∫ x, x ∂((gauss ι).map (fun g => ⟪g, a⟫)) = ∫ g, ⟪g, a⟫ ∂gauss ι :=
    integral_map (by fun_prop) (by fun_prop)
  rw [← h, map_inner_gauss, integral_id_gaussianReal]

omit [DecidableEq ι] in
theorem integrable_inner (a : E ι) : Integrable (fun g => ⟪g, a⟫) (gauss ι) := by
  classical
  have h : Integrable (fun x : ℝ => x) ((gauss ι).map (fun g => ⟪g, a⟫)) := by
    rw [map_inner_gauss]
    exact (memLp_id_gaussianReal 1).integrable le_rfl
  exact h.comp_aemeasurable (by fun_prop)

omit [DecidableEq ι] in
/--
Paper: Lemma 3.2.
Hyperplanes are Gaussian-null. -/
theorem gauss_hyperplane_null {a : E ι} (ha : a ≠ 0) (b : ℝ) : gauss ι {g | ⟪g, a⟫ = b} = 0 := by
  classical
  have hv : (‖a‖ ^ 2).toNNReal ≠ 0 := by
    have : 0 < ‖a‖ ^ 2 := by have := norm_pos_iff.2 ha; positivity
    exact (Real.toNNReal_pos.2 this).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have hm : Measurable (fun g : E ι => ⟪g, a⟫) := by fun_prop
  have : gauss ι {g | ⟪g, a⟫ = b} = ((gauss ι).map (fun g => ⟪g, a⟫)) {b} := by
    rw [Measure.map_apply hm (measurableSet_singleton b)]; rfl
  rw [this, map_inner_gauss, measure_singleton]

omit [DecidableEq ι] in
/--
Paper: Lemma 3.2.
Nonempty open sets have positive Gaussian measure. -/
theorem gauss_isOpen_pos {U : Set (E ι)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < gauss ι U := by
  classical
  have : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have : Measure.IsOpenPosMeasure
      ((Measure.pi fun _ : ι => gaussianReal 0 1).map (WithLp.toLp 2)) :=
    (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map (WithLp.toLp_surjective 2)
  rw [gauss, ← map_pi_eq_stdGaussian]
  exact hU.measure_pos _ hne

variable (V : Finset (E ι)) [IsZeroOne V]

omit [DecidableEq ι] in
lemma isClosed_cone (v : E ι) : IsClosed (cone V v) := by
  classical
  have : cone V v = ⋂ w ∈ V, {c : E ι | 0 ≤ ⟪c, w - v⟫} := by ext c; simp [cone]
  rw [this]
  exact isClosed_biInter fun w _ => isClosed_le continuous_const (by fun_prop)

/--
Paper: Lemma 3.2.
The pulled-back optimality cone `{g : c̄ + σ g ∈ 𝒩_v}`. -/
def gcone (cbar : E ι) (σ : ℝ) (v : E ι) : Set (E ι) := {g | cbar + σ • g ∈ cone V v}

omit [DecidableEq ι] in
lemma measurableSet_gcone (cbar : E ι) (σ : ℝ) (v : E ι) : MeasurableSet (gcone V cbar σ v) := by
  classical
  exact ((isClosed_cone V v).preimage
    (by fun_prop : Continuous fun g : E ι => cbar + σ • g)).measurableSet

omit [DecidableEq ι] in
/--
Paper: Section 2.1.
The tie set is Gaussian-null, as used in Section 2.1 and the proof
of Lemma 3.2, under the law of c = cbar + sigma g. -/
theorem gauss_nonUnique_null (cbar : E ι) {σ : ℝ} (hσ : σ ≠ 0) :
    gauss ι {g | cbar + σ • g ∈ nonUnique V} = 0 := by
  classical
  have hsub : {g | cbar + σ • g ∈ nonUnique V} ⊆
      ⋃ p ∈ V.offDiag, {g : E ι | ⟪g, p.1 - p.2⟫ = -⟪cbar, p.1 - p.2⟫ / σ} := by
    rintro g ⟨v, w, hne, hv, hw⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_offDiag, exists_prop, Prod.exists]
    refine ⟨v, w, ⟨hv.1, hw.1, hne⟩, ?_⟩
    have h1 := hv.2 w hw.1
    have h2 := hw.2 v hv.1
    have h3 : ⟪cbar + σ • g, v - w⟫ = 0 := by rw [inner_sub_right]; linarith
    rw [inner_add_left, real_inner_smul_left] at h3
    field_simp
    linarith
  refine measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).2 ?_)
  rintro ⟨v, w⟩ hp
  simp only [Finset.mem_coe, Finset.mem_offDiag] at hp
  exact gauss_hyperplane_null (sub_ne_zero.2 hp.2.2) _

omit [DecidableEq ι] in
/--
Paper: Lemma 3.2.
Off `Σ`, `g` lies in the pulled-back cone of `v` iff `v⋆(c̄ + σ g) = v`. -/
lemma mem_gcone_iff (cbar : E ι) (σ : ℝ) {g : E ι} (hg : cbar + σ • g ∉ nonUnique V)
    {v : E ι} (hv : v ∈ V) : g ∈ gcone V cbar σ v ↔ vstar V (cbar + σ • g) = v := by
  classical
  constructor
  · intro h
    have hopt : IsOpt V (cbar + σ • g) v := isOpt_iff_mem_cone.2 ⟨hv, h⟩
    exact (isUniqueOpt_of_isOpt_not_mem hopt hg).2 _ (vstar_isOpt V _)
  · intro h
    have := vstar_isOpt V (cbar + σ • g)
    rw [h] at this
    exact (isOpt_iff_mem_cone.1 this).2

omit [DecidableEq ι] in
/--
Paper: Lemma 3.2.
Almost surely, any function of `v⋆(c̄ + σ g)` splits over the pulled-back cones. -/
lemma ae_eq_sum_indicator (cbar : E ι) {σ : ℝ} (hσ : σ ≠ 0) {β : Type*} [AddCommMonoid β]
    (φ : E ι → E ι → β) :
    (fun g => φ (vstar V (cbar + σ • g)) g) =ᵐ[gauss ι]
      fun g => ∑ v ∈ V, (gcone V cbar σ v).indicator (φ v) g := by
  classical
  have hnull := gauss_nonUnique_null V cbar hσ
  have : ∀ᵐ g ∂gauss ι, cbar + σ • g ∉ nonUnique V := by
    rw [ae_iff]; simpa using hnull
  filter_upwards [this] with g hg
  rw [Finset.sum_eq_single (vstar V (cbar + σ • g))]
  · rw [Set.indicator_of_mem ((mem_gcone_iff V cbar σ hg (vstar_mem V _)).2 rfl)]
  · intro v hv hne
    exact Set.indicator_of_notMem (fun h => hne ((mem_gcone_iff V cbar σ hg hv).1 h).symm) _
  · intro h; exact absurd (vstar_mem V _) h

omit [DecidableEq ι] in
lemma integrable_exp_mul_inner (a : ℝ) (w : E ι) :
    Integrable (fun g => Real.exp (a * ⟪g, w⟫)) (gauss ι) := by
  classical
  simpa only [inner_smul_right] using integrable_exp_inner (a • w)

omit [DecidableEq ι] in
/--
Paper: (3.4).
(3.4). -/
lemma gauss_shiftCone (cbar : E ι) {σ u : ℝ} (hσ : 0 < σ) {v : E ι} (hv : v ∈ V) :
    (gauss ι).real ((fun g : E ι => cbar + σ • g) ⁻¹' shiftCone V v ((2 * u) • (center V - v))) =
      Real.exp (-2 * rho2 V * u ^ 2 / σ ^ 2) *
        ∫ g, (gcone V cbar σ v).indicator
          (fun g => Real.exp (-(2 * u / σ) * ⟪g, center V - v⟫)) g ∂gauss ι := by
  classical
  set s : E ι := (2 * u) • (center V - v)
  set t : E ι := σ⁻¹ • s
  have hset : (fun g : E ι => cbar + σ • g) ⁻¹' shiftCone V v s =
      {g | g - t ∈ gcone V cbar σ v} := by
    ext g
    simp only [Set.mem_preimage, shiftCone, gcone, Set.mem_ofPred_eq, t, smul_sub, smul_smul,
      mul_inv_cancel₀ hσ.ne', one_smul]
    rw [add_sub_assoc]
  have hnorm : ‖t‖ ^ 2 / 2 = 2 * rho2 V * u ^ 2 / σ ^ 2 := by
    rw [norm_smul, mul_pow, (shift_mem_L_norm (u := u) hv).2, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have hin : ∀ y : E ι, -⟪y, t⟫ - ‖t‖ ^ 2 / 2 =
      -(2 * rho2 V * u ^ 2 / σ ^ 2) + -(2 * u / σ) * ⟪y, center V - v⟫ := by
    intro y
    rw [hnorm]
    simp only [t, s, inner_smul_right, smul_smul]
    ring
  have hmeas := measurableSet_gcone V cbar σ v
  have hint : Integrable (fun y => Real.exp (-⟪y, t⟫ - ‖t‖ ^ 2 / 2)) (gauss ι) := by
    simp_rw [hin, Real.exp_add]
    exact (integrable_exp_mul_inner _ _).const_mul _
  rw [hset, measureReal_def, gauss_preimage_sub t hmeas,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (setIntegral_nonneg hmeas fun _ _ => (Real.exp_pos _).le),
    integral_indicator hmeas, ← integral_const_mul]
  refine setIntegral_congr_fun hmeas fun y _ => ?_
  rw [hin, Real.exp_add]
  congr 2
  ring

omit [DecidableEq ι] in
/--
Paper: Lemma 3.2.
Lemma 3.2 ((3.2)): for `u ≥ 0`,
`ℙ[dist_∞(c) ≥ u] = e^{-2ρ²u²/σ²} 𝔼 exp(-(2u/σ) ⟪g, z - v⋆(c)⟫)`. -/
theorem margin_identity (cbar : E ι) {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) :
    (gauss ι).real {g | u ≤ rinf V (cbar + σ • g)} =
      Real.exp (-2 * rho2 V * u ^ 2 / σ ^ 2) *
        ∫ g, Real.exp (-(2 * u / σ) * ⟪g, center V - vstar V (cbar + σ • g)⟫) ∂gauss ι := by
  classical
  rcases hu.eq_or_lt with rfl | hu
  · have : {g : E ι | 0 ≤ rinf V (cbar + σ • g)} = Set.univ :=
      Set.eq_univ_of_forall fun g => distP_nonneg (V := V) _ _
    simp [this]
  have hev : {g : E ι | u ≤ rinf V (cbar + σ • g)} =
      ⋃ v ∈ V, (fun g : E ι => cbar + σ • g) ⁻¹' shiftCone V v ((2 * u) • (center V - v)) := by
    rw [← Set.preimage_iUnion₂, ← rinf_superlevel_eq_iUnion (V := V) hu]
    rfl
  rw [hev, measureReal_biUnion_finset]
  · rw [Finset.sum_congr rfl fun v hv => gauss_shiftCone V cbar (u := u) hσ hv,
      ← Finset.mul_sum, ← integral_finsetSum]
    · congr 1
      exact integral_congr_ae (ae_eq_sum_indicator V cbar hσ.ne'
        (fun v g => Real.exp (-(2 * u / σ) * ⟪g, center V - v⟫))).symm
    · exact fun v _ => (integrable_exp_mul_inner _ _).indicator (measurableSet_gcone V cbar σ v)
  · intro v hv w hw hne
    exact (shiftCone_disjoint (V := V) hu hv hw hne).preimage _
  · intro v _
    exact ((isClosed_cone V v).preimage (by fun_prop :
      Continuous fun g : E ι => cbar + σ • g - (2 * u) • (center V - v))).measurableSet

omit [DecidableEq ι] in
/--
Paper: (3.2).
The integrand of (3.2) is integrable. -/
theorem integrable_margin_integrand (cbar : E ι) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    Integrable (fun g => Real.exp (-(2 * u / σ) * ⟪g, center V - vstar V (cbar + σ • g)⟫))
      (gauss ι) := by
  classical
  have h := ae_eq_sum_indicator V cbar hσ.ne'
    (fun v g => Real.exp (-(2 * u / σ) * ⟪g, center V - v⟫))
  refine Integrable.congr ?_ h.symm
  exact integrable_finsetSum _ fun v _ =>
    (integrable_exp_mul_inner _ _).indicator (measurableSet_gcone V cbar σ v)

end StabilityRadius
