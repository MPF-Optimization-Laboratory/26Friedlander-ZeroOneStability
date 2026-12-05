import StabilityRadius.Paper
import StabilityRadius.Dictionary

/-!
# Selected unnumbered manuscript claims

Selected numbered displays, table rows and applications from
M. P. Friedlander, "Smoothed analysis of stability radii over 0/1 polytopes",
2026, arXiv:2611.01584.
No entry is a numbered theorem, lemma or corollary statement; those are in
`Paper.lean`. Cited hypotheses are explicit arguments.
-/

open scoped RealInnerProductSpace ENNReal
open Finset MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace StabilityRadius.Supplement
open StabilityRadius
variable {ι : Type*} [Fintype ι] (V : Finset (E ι)) [IsZeroOne V]

variable {ιn : ℕ → Type} [∀ n, Fintype (ιn n)]
  (Vn : ∀ n, Finset (E (ιn n))) [∀ n, IsZeroOne (Vn n)]

/--
Paper: (1.1).
Display (1.1): the finite vertex minimum equals the polytope minimum. -/
theorem eq_intro_assignment (c : E ι) :
    IsLeast ((fun x => ⟪c, x⟫) '' P V) (optValue V c) :=
  optValue_isLeast_convexHull c

/--
Paper: Section 1.
Birkhoff application supporting the sentence in Section 1 that identifies the
Birkhoff polytope as the assignment feasible set, with permutation matrices as vertices.
The convex-hull identity and the attained linear minimum are both proved. -/
theorem birkhoff_application {n : ℕ} [Fact (2 ≤ n)] (C : E (Sq n)) :
    birk n = convexHull ℝ (perms n : Set (E (Sq n))) ∧
      IsLeast ((fun X => ⟪C, X⟫) '' birk n) (optValue (perms n) C) :=
  ⟨birk_eq_convexHull, assignment_eq_birkhoff C⟩

/--
Paper: Section 1.
Assignment constants used in Section 1 and Table 1. -/
theorem assignment_constants {n : ℕ} [Fact (2 ≤ n)] :
    rho2 (perms n) = n - 1 ∧ (perms n).card = n.factorial ∧ hmin (perms n) = 4 :=
  ⟨rho2_perms, card_perms, hmin_perms⟩

/--
Paper: (1.3).
Endpoint passage following (1.3): distance in one-norm equals the gap.
Lean extends the gap by zero on ties. -/
theorem dist_one_eq_gap (c : E ι) : distP V 1 c = gap V c :=
  distP_one_eq_gap c

/--
Paper: (1.4).
Assignment specialization of display (1.4). -/
theorem assignment_gap_radius {n : ℕ} [Fact (2 ≤ n)] (C : E (Sq n)) :
    4 * rinf (perms n) C ≤ gap (perms n) C ∧ gap (perms n) C ≤ 2 * n * rinf (perms n) C :=
  assignment_cone_distance_bounds C

/--
Paper: Lemma 2.1.
Differentiability remark following Lemma 2.1.
The exceptional set is precisely the set of nonunique optima. -/
theorem differentiability_remark (c : E ι) :
    DifferentiableAt ℝ (optValue V) c ↔ c ∉ nonUnique V :=
  optValue_differentiableAt_iff c

/--
Paper: Section 1.
Exactness-threshold passage in Section 1, including the endpoint. -/
theorem quadratic_exactness_threshold {c v : E ι} (hv : IsUniqueOpt V c v) {μ : ℝ} (hμ : 0 < μ) :
    IsSolution (regObj c (center V) μ) (P V) v ↔ μ ≤ 2 * rinf V c :=
  regularization_exact_iff hv hμ

/--
Paper: Section 2.1.
Assignment Hamming distances and constants in Section 2.1. -/
theorem assignment_hamming {n : ℕ} [Fact (2 ≤ n)] (π τ : Equiv.Perm (Fin n)) :
    (π ≠ τ → 2 ≤ rowsDiff π τ ∧ rowsDiff π τ ≤ n) ∧
      hamming (permMat π) (permMat τ) = 2 * rowsDiff π τ ∧
      hmin (perms n) = 4 ∧ hedge (perms n) = 2 * n :=
  ⟨two_le_rowsDiff, hamming_permMat π τ, hmin_perms, hedge_perms⟩

/--
Paper: (2.1).
Display (2.1), including the inner-product consequence. -/
theorem eq_hamming_identities {v w x : E ι} (hv : v ∈ V) (hw : w ∈ V)
    (hx : x ∈ P V) :
    ‖v - w‖ ^ 2 = hamming v w ∧ l1 (x - v) = 2 * ⟪center V - v, x - v⟫ ∧
      ‖v - center V‖ ^ 2 = rho2 V ∧ ⟪center V - v, w - v⟫ = hamming v w / 2 :=
  ⟨norm_sub_sq_eq_hamming hv hw, l1_sub_eq_two_inner hx hv, norm_sub_center_sq hv,
    inner_center_sub hv hw⟩

/--
Paper: Section 2.1.
Equidistant-center and smallest-sphere passage in Section 2.1. -/
theorem smallest_sphere (y : E ι) :
    ((∀ v ∈ V, ∀ w ∈ V, ‖v - y‖ = ‖w - y‖) ↔ y - center V ∈ (L V)ᗮ) ∧
      (y - center V ∈ (L V)ᗮ → ∀ v ∈ V, ‖v - y‖ ^ 2 = rho2 V + ‖y - center V‖ ^ 2) := by
  refine ⟨⟨sub_center_mem_orth_of_equidistant, fun hy v hv w hw => ?_⟩,
    fun hy v hv => norm_sub_sq_of_sub_center_mem_orth hv hy⟩
  have a := norm_sub_sq_of_sub_center_mem_orth hv hy
  have b := norm_sub_sq_of_sub_center_mem_orth hw hy
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (a.trans b.symm)

/--
Paper: Section 2.1.
Assignment center and radius passage in Section 2.1. -/
theorem assignment_center {n : ℕ} [Fact (2 ≤ n)] :
    center (perms n) = Jmat n ∧ rho2 (perms n) = n - 1 :=
  ⟨center_perms, rho2_perms⟩

/--
Paper: Lemma 2.3.
Center replacements following Lemma 2.3: invariance of the regularized
solution for centers in z + L-perp, the half-ones center, and the origin criterion. -/
theorem center_replacements {c y : E ι} (hy : y - center V ∈ (L V)ᗮ) {μ : ℝ} (v : E ι) :
    (IsSolution (regObj c y μ) (P V) v ↔ IsSolution (regObj c (center V) μ) (P V) v) ∧
      (half1 : E ι) - center V ∈ (L V)ᗮ ∧
      ((0 : E ι) - center V ∈ (L V)ᗮ ↔ ∃ k : ℝ, ∀ v ∈ V, l1 v = k) :=
  ⟨isSolution_regObj_center_shift hy v, half1_mem_center_add_orth,
    zero_mem_center_add_orth_iff⟩

/--
Paper: Lemma 2.3.
Assignment regularizer passage following Lemma 2.3. -/
theorem assignment_uncentered_regularizer {n : ℕ} [Fact (2 ≤ n)]
    {C : E (Sq n)} {μ : ℝ} (v : E (Sq n)) :
    IsSolution (regObj C 0 μ) (P (perms n)) v ↔
      IsSolution (regObj C (center (perms n)) μ) (P (perms n)) v :=
  isSolution_regObj_zero_perms v

/--
Paper: (3.6).
Display (3.6): the expected maximum of H_v = <g,z-v> is at most B_V. -/
theorem eq_Bn : ∫ g, Y V g ∂gauss ι ≤ B V :=
  integral_Y_le_B V

/--
Paper: (3.7).
Display (3.7) and its following width interpretation.
The identity is between expectations, not pointwise maxima. -/
theorem eq_Yn_Bn_width :
    ∫ g, Y V g ∂gauss ι = ∫ g, V.sup' (nonempty V) (fun v => ⟪g, v⟫) ∂gauss ι :=
  integral_Y_eq_width V

/--
Paper: (3.8).
Display (3.8), retaining the actual Gaussian width. -/
theorem eq_width_tail (cbar : E ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Real.exp (-2 * t * (∫ g, Y V g ∂gauss ι) - 2 * rho2 V * t ^ 2) ≤
      (gauss ι).real {g | σ * t ≤ rinf V (cbar + σ • g)} :=
  width_tail V cbar hσ ht

/--
Paper: (3.8).
Assignment width-bound formula and asymptotic following (3.8). -/
theorem assignment_Bn {n : ℕ} [Fact (2 ≤ n)] :
    B (perms n) = Real.sqrt (2 * (n - 1) * Real.log n.factorial) ∧
      Tendsto (fun n : ℕ => Real.sqrt (2 * (n - 1) * Real.log n.factorial) /
        (n * Real.sqrt (2 * Real.log n))) atTop (𝓝 1) :=
  ⟨B_perms, B_perms_asymp⟩

/--
Paper: (1.5).
Display (1.5), conditional on the explicit Gaussian BV input. -/
theorem eq_beier_vocking_gap (hBV : Cited.BeierVocking V) (cbar : E ι) {σ ε : ℝ} (hσ : 0 < σ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - ε ≤ (gauss ι).real
      {g | ε * (σ * Real.sqrt (2 * Real.pi) / (2 * Fintype.card ι)) ≤ gap V (cbar + σ • g)} :=
  beier_vocking_gap V hBV cbar hσ hε hε1

/--
Paper: Corollary 3.4.
Confidence-level asymptotic following Corollary 3.4. -/
theorem confidence_level_asymptotic {ιn : ℕ → Type*} [∀ n, Fintype (ιn n)]
    (Vn : ∀ n, Finset (E (ιn n))) [∀ n, IsZeroOne (Vn n)]
    (hcard : Tendsto (fun n => (Vn n).card) atTop atTop) {σ ε : ℝ} (hσ : 0 < σ)
    (hε : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n => (σ / (2 * B (Vn n)) * xeps (Vn n) ε) /
      (σ * Leps ε / (2 * B (Vn n)))) atTop (𝓝 1) := by
  simpa only [rbar_eq_level] using rbar_asymp Vn hcard hσ hε hε1

/--
Paper: Section 1.
Assignment specialization of the confidence-level asymptotic. -/
theorem assignment_confidence_level_asymptotic {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ => (σ / (2 * B (perms (n + 2))) * xeps (perms (n + 2)) ε) /
      (σ * Leps ε / (2 * ((n + 2 : ℕ) * Real.sqrt (2 * Real.log (n + 2 : ℕ)))))) atTop (𝓝 1) := by
  simpa only [rbar_eq_level] using rbar_assignment_asymp hσ hε hε1

/--
Paper: (4.3).
Display (4.3).
The neutral-base transfer is `tailProb_neutral` in the support library. -/
theorem eq_smoothed_mixture_centered {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    tailProb V 0 σ (σ * t) =
      Real.exp (-2 * rho2 V * t ^ 2) * ∫ g, Real.exp (-2 * t * Y V g) ∂gauss ι :=
  centered_identity V hσ ht

/--
Paper: (4.4).
Display (4.4), with explicit Gaussian concentration input. -/
theorem eq_centered_margin_sandwich (hGC : Cited.GaussianLipschitzMGF) {σ t : ℝ} (hσ : 0 < σ)
    (ht : 0 ≤ t) {ι' : Type} [Fintype ι'] (W : Finset (E ι')) [IsZeroOne W] :
    Real.exp (-2 * rho2 W * t ^ 2 - 2 * t * ∫ g, Y W g ∂gauss ι') ≤ tailProb W 0 σ (σ * t) ∧
      tailProb W 0 σ (σ * t) ≤ Real.exp (-2 * t * ∫ g, Y W g ∂gauss ι') :=
  centered_sandwich hGC hσ ht W

/--
Paper: Section 1.
Coordinate-vector radius formula: twice the radius is the spacing between
the smallest and second-smallest costs. This deterministic identity relates the
radius to the spacing discussed in Section 1; it states no asymptotic spacing law. -/
theorem coordinate_spacing [DecidableEq ι] [Fact (2 ≤ Fintype.card ι)] {c : E ι} {j : ι}
    (hj : IsUniqueOpt (coordVecs ι) c (EuclideanSpace.single j 1)) :
    rho2 (coordVecs ι) = 1 - 1 / Fintype.card ι ∧
      2 * rinf (coordVecs ι) c = (Finset.univ.erase j).inf'
        (Finset.card_pos.1 (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
          have := (Fact.out : 2 ≤ Fintype.card ι); omega)) (fun i => c i) - c j := by
  refine ⟨rho2_coordVecs, ?_⟩
  rw [rinf_coordVecs hj]; ring

/--
Paper: Section 4.2.
Cube width passage in Section 4.2.
The exact ratio is proved; its numerical enclosure is 0.67 to 0.69. -/
theorem cube_facts [DecidableEq ι] [Nonempty ι] :
    rho2 (cube ι) = Fintype.card ι / 4 ∧
      (∫ g, Y (cube ι) g ∂gauss ι) = Fintype.card ι / Real.sqrt (2 * Real.pi) ∧
      B (cube ι) = Fintype.card ι * Real.sqrt (Real.log 2 / 2) ∧
      (∫ g, Y (cube ι) g ∂gauss ι) / B (cube ι) = 1 / Real.sqrt (Real.pi * Real.log 2) ∧
      (0.67 < 1 / Real.sqrt (Real.pi * Real.log 2) ∧
        1 / Real.sqrt (Real.pi * Real.log 2) < 0.69) :=
  ⟨rho2_cube, integral_Y_cube, B_cube, integral_Y_div_B_cube,
    one_div_sqrt_pi_log_two_approx⟩

/--
Paper: Section 4.2.
Cube specialization of the weaker width condition in Section 4.2. -/
theorem cube_width_limit :
    Tendsto (fun d : ℕ => rho (cube (Fin (d + 1))) /
      ∫ g, Y (cube (Fin (d + 1))) g ∂gauss (Fin (d + 1))) atTop (𝓝 0) :=
  cube_rho_div_width

/--
Paper: Section 1.2.
Assignment mean quadratic exactness threshold in Section 1.2;
conditional on Gaussian concentration and Mordant–Segers. -/
theorem assignment_mean_threshold (hGC : Cited.GaussianLipschitzMGF)
    (hMS : Cited.MordantSegers) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun n : ℕ => (∫ g, 2 * rinf (perms (n + 2)) (σ • g) ∂gauss (Sq (n + 2))) /
      (σ / Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 * Real.log (((n + 2 : ℕ) : ℝ) ^ 2)))) atTop (𝓝 1) :=
  StabilityRadius.assignment_mean_threshold hGC hMS hσ

/--
Paper: (1.4).
Display (1.4), with the gap extended by zero on ties. -/
theorem eq_intro_gap_radius (c : E ι) :
    hmin V * rinf V c ≤ gap V c ∧ gap V c ≤ hedge V * rinf V c :=
  ⟨hmin_mul_rinf_le_gap c, gap_le_hedge_mul_rinf (edgeCone_of_isZeroOne V) c⟩

/--
Paper: (3.4).
Display (3.4), with the noncentered Gaussian base and scale.
Lean states the final expectation identity, not the intermediate density expansions,
and permits every real shift parameter. -/
theorem eq_shifted_cone_measure (cbar : E ι) {σ α : ℝ} (hσ : 0 < σ)
    {v : E ι} (hv : v ∈ V) :
    (gauss ι).real ((fun g : E ι => cbar + σ • g) ⁻¹'
      shiftCone V v ((2 * α) • (center V - v))) =
      Real.exp (-2 * rho2 V * α ^ 2 / σ ^ 2) *
        ∫ g, (gcone V cbar σ v).indicator
          (fun g => Real.exp (-(2 * α / σ) * ⟪g, center V - v⟫)) g ∂gauss ι :=
  gauss_shiftCone V cbar hσ hv

/--
Paper: (4.7).
Display (4.7): the finite sandwich has no asymptotic premise.
The concentration input is explicit. -/
theorem eq_centered_margin_scaled {ι0 : Type} [Fintype ι0]
    (W : Finset (E ι0)) [IsZeroOne W] (hGC : Cited.GaussianLipschitzMGF) {σ x : ℝ}
    (hσ : 0 < σ) (hx : 0 ≤ x) :
    Real.exp (-x - rho2 W * x ^ 2 / (2 * (∫ g, Y W g ∂gauss ι0) ^ 2)) ≤
        tailProb W 0 σ (σ / (2 * ∫ g, Y W g ∂gauss ι0) * x) ∧
      tailProb W 0 σ (σ / (2 * ∫ g, Y W g ∂gauss ι0) * x) ≤ Real.exp (-x) :=
  centered_margin_scaled W hGC hσ hx

/--
Paper: (4.6).
Display (4.6), with the explicit concentration input. -/
theorem eq_fixed_confidence_sharpness (hGC : Cited.GaussianLipschitzMGF) (hV : ExtremalHyp Vn)
    {σ ε κ : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε < 1) (hκ : 0 < κ) :
    Tendsto (fun n => ⨅ cbar : E (ιn n),
      tailProb (Vn n) cbar σ (κ * (σ / (2 * B (Vn n)) * xeps (Vn n) ε))) atTop
      (𝓝 ((1 - ε) ^ κ)) := by
  simpa only [rbar_eq_level] using fixed_confidence_sharpness Vn hGC hV hσ hε hε1 hκ

/--
Paper: (4.7).
Width-scaled limit after (4.7), at every neutral base
sequence, with the explicit concentration input. -/
theorem width_scaled_limit (hGC : Cited.GaussianLipschitzMGF)
    (hρ : Tendsto (fun n => rho (Vn n) / ∫ g, Y (Vn n) g ∂gauss (ιn n)) atTop (𝓝 0))
    (cbar : ∀ n, E (ιn n)) (hc : ∀ n, cbar n ∈ (L (Vn n))ᗮ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ}
    (hx : 0 ≤ x) :
    Tendsto (fun n => (gauss (ιn n)).real
        {g | x ≤ 2 * (∫ g', Y (Vn n) g' ∂gauss (ιn n)) / σ * rinf (Vn n) (cbar n + σ • g)})
      atTop (𝓝 (Real.exp (-x))) :=
  width_scale_limit Vn hGC hρ cbar hc hσ hx

/--
Paper: Table 1.
The cube row of Table 1, including the ambient dimension. -/
theorem table_cube [DecidableEq ι] [Nonempty ι] :
    Module.finrank ℝ (E ι) = Fintype.card ι ∧
      rho2 (cube ι) = Fintype.card ι / 4 ∧
      Real.log ((cube ι).card : ℝ) = Fintype.card ι * Real.log 2 ∧
      hmin (cube ι) = 1 ∧ hedge (cube ι) = 1 ∧
      B (cube ι) = Fintype.card ι * Real.sqrt (Real.log 2 / 2) := by
  refine ⟨finrank_euclideanSpace, rho2_cube, ?_, hmin_cube, hedge_cube, B_cube⟩
  simp [card_cube, Nat.cast_pow, Real.log_pow]

/--
Paper: Table 1.
The assignment row of Table 1, with the exact finite B_n expression.
The asymptotic cell is `assignment_Bn`. -/
theorem table_assignment {n : ℕ} [Fact (2 ≤ n)] :
    Module.finrank ℝ (E (Sq n)) = n ^ 2 ∧ rho2 (perms n) = n - 1 ∧
      Real.log ((perms n).card : ℝ) = Real.log n.factorial ∧
      hmin (perms n) = 4 ∧ hedge (perms n) = 2 * n ∧
      B (perms n) = Real.sqrt (2 * (n - 1) * Real.log n.factorial) := by
  refine ⟨?_, rho2_perms, ?_, hmin_perms, hedge_perms, B_perms⟩
  · simp [Sq, finrank_euclideanSpace, pow_two]
  · rw [card_perms]

/--
Paper: Table 1.
The coordinate-vector row of Table 1, with its exact finite B_V.
The B_V asymptotic is given separately below. -/
theorem table_coordinate_vectors [DecidableEq ι] [Fact (2 ≤ Fintype.card ι)] :
    Module.finrank ℝ (E ι) = Fintype.card ι ∧
      rho2 (coordVecs ι) = 1 - 1 / Fintype.card ι ∧
      Real.log ((coordVecs ι).card : ℝ) = Real.log (Fintype.card ι) ∧
      hmin (coordVecs ι) = 2 ∧ hedge (coordVecs ι) = 2 ∧
      B (coordVecs ι) = Real.sqrt (1 - 1 / Fintype.card ι) *
        Real.sqrt (2 * Real.log (Fintype.card ι)) := by
  refine ⟨finrank_euclideanSpace, rho2_coordVecs, ?_, hmin_coordVecs, hedge_coordVecs, ?_⟩
  · rw [coordVecs_card]
  · rw [B, rho, rho2_coordVecs, coordVecs_card]

/--
Paper: Table 1.
The B_V asymptotic in the coordinate-vector row of Table 1.
No cited hypothesis is needed. -/
theorem table_coordinate_B_asymptotic :
    Tendsto (fun d : ℕ => B (coordVecs (Fin (d + 2))) /
      Real.sqrt (2 * Real.log (d + 2 : ℕ))) atTop (𝓝 1) :=
  B_coordVecs_asymp

/--
Paper: (3.5).
Both inequalities of display (3.5), with no cited analytic input. -/
theorem eq_jensen (cbar : E ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    Real.exp (-2 * t * ∫ g, Y V g ∂gauss ι) ≤
        ∫ g, Real.exp (-2 * t * Y V g) ∂gauss ι ∧
      (∫ g, Real.exp (-2 * t * Y V g) ∂gauss ι) ≤
        ∫ g, Real.exp (-2 * t * ⟪g, center V - vstar V (cbar + σ • g)⟫) ∂gauss ι :=
  jensen_chain V cbar hσ ht

/--
Paper: Corollary 3.4.
Monotonicity of the lower bound, in the passage before Corollary 3.4. -/
theorem bound_monotonicity :
    AntitoneOn (fun t : ℝ => Real.exp (-2 * t * B V - 2 * rho2 V * t ^ 2)) (Set.Ici 0) :=
  tail_lower_antitone V

/--
Paper: Figure 5.1.
The gap/radius range underlying the normalized ratio in the caption of Figure 5.1.
The caption uses gap divided by twice the radius.
This is a deterministic bound. -/
theorem gap_radius_ratio {c : E ι} (hc : 0 < rinf V c) :
    hmin V ≤ gap V c / rinf V c ∧ gap V c / rinf V c ≤ hedge V :=
  gap_div_radius_bounds V (edgeCone_of_isZeroOne V) hc

/--
Paper: Section 1.
Assignment exponential survival limit mentioned in Section 1.
The cited concentration and expected-optimum inputs are explicit. -/
theorem assignment_exponential_limit (hGC : Cited.GaussianLipschitzMGF)
    (hMS : Cited.MordantSegers) (cbar : ∀ n, E (Sq (n + 2)))
    (hc : ∀ n, cbar n ∈ (L (perms (n + 2)))ᗮ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun n => ⨆ x ∈ Set.Ici (0 : ℝ),
      |(gauss (Sq (n + 2))).real
        {g | x ≤ 2 * B (perms (n + 2)) / σ * rinf (perms (n + 2)) (cbar n + σ • g)} -
          Real.exp (-x)|) atTop (𝓝 0) :=
  centered_margin_limit (fun n => perms (n + 2)) hGC (assignment_extremalHyp hMS) cbar hc hσ

/--
Paper: (4.6).
Assignment sharpness specialization of (4.6).
The cited inputs are explicit. -/
theorem assignment_confidence_sharpness (hGC : Cited.GaussianLipschitzMGF)
    (hMS : Cited.MordantSegers) {σ ε κ : ℝ} (hσ : 0 < σ) (hε : 0 < ε)
    (hε1 : ε < 1) (hκ : 0 < κ) :
    Tendsto (fun n => ⨅ cbar : E (Sq (n + 2)),
      tailProb (perms (n + 2)) cbar σ (κ * (σ / (2 * B (perms (n + 2))) * xeps (perms (n + 2)) ε)))
        atTop (𝓝 ((1 - ε) ^ κ)) := by
  simpa only [rbar_eq_level] using fixed_confidence_sharpness (fun n => perms (n + 2)) hGC
    (assignment_extremalHyp hMS) hσ hε hε1 hκ

/--
Paper: Section 4.2.
The order of the two cube levels in Section 4.2: prescribed-confidence
level divided by width-based level. -/
theorem cube_level_ratio {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun d : ℕ => (σ / (2 * B (cube (Fin (d + 1)))) * xeps (cube (Fin (d + 1))) ε) /
      (σ * Leps ε / (2 * ∫ g, Y (cube (Fin (d + 1))) g ∂gauss (Fin (d + 1)))))
      atTop (𝓝 (1 / Real.sqrt (Real.pi * Real.log 2))) := by
  simpa only [rbar_eq_level] using cube_confidence_level_ratio hσ hε hε1

/--
Paper: Section 4.2.
Pointwise cube center and Gaussian maximum in Section 4.2. -/
theorem cube_pointwise [DecidableEq ι] [Nonempty ι] (g : E ι) :
    center (cube ι) = half1 ∧ Y (cube ι) g = ∑ i, |g i| / 2 :=
  ⟨center_cube, Y_cube g⟩

/--
Paper: Corollary 3.5.
Assignment safe-scale order following Corollary 3.5. -/
theorem assignment_safe_scale_order (t : ℕ → ℝ)
    (ht : Tendsto (fun n => t n * B (perms (n + 2))) atTop (𝓝 0)) :
    Tendsto (fun n => t n * ((n + 2 : ℕ) * Real.sqrt (2 * Real.log (n + 2 : ℕ))))
      atTop (𝓝 0) :=
  StabilityRadius.assignment_safe_scale_order t ht

/--
Paper: (4.7).
The weaker width condition following (4.7) follows from the
extremal hypotheses, without a concentration input. -/
theorem extremal_implies_width_condition (hV : ExtremalHyp Vn) :
    Tendsto (fun n => rho (Vn n) / ∫ g, Y (Vn n) g ∂gauss (ιn n)) atTop (𝓝 0) :=
  StabilityRadius.ExtremalHyp.rho_div_width Vn hV

/--
Paper: (4.6).
Neutral-base moving-threshold consequence of (4.6). -/
theorem neutral_confidence_sharpness (hGC : Cited.GaussianLipschitzMGF)
    (hV : ExtremalHyp Vn) (cbar : ∀ n, E (ιn n))
    (hc : ∀ n, cbar n ∈ (L (Vn n))ᗮ) {σ ε κ : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε < 1) (hκ : 0 < κ) :
    Tendsto (fun n => tailProb (Vn n) (cbar n) σ (κ * (σ / (2 * B (Vn n)) * xeps (Vn n) ε)))
      atTop (𝓝 ((1 - ε) ^ κ)) := by
  simpa only [rbar_eq_level] using
    StabilityRadius.neutral_confidence_sharpness Vn hGC hV cbar hc hσ hε hε1 hκ

/--
Paper: Section 4.2.
The strict confidence failure for κ > 1 in Section 4.2, uniformly over
all neutral bases at each sufficiently large index. -/
theorem enlarged_confidence_eventually_neutral (hGC : Cited.GaussianLipschitzMGF)
    (hV : ExtremalHyp Vn) {σ ε κ : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε < 1)
    (hκ : 1 < κ) :
    ∀ᶠ n in atTop, ∀ cbar ∈ (L (Vn n))ᗮ,
      tailProb (Vn n) cbar σ (κ * (σ / (2 * B (Vn n)) * xeps (Vn n) ε)) < 1 - ε := by
  simpa only [rbar_eq_level] using
    StabilityRadius.enlarged_confidence_eventually_neutral Vn hGC hV hσ hε hε1 hκ

/--
Paper: Section 4.2.
The moving-threshold sharpness limit along nearly neutral bases in Section 4.2. -/
theorem near_neutral_confidence_sharpness (hGC : Cited.GaussianLipschitzMGF)
    (hV : ExtremalHyp Vn) (cbar : ∀ n, E (ιn n)) {σ ε κ : ℝ} (hσ : 0 < σ)
    (hε : 0 < ε) (hε1 : ε < 1) (hκ : 0 < κ)
    (hA : Tendsto (fun n => costRange (Vn n) (cbar n) / (σ * B (Vn n))) atTop (𝓝 0)) :
    Tendsto (fun n => tailProb (Vn n) (cbar n) σ (κ * (σ / (2 * B (Vn n)) * xeps (Vn n) ε)))
      atTop (𝓝 ((1 - ε) ^ κ)) := by
  simpa only [rbar_eq_level] using
    StabilityRadius.near_neutral_confidence_sharpness Vn hGC hV cbar hσ hε hε1 hκ hA

/--
Paper: Section 4.2.
The eventual strict confidence failure along nearly neutral bases in Section 4.2. -/
theorem enlarged_confidence_eventually_near_neutral (hGC : Cited.GaussianLipschitzMGF)
    (hV : ExtremalHyp Vn) (cbar : ∀ n, E (ιn n)) {σ ε κ : ℝ} (hσ : 0 < σ)
    (hε : 0 < ε) (hε1 : ε < 1) (hκ : 1 < κ)
    (hA : Tendsto (fun n => costRange (Vn n) (cbar n) / (σ * B (Vn n))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      tailProb (Vn n) (cbar n) σ (κ * (σ / (2 * B (Vn n)) * xeps (Vn n) ε)) < 1 - ε := by
  simpa only [rbar_eq_level] using
    StabilityRadius.enlarged_confidence_eventually_near_neutral Vn hGC hV cbar hσ hε hε1 hκ hA

/--
Paper: Section 4.2.
Width-level sharpness consequence in Section 4.2; together with
`enlarged_confidence_lt`, the limit is strictly below 1-epsilon for κ > 1. -/
theorem width_confidence_sharpness (hGC : Cited.GaussianLipschitzMGF)
    (hρ : Tendsto (fun n => rho (Vn n) / ∫ g, Y (Vn n) g ∂gauss (ιn n)) atTop (𝓝 0))
    (cbar : ∀ n, E (ιn n)) (hc : ∀ n, cbar n ∈ (L (Vn n))ᗮ) {σ ε κ : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε < 1) (hκ : 0 < κ) :
    Tendsto (fun n => tailProb (Vn n) (cbar n) σ
      (σ * (κ * Leps ε) / (2 * ∫ g, Y (Vn n) g ∂gauss (ιn n))))
      atTop (𝓝 ((1 - ε) ^ κ)) :=
  StabilityRadius.width_confidence_sharpness Vn hGC hρ cbar hc hσ hε hε1 hκ

/--
Paper: Section 4.2.
For κ greater than one, the sharpness limit is strictly below confidence 1-epsilon,
as in Section 4.2. -/
theorem enlarged_confidence_lt {ε κ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hκ : 1 < κ) :
    (1 - ε) ^ κ < 1 - ε :=
  StabilityRadius.enlarged_confidence_lt hε hε1 hκ

/--
Paper: Figure 5.1.
The normalized assignment ratio in the caption of Figure 5.1, at positive radius.
This is a deterministic bound. -/
theorem assignment_gap_threshold_ratio {n : ℕ} [Fact (2 ≤ n)] {C : E (Sq n)}
    (hC : 0 < rinf (perms n) C) :
    2 ≤ gap (perms n) C / (2 * rinf (perms n) C) ∧
      gap (perms n) C / (2 * rinf (perms n) C) ≤ n := by
  have hh := assignment_cone_distance_bounds C
  have hp : 0 < 2 * rinf (perms n) C := by positivity
  constructor
  · apply (le_div_iff₀ hp).2
    linarith [hh.1]
  · apply (div_le_iff₀ hp).2
    nlinarith [hh.2]


end StabilityRadius.Supplement
