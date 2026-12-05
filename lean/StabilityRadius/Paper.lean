import StabilityRadius.Dictionary
import StabilityRadius.EdgeCone

/-!
# Numbered manuscript statements

This is the start-here interface to the eleven numbered theorem, lemma and corollary
statements of
M. P. Friedlander, "Smoothed analysis of stability radii over 0/1 polytopes",
2026, arXiv:2611.01584. Statement and equation numbers are those of version 2.
The statements follow manuscript order. Each group includes
every part and names its contained displays. Supporting proofs are in the
support library; selected unnumbered claims are in `Supplement.lean`.

The ambient cost space is `E ι = EuclideanSpace ℝ ι`. The standard Gaussian law is
`gauss ι`, and `.real` denotes real-valued probability. Thus
`(gauss ι).real {g | α ≤ rinf V (cbar + σ • g)}` is the radius survival probability
`tailProb V cbar σ α` used in the support files. All probabilities below use the
expanded measure notation. The dictionary records the notation and the zero-on-ties
extension of the gap. For sequences, the coordinate
type `κ n` may vary with the index. Cited inputs are explicit hypotheses.
-/

open scoped RealInnerProductSpace ENNReal
open Finset MeasureTheory ProbabilityTheory Filter Topology

noncomputable section
namespace StabilityRadius.Paper
open StabilityRadius

variable {ι : Type*} [Fintype ι] (V : Finset (E ι)) [IsZeroOne V]

section sequences
variable {κ : ℕ → Type} [∀ n, Fintype (κ n)]
  (Vn : ∀ n, Finset (E (κ n))) [∀ n, IsZeroOne (Vn n)]

/--
Paper: Lemma 2.1 — Hamming identities, the display and its consequence.
Displays: (2.1).

For vertices v and w and a point x of the polytope, the squared Euclidean
distance from v to w is their Hamming distance, the one-norm of x - v is twice
the inner product of z - v with x - v, and the squared distance from v to z is
rho squared. In particular, the inner product of z - v with w - v is half the
Hamming distance.

Lean interpretation: `hamming v w` is by definition the one-norm of v - w, so the first
conjunct is the first identity. `center V` is z and `rho2 V` is rho squared.
Cited inputs: none.
Proof: `StabilityRadius.norm_sub_sq_eq_hamming`, `StabilityRadius.l1_sub_eq_two_inner`,
`StabilityRadius.norm_sub_center_sq` and `StabilityRadius.inner_center_sub` in `Basic.lean`.
-/
theorem lem_hamming_identities {v w x : E ι} (hv : v ∈ V) (hw : w ∈ V) (hx : x ∈ P V) :
    ‖v - w‖ ^ 2 = hamming v w ∧ l1 (x - v) = 2 * ⟪center V - v, x - v⟫ ∧
      ‖v - center V‖ ^ 2 = rho2 V ∧ ⟪center V - v, w - v⟫ = hamming v w / 2 :=
  ⟨norm_sub_sq_eq_hamming hv hw, l1_sub_eq_two_inner hx hv, norm_sub_center_sq hv,
    inner_center_sub hv hw⟩

/--
Paper: Lemma 2.1 — Hamming identities, equidistant points and the smallest sphere.
Displays: none.

A point y is equidistant from all vertices exactly when it lies in z + L-perp.
The point z is the center of the smallest sphere through every vertex, and rho
is its radius.

Lean interpretation: membership in z + L-perp is `y - center V ∈ (L V)ᗮ`. The second
conjunct takes any sphere through every vertex, with center y and radius r: its radius
is at least rho, with equality only when y is z. The sphere of radius rho about z
passes through every vertex by the third identity of `lem_hamming_identities`.
Cited inputs: none.
Proof: `StabilityRadius.sub_center_mem_orth_of_equidistant` and
`StabilityRadius.norm_sub_sq_of_sub_center_mem_orth` in `Basic.lean`.
-/
theorem lem_hamming_identities_sphere (y : E ι) :
    ((∀ v ∈ V, ∀ w ∈ V, ‖v - y‖ = ‖w - y‖) ↔ y - center V ∈ (L V)ᗮ) ∧
      ∀ r : ℝ, (∀ v ∈ V, ‖v - y‖ = r) →
        rho2 V ≤ r ^ 2 ∧ (r ^ 2 = rho2 V → y = center V) := by
  have hiff : (∀ v ∈ V, ∀ w ∈ V, ‖v - y‖ = ‖w - y‖) ↔ y - center V ∈ (L V)ᗮ := by
    refine ⟨sub_center_mem_orth_of_equidistant, fun hy v hv w hw => ?_⟩
    have a := norm_sub_sq_of_sub_center_mem_orth hv hy
    have b := norm_sub_sq_of_sub_center_mem_orth hw hy
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (a.trans b.symm)
  refine ⟨hiff, fun r hr => ?_⟩
  have hy : y - center V ∈ (L V)ᗮ :=
    hiff.1 fun v hv w hw => (hr v hv).trans (hr w hw).symm
  obtain ⟨v, hv⟩ : V.Nonempty :=
    Finset.card_pos.1 (lt_of_lt_of_le two_pos (IsZeroOne.two_le_card (V := V)))
  have h := norm_sub_sq_of_sub_center_mem_orth hv hy
  rw [hr v hv] at h
  refine ⟨by rw [h]; exact le_add_of_nonneg_right (sq_nonneg _), fun he => ?_⟩
  have h0 : ‖y - center V‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))

/--
Paper: Lemma 2.2 — Stability radius and distance to non-uniqueness, part (i).
Displays: (2.2).

For a unique optimum v, the distance to ties is the minimum excess cost
divided by the conjugate norm of the competing vertex difference.

Lean interpretation: The exponent `dualExp p = 1 - (p⁻¹).toReal` encodes 1/q, including both
endpoints. The finite minimum is `minRatio`; the dictionary expands it.
Cited inputs: none.
Proof: `StabilityRadius.distP_eq_minRatio` in `Distance.lean`.
-/
theorem lem_nonuniqueness_distance_formula {p : ℝ≥0∞} (hp : 1 ≤ p) {c v : E ι}
    (hv : IsUniqueOpt V c v) :
    distP V p c = minRatio V p c v :=
  distP_eq_minRatio hp hv

/--
Paper: Lemma 2.2 — Stability radius and distance to non-uniqueness, part (i).
Displays: (2.2).

The distance is the largest closed-ball radius preserving optimality.
Every perturbation strictly inside that radius preserves the unique optimum.

Lean interpretation: `IsGreatest` includes attainment of the maximum allowed radius.
The exponent p ranges from one to infinity.
Cited inputs: none.
Proof: `StabilityRadius.distP_isGreatest` and `StabilityRadius.isUniqueOpt_add_of_pnorm_lt`
in `Distance.lean`.
-/
theorem lem_nonuniqueness_distance_radius {p : ℝ≥0∞} (hp : 1 ≤ p) {c v : E ι}
    (hv : IsUniqueOpt V c v) :
    IsGreatest {r : ℝ | 0 ≤ r ∧ ∀ e, pnorm p e ≤ r → IsOpt V (c + e) v} (distP V p c) ∧
      ∀ e, pnorm p e < distP V p c → IsUniqueOpt V (c + e) v :=
  ⟨distP_isGreatest hp hv, fun _ he => isUniqueOpt_add_of_pnorm_lt hp hv he⟩

/--
Paper: Lemma 2.2 — Stability radius and distance to non-uniqueness, part (ii).
Displays: (2.3).

The stability radius is both the all-vertex and the adjacent-vertex minimum
of the excess-cost-to-Hamming-distance ratios.

Lean interpretation: `IsLeast` states each attained minimum. Adjacency is the exposed-pair
criterion.
Cited inputs: none.
Proof: `StabilityRadius.rinf_isLeast_ratios` and `StabilityRadius.rinf_isLeast_adjacent_ratios`
in `Distance.lean`.
-/
theorem lem_nonuniqueness_distance_adjacent {c v : E ι} (hv : IsUniqueOpt V c v) :
    IsLeast {r | ∃ w ∈ V, w ≠ v ∧ r = (⟪c, w⟫ - ⟪c, v⟫) / hamming w v} (rinf V c) ∧
      IsLeast {r | ∃ w, Adjacent V v w ∧
        r = (⟪c, w⟫ - ⟪c, v⟫) / hamming w v} (rinf V c) :=
  ⟨rinf_isLeast_ratios hv, rinf_isLeast_adjacent_ratios (edgeCone_of_isZeroOne V) hv⟩

/--
Paper: Lemma 2.2 — Stability radius and distance to non-uniqueness, part (ii).
Displays: (2.4).

The stability radius is the largest alpha such that the excess cost over v
is at least alpha times the one-norm distance, at every point of the polytope.

Lean interpretation: `P V` is the whole convex hull. `IsGreatest` includes the endpoint.
Cited inputs: none.
Proof: `StabilityRadius.rinf_isGreatest_weakSharp` in `Distance.lean`.
-/
theorem lem_nonuniqueness_distance_weakSharp {c v : E ι} (hv : IsUniqueOpt V c v) :
    IsGreatest {α : ℝ | ∀ x ∈ P V, α * l1 (x - v) ≤ ⟪c, x - v⟫} (rinf V c) :=
  rinf_isGreatest_weakSharp hv

/--
Paper: Corollary 2.3 — Gap and radius.
Displays: (2.5).

The gap lies between the stability radius times the least vertex Hamming
distance and the stability radius times the greatest edge Hamming distance.

Lean interpretation: Lean extends the gap by zero on ties, so the same inequality holds for
every cost.
Cited inputs: none.
Proof: `StabilityRadius.hmin_mul_rinf_le_gap` and `StabilityRadius.gap_le_hedge_mul_rinf`
in `Distance.lean`.
-/
theorem cor_gap_radius (c : E ι) :
    hmin V * rinf V c ≤ gap V c ∧ gap V c ≤ hedge V * rinf V c :=
  ⟨hmin_mul_rinf_le_gap c, gap_le_hedge_mul_rinf (edgeCone_of_isZeroOne V) c⟩

/--
Paper: Lemma 2.4 — Radius regions and quadratic exactness.
Displays: none (uses (2.6)).

For positive alpha and a vertex v, radius at least alpha with v optimal,
membership in the cone translated by 2 alpha (z-v), and exact quadratic
regularization with parameter 2 alpha are equivalent. They imply uniqueness.

Lean interpretation: `List.TFAE` expresses the three equivalent conditions. `IsSolution`
means the unique minimizer over the convex hull.
Cited inputs: none.
Proof: `StabilityRadius.margin_forms` and `StabilityRadius.margin_forms_unique`
in `Regularization.lean`.
-/
theorem lem_margin_forms {α : ℝ} (hα : 0 < α) {v : E ι} (hv : v ∈ V) (c : E ι) :
    List.TFAE [IsOpt V c v ∧ α ≤ rinf V c,
      c ∈ shiftCone V v ((2 * α) • (center V - v)),
      IsSolution (regObj c (center V) (2 * α)) (P V) v] ∧
      (IsOpt V c v ∧ α ≤ rinf V c → IsUniqueOpt V c v) :=
  ⟨margin_forms hα hv c, margin_forms_unique hα⟩

/--
Paper: Theorem 3.1 — Uniform lower tail for the stability radius.
Displays: (3.1).

For every base cost, positive sigma and positive t, the probability of radius
at least sigma t is at least exp(-2t B_V - 2 rho² t²).

Lean interpretation: The standing instance `[IsZeroOne V]` supplies the binary vertices and the
cardinality assumption.
Cited inputs: none.
Proof: `StabilityRadius.probably_exact` in `Tail.lean`.
-/
theorem thm_probably_exact (cbar : E ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Real.exp (-2 * t * (rho V * Real.sqrt (2 * Real.log V.card)) - 2 * rho2 V * t ^ 2) ≤
      (gauss ι).real {g | σ * t ≤ rinf V (cbar + σ • g)} :=
  probably_exact V cbar hσ ht

/--
Paper: Lemma 3.2 — Gaussian radius identity.
Displays: (3.2).

At every nonnegative alpha, the radius survival probability equals the
Gaussian selected-vertex expectation times exp(-2 rho² alpha²/sigma²).

Lean interpretation: The selected optimal vertex `vstar` is defined also on ties, which form
a Gaussian-null set. The coefficient is exactly 2 alpha / sigma.
Cited inputs: none.
Proof: `StabilityRadius.margin_identity` in `GaussianShift.lean`.
-/
theorem lem_margin_identity (cbar : E ι) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 ≤ α) :
    (gauss ι).real {g | α ≤ rinf V (cbar + σ • g)} =
      Real.exp (-2 * rho2 V * α ^ 2 / σ ^ 2) *
        ∫ g, Real.exp (-(2 * α / σ) * ⟪g, center V - vstar V (cbar + σ • g)⟫) ∂gauss ι :=
  margin_identity V cbar hσ hα

/--
Paper: Corollary 3.3 — Random base costs and anisotropic noise.
Displays: none.

The uniform lower tail holds with an arbitrary random base independent
of the standard Gaussian perturbation.

Lean interpretation: Independence is encoded by the product measure `ν.prod (gauss ι)`.
No moment condition on the base law is assumed.
Cited inputs: none.
Proof: `StabilityRadius.random_base` in `Tail.lean`.
-/
theorem cor_random_base (ν : Measure (E ι)) [IsProbabilityMeasure ν] {σ t : ℝ} (hσ : 0 < σ)
    (ht : 0 < t) :
    Real.exp (-2 * t * B V - 2 * rho2 V * t ^ 2) ≤
      (ν.prod (gauss ι)).real {p | σ * t ≤ rinf V (p.1 + σ • p.2)} :=
  random_base V ν hσ ht

/--
Paper: Corollary 3.3 — Random base costs and anisotropic noise.
Displays: none.

The same lower tail holds for a Gaussian cost whose covariance dominates
sigma² times the identity, including sigma² equal to its least eigenvalue.

Lean interpretation: Lean states covariance domination in every direction, rather than
introducing a spectral definition of the least eigenvalue. This harmless
generalization permits every positive sigma satisfying that domination.
Cited inputs: none.
Proof: `StabilityRadius.anisotropic` in `Tail.lean`.
-/
theorem cor_random_base_gaussian (μ : Measure (E ι)) [IsGaussian μ] {σ t : ℝ} (hσ : 0 < σ)
    (ht : 0 < t) (hcov : ∀ x : E ι, σ ^ 2 * ‖x‖ ^ 2 ≤ Var[fun c => ⟪x, c⟫; μ]) :
    Real.exp (-2 * t * B V - 2 * rho2 V * t ^ 2) ≤ μ.real {c | σ * t ≤ rinf V c} :=
  anisotropic V μ hσ ht hcov

/--
Paper: Corollary 3.4 — Radius tail and prescribed confidence, part (i).
Displays: (3.9).

For positive x, the radius level sigma x / (2B_V) has survival probability
at least exp(-x - x²/(4 log |V|)), uniformly in the base cost.

Lean interpretation: The standing instance `[IsZeroOne V]` supplies the binary vertices and the
cardinality assumption.
Cited inputs: none.
Proof: `StabilityRadius.scale_free_tail` in `Corollaries.lean`.
-/
theorem cor_fixed_confidence_i (cbar : E ι) {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    Real.exp (-x - x ^ 2 / (4 * Real.log V.card)) ≤
        (gauss ι).real {g | σ / (2 * B V) * x ≤ rinf V (cbar + σ • g)} :=
  (scale_free_tail V cbar hσ hx).1

/--
Paper: Corollary 3.4 — Radius tail and prescribed confidence, part (ii).
Displays: (3.10).

For every epsilon strictly between zero and one, the prescribed radius
level sigma x_epsilon / (2B_V) has probability at least 1-epsilon, uniformly
in the base cost.

Lean interpretation: `xeps` and `Leps` are the displayed x_epsilon and L_epsilon.
Their defining expressions are checked in the dictionary.
Cited inputs: none.
Proof: `StabilityRadius.fixed_confidence` in `Corollaries.lean`.
-/
theorem cor_fixed_confidence_ii (cbar : E ι) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε < 1) :
    1 - ε ≤ (gauss ι).real {g | σ / (2 * B V) * xeps V ε ≤ rinf V (cbar + σ • g)} := by
  simpa only [rbar_eq_level] using (fixed_confidence V cbar hσ hε hε1).1

/--
Paper: Corollary 3.5 — Stability radius with vanishing failure probability, finite bound.
Displays: none.

For every positive sequence t_n, set delta_n = 2t_n B_n +
(t_n B_n)²/log |V_n|. At every index and every base, the radius reaches
sigma t_n with probability at least 1-delta_n.

Lean interpretation: `safeExponent` is exactly the manuscript exponent delta_n.
This finite bound assumes no convergence of t_n B_n.
Cited inputs: none.
Proof: `StabilityRadius.safe_scale_bound` in `Corollaries.lean`.
-/
theorem cor_safe_scale_bound (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) {σ : ℝ} (hσ : 0 < σ) :
    ∀ n (cbar : E (κ n)), 1 - safeExponent (Vn n) (t n) ≤
      (gauss (κ n)).real {g | σ * t n ≤ rinf (Vn n) (cbar + σ • g)} :=
  fun n cbar => safe_scale_bound (Vn n) cbar hσ (ht n)

/--
Paper: Corollary 3.5 — Stability radius with vanishing failure probability, iff.
Displays: none.

For a positive sequence t_n, the exponents delta_n tend to zero if and
only if t_n B_n tends to zero.

Lean interpretation: `safeExponent` denotes the displayed exponent delta_n.
Cited inputs: none.
Proof: `StabilityRadius.safeExponent_tendsto_zero_iff` in `Corollaries.lean`.
-/
theorem cor_safe_scale_iff (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) :
    Tendsto (fun n => safeExponent (Vn n) (t n)) atTop (𝓝 0) ↔
      Tendsto (fun n => t n * B (Vn n)) atTop (𝓝 0) :=
  safeExponent_tendsto_zero_iff Vn t (fun n => (ht n).le)

/--
Paper: Corollary 4.1 — Extremal base costs and exponential limit, part (i).
Displays: none.

For positive sigma and alpha, the minimum over base costs of the radius
survival probability is its zero-base value. A base attains that minimum
exactly when it is neutral.

Lean interpretation: `IsLeast` expresses the attained minimum; neutrality means
membership in `(L V)ᗮ`. The radius level is α.
Cited inputs: none.
Proof: `StabilityRadius.extremal_base_i` in `Corollaries.lean`.
-/
theorem cor_extremal_base_i {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    IsLeast (Set.range fun cbar => (gauss ι).real {g | α ≤ rinf V (cbar + σ • g)})
        ((gauss ι).real {g | α ≤ rinf V (σ • g)}) ∧
      ∀ cbar, (gauss ι).real {g | α ≤ rinf V (cbar + σ • g)} =
        (gauss ι).real {g | α ≤ rinf V (σ • g)} ↔ cbar ∈ (L V)ᗮ := by
  simpa only [tailProb, zero_add] using extremal_base_i V hσ hα

/--
Paper: Corollary 4.1 — Extremal base costs and exponential limit, part (ii), rate.
Displays: (4.1).

At every neutral-base sequence satisfying `|V_n| → ∞` and `E Y_n / B_n → 1`,
the negative log survival probability is asymptotic to 2t_n B_n for each
positive sequence with rho_n² t_n / B_n tending to zero.

Lean interpretation: `ExtremalHyp` expands to `|V_n| → ∞` and `E Y_n / B_n → 1` in the
dictionary.
Cited inputs: `hGC : Cited.GaussianLipschitzMGF`.
Proof: `StabilityRadius.centered_margin_rate` in `Corollaries.lean`.
-/
theorem cor_extremal_base_ii_rate (hGC : Cited.GaussianLipschitzMGF) (hV : ExtremalHyp Vn)
    (cbar : ∀ n, E (κ n)) (hc : ∀ n, cbar n ∈ (L (Vn n))ᗮ) {σ : ℝ} (hσ : 0 < σ)
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (hρ : Tendsto (fun n => rho2 (Vn n) * t n / B (Vn n)) atTop (𝓝 0)) :
    Tendsto (fun n =>
      -Real.log ((gauss (κ n)).real {g | σ * t n ≤ rinf (Vn n) (cbar n + σ • g)}) /
        (2 * t n * B (Vn n)))
      atTop (𝓝 1) :=
  centered_margin_rate Vn hGC hV cbar hc hσ t ht hρ

/--
Paper: Corollary 4.1 — Extremal base costs and exponential limit, part (ii), survival limit.
Displays: (4.2).

At every neutral-base sequence satisfying `|V_n| → ∞` and `E Y_n / B_n → 1`,
the supremum over all nonnegative x of the survival error tends to zero.

Lean interpretation: `ExtremalHyp` expands to `|V_n| → ∞` and `E Y_n / B_n → 1` in the
dictionary.
Cited inputs: `hGC : Cited.GaussianLipschitzMGF`.
Proof: `StabilityRadius.centered_margin_limit` in `Corollaries.lean`.
-/
theorem cor_extremal_base_ii_limit (hGC : Cited.GaussianLipschitzMGF) (hV : ExtremalHyp Vn)
    (cbar : ∀ n, E (κ n)) (hc : ∀ n, cbar n ∈ (L (Vn n))ᗮ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun n => ⨆ x ∈ Set.Ici (0 : ℝ),
        |(gauss (κ n)).real {g | x ≤ 2 * B (Vn n) / σ * rinf (Vn n) (cbar n + σ • g)} -
          Real.exp (-x)|) atTop (𝓝 0) :=
  centered_margin_limit Vn hGC hV cbar hc hσ

/--
Paper: Corollary 4.1 — Extremal base costs and exponential limit, part (ii), mean.
Displays: none.

At every neutral-base sequence satisfying `|V_n| → ∞` and `E Y_n / B_n → 1`,
the expected radius is asymptotic to sigma / (2B_n).

Lean interpretation: `ExtremalHyp` expands to `|V_n| → ∞` and `E Y_n / B_n → 1` in the
dictionary.
Cited inputs: `hGC : Cited.GaussianLipschitzMGF`.
Proof: `StabilityRadius.centered_mean` in `Corollaries.lean`.
-/
theorem cor_extremal_base_ii_mean (hGC : Cited.GaussianLipschitzMGF) (hV : ExtremalHyp Vn)
    (cbar : ∀ n, E (κ n)) (hc : ∀ n, cbar n ∈ (L (Vn n))ᗮ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun n => (∫ g, rinf (Vn n) (cbar n + σ • g) ∂gauss (κ n)) / (σ / (2 * B (Vn n))))
      atTop (𝓝 1) :=
  centered_mean Vn hGC hV cbar hc hσ

/--
Paper: Corollary 4.2 — Nearly neutral base costs, finite upper bound.
Displays: (4.5).

For every base cost and nonnegative x, survival at sigma x/(2B_V) is at
most exp(-(x/B_V)(E Y_V - A_V(base)/sigma)).

Lean interpretation: `costRange` is A_V. This finite bound requires no asymptotic hypothesis.
Its coordinate type lies in `Type`, as in the explicit concentration input; the
finite statements without that input allow arbitrary universes.
Cited inputs: `hGC : Cited.GaussianLipschitzMGF`.
Proof: `StabilityRadius.near_neutral_bound` in `Corollaries.lean`.
-/
theorem cor_near_neutral_bound {ι0 : Type} [Fintype ι0]
    (W : Finset (E ι0)) [IsZeroOne W] (hGC : Cited.GaussianLipschitzMGF) (cbar : E ι0)
    {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) :
    (gauss ι0).real {g | σ / (2 * B W) * x ≤ rinf W (cbar + σ • g)} ≤
      Real.exp (-x / B W * ((∫ g, Y W g ∂gauss ι0) - costRange W cbar / σ)) :=
  near_neutral_bound W hGC cbar hσ hx

/--
Paper: Corollary 4.2 — Nearly neutral base costs, survival limit.
Displays: none.

Under `|V_n| → ∞`, `E Y_n / B_n → 1` and A_V(base) = o(sigma B_n),
the scaled radius survival probability tends to exp(-x) at every x at least zero.

Lean interpretation: Convergence in distribution is expressed by survival probabilities
at every nonnegative threshold. `ExtremalHyp` gives the two vertex-set limits.
Cited inputs: `hGC : Cited.GaussianLipschitzMGF`.
Proof: `StabilityRadius.near_neutral` in `Corollaries.lean`.
-/
theorem cor_near_neutral_limit (hGC : Cited.GaussianLipschitzMGF) (hV : ExtremalHyp Vn)
    (cbar : ∀ n, E (κ n)) {σ : ℝ} (hσ : 0 < σ)
    (hA : Tendsto (fun n => costRange (Vn n) (cbar n) / (σ * B (Vn n))) atTop (𝓝 0)) :
    ∀ x, 0 ≤ x → Tendsto (fun n => (gauss (κ n)).real
        {g | x ≤ 2 * B (Vn n) / σ * rinf (Vn n) (cbar n + σ • g)}) atTop (𝓝 (Real.exp (-x))) :=
  (near_neutral Vn hGC hV cbar hσ hA).1

/--
Paper: Corollary 4.2 — Nearly neutral base costs, mean.
Displays: none.

Under `|V_n| → ∞`, `E Y_n / B_n → 1` and A_V(base) = o(sigma B_n),
the expected radius is asymptotic to sigma/(2B_n).

Lean interpretation: A limit of ratios expresses the mean asymptotic equivalence.
`ExtremalHyp` gives `|V_n| → ∞` and `E Y_n / B_n → 1`.
Cited inputs: `hGC : Cited.GaussianLipschitzMGF`.
Proof: `StabilityRadius.near_neutral` in `Corollaries.lean`.
-/
theorem cor_near_neutral_mean (hGC : Cited.GaussianLipschitzMGF) (hV : ExtremalHyp Vn)
    (cbar : ∀ n, E (κ n)) {σ : ℝ} (hσ : 0 < σ)
    (hA : Tendsto (fun n => costRange (Vn n) (cbar n) / (σ * B (Vn n))) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ g, rinf (Vn n) (cbar n + σ • g) ∂gauss (κ n)) / (σ / (2 * B (Vn n))))
        atTop (𝓝 1) :=
  (near_neutral Vn hGC hV cbar hσ hA).2

end sequences

end StabilityRadius.Paper
