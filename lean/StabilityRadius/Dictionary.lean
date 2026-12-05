import StabilityRadius.Corollaries
import StabilityRadius.Assignment
import StabilityRadius.Cited

/-!
# Paper dictionary

| Paper notation | Lean name |
| --- | --- |
| finite binary V with at least two points | `IsZeroOne V` |
| P, optimality, unique optimality, chosen v⋆ | `P`, `IsOpt`, `IsUniqueOpt`, `vstar` |
| Σ, entrywise p-norm, dist_p, dist_∞, Δ | `nonUnique`, `pnorm`, `distP`, `rinf`, `gap` |
| h, least vertex h, greatest edge h, adjacency | `hamming`, `hmin`, `hedge`, `Adjacent` |
| L, z, rho², rho | `L`, `center`, `rho2`, `rho` |
| B_V, H_v, Y_V, A_V | `B`, `Dictionary.H`, `Y`, `costRange` |
| neutral base cost | membership in `(L V)ᗮ` |
| radius survival probability | `tailProb` |
| vertex counts tend to infinity and E Y_n / B_n → 1 | `ExtremalHyp` |
| L_epsilon, x_epsilon | `Leps`, `xeps` |
| exponent delta in Corollary 3.5 | `safeExponent` |
| assignment vertices, additive entries c̄_ij = a_i + b_j, J | `perms`, `oplus`, `Jmat` |

The instance `[IsZeroOne V]` includes the cardinality condition. The gap is
extended by zero on ties. Adjacency uses a cost exposing exactly two vertices.
The assignment sequence uses `n + 2` to keep at least two vertices. The Lean helpers
`permMat` and `oplus` give permutation matrices and additive matrices, respectively.
The following recaps are checked directly against the support definitions.
-/

open scoped RealInnerProductSpace ENNReal
open Finset MeasureTheory Filter Topology
noncomputable section
namespace StabilityRadius.Dictionary
open StabilityRadius
variable {ι : Type*} (V : Finset (E ι))

/--
Paper: (1.1).
`P = conv V`. -/
theorem polytope : P V = convexHull ℝ (V : Set (E ι)) := rfl

/--
Paper: Corollary 3.4.
Checked expressions for L_epsilon and x_epsilon. -/
theorem confidence_definitions (ε : ℝ) : Leps ε = -Real.log (1 - ε) ∧
    xeps V ε = 2 * Leps ε / (1 + Real.sqrt (1 + Leps ε / Real.log V.card)) :=
  ⟨rfl, rfl⟩

/--
Paper: Section 2.1.
The binary coordinates and cardinality fields of the standing hypothesis. -/
theorem binary_vertices : IsZeroOne V ↔
    (∀ v ∈ V, ∀ i, v i = 0 ∨ v i = 1) ∧ 2 ≤ V.card :=
  ⟨fun h => ⟨h.binary, h.two_le_card⟩, fun h => ⟨h.1, h.2⟩⟩

section definitions
variable [Fintype ι] [IsZeroOne V] (p : ℝ≥0∞) (c v w : E ι)

/--
Paper: Section 2.1.
Optimal vertex: `v ∈ V` and `c_v ≤ c_w` for all `w ∈ V`. -/
theorem optimal_vertex : IsOpt V c v ↔ v ∈ V ∧ ∀ w ∈ V, ⟪c, v⟫ ≤ ⟪c, w⟫ := Iff.rfl

/--
Paper: Section 2.1.
Optimality cone `𝒩_v = {c : ⟪c, w - v⟫ ≥ 0 for all w ∈ V}`. -/
theorem optimality_cone : cone V v = {c | ∀ w ∈ V, 0 ≤ ⟪c, w - v⟫} := rfl

/--
Paper: Lemma 2.1.
`Σ`, the costs with multiple optimal vertices. -/
theorem nonuniqueness : nonUnique V = {c | ∃ v w, v ≠ w ∧ IsOpt V c v ∧ IsOpt V c w} := rfl

/--
Paper: Lemma 2.1.
Distance to non-uniqueness `dist_p(c) = dist_p(c, Σ) = inf {‖e‖_p : c + e ∈ Σ}`. -/
theorem distance : distP V p c = sInf (pnorm p '' {e | c + e ∈ nonUnique V}) := rfl

/--
Paper: Lemma 2.1.
The `ℓ^p` norm (`ℓ^∞` at `p = ∞`). -/
theorem pnorm_definition :
    pnorm p c = if p = ∞ then ⨆ i, |c i| else (∑ i, |c i| ^ p.toReal) ^ (1 / p.toReal) := rfl

/--
Paper: Lemma 2.1.
`1/q = 1 - 1/p` for the conjugate exponent `q`. -/
theorem conjugate_exponent : dualExp p = 1 - (p⁻¹).toReal := rfl

/--
Paper: Lemma 2.1.
The stability radius `dist_∞(c)`. -/
theorem stability_radius : rinf V c = distP V ∞ c := rfl

/--
Paper: Section 2.1.
Hamming distance `h(v, w) = ‖v - w‖₁`. -/
theorem hamming_distance : hamming v w = ∑ i, |(v - w) i| := rfl

/--
Paper: Corollary 2.2.
Optimality gap `Δ(c) = min_{w ≠ v⋆} (c_w - c_{v⋆})`, `v⋆ = vstar V c` a chosen optimal
vertex (`vstar_isOpt`); `Δ = 0` on `Σ`. -/
theorem optimality_gap : gap V c = if h : (V.erase (vstar V c)).Nonempty then
    (V.erase (vstar V c)).inf' h (fun w => ⟪c, w⟫ - ⟪c, vstar V c⟫) else 0 := rfl

/--
Paper: Section 2.1.
The least vertex Hamming parameter h̲ is the minimum of h(v,w) over distinct vertices. -/
theorem least_hamming : hmin V = if h : V.offDiag.Nonempty then
    V.offDiag.inf' h (fun p => hamming p.1 p.2) else 0 := rfl

/--
Paper: Section 2.1.
Adjacency: `[v, w]` is an edge of `P`, i.e. some cost has exactly `{v, w}` as its optimal
vertices. -/
theorem adjacency : Adjacent V v w ↔ v ∈ V ∧ w ∈ V ∧ v ≠ w ∧
    ∃ b : E ι, ∀ x ∈ V, IsOpt V b x ↔ (x = v ∨ x = w) := Iff.rfl

/--
Paper: Section 2.1.
The greatest edge Hamming parameter h̄ is the maximum over adjacent vertices. -/
theorem greatest_edge_hamming :
    hedge V = sSup ((fun p : E ι × E ι => hamming p.1 p.2) '' {p | Adjacent V p.1 p.2}) := rfl

/--
Paper: Section 2.1.
`L = span(V - V)`. -/
theorem direction_space : L V = vectorSpan ℝ (V : Set (E ι)) := rfl

/--
Paper: Section 2.1.
`z = center V`, the orthogonal projection of `½𝟙` onto `aff V` (`center_sub_mem_L`,
`half1_sub_center_mem_orth`); `ρ² = d/4 - ‖½𝟙 - z‖²`; `ρ = √ρ²`. -/
theorem squared_radius : rho2 V = Fintype.card ι / 4 - ‖(half1 : E ι) - center V‖ ^ 2 := rfl

/--
Paper: (3.6).
`B_V = ρ √(2 log |V|)`. -/
theorem width_bound : B V = rho V * Real.sqrt (2 * Real.log V.card) := rfl

/--
Paper: (3.7).
`Y_V(g) = max_v ⟪g, z - v⟫`. -/
theorem gaussian_maximum (g : E ι) :
    Y V g = if h : V.Nonempty then V.sup' h (fun v => ⟪g, center V - v⟫) else 0 := rfl

/--
Paper: Corollary 4.2.
Vertex-cost range `A_V(c̄) = max_v c̄_v - min_v c̄_v`. -/
theorem vertex_cost_range : costRange V c = if h : V.Nonempty then
    V.sup' h (fun v => ⟪c, v⟫) - V.inf' h (fun v => ⟪c, v⟫) else 0 := rfl

/--
Paper: Section 2.1.
`𝒩_v + s`. -/
theorem translated_cone (s : E ι) : shiftCone V v s = {c | c - s ∈ cone V v} := rfl

/--
Paper: (2.6).
The objective of (2.6) with center `y`: `⟪c,x⟫ + ½μ‖x - y‖²`;
"`v` is the solution" means `v ∈ P` and `f v < f x` for every other `x ∈ P`. -/
theorem regularized_objective (y : E ι) (μ : ℝ) (x : E ι) :
    regObj c y μ x = ⟪c, x⟫ + μ / 2 * ‖x - y‖ ^ 2 := rfl

/--
Paper: Lemma 3.2.
Radius tail `ℙ[dist_∞(c̄ + σg) ≥ r]`. -/
theorem tail_probability (cbar : E ι) (σ r : ℝ) :
    tailProb V cbar σ r = (gauss ι).real {g | r ≤ rinf V (cbar + σ • g)} := rfl

/--
Paper: Section 2.1.
The Lean helper `permMat π` has entry one at `(i, π(i))` and zero elsewhere. -/
theorem permutation_matrix {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permMat π = WithLp.toLp 2 (fun ij => if π ij.1 = ij.2 then (1 : ℝ) else 0) := rfl

/--
Paper: Section 2.1.
Unique optimality includes optimality and equality of every optimal vertex. -/
theorem unique_optimality : IsUniqueOpt V c v ↔
    IsOpt V c v ∧ ∀ w, IsOpt V c w → w = v := Iff.rfl

/--
Paper: Section 2.1.
The selected optimal vertex is the finite-minimum choice. -/
theorem selected_vertex : vstar V c = if h : V.Nonempty then
    (V.exists_min_image (fun v => ⟪c, v⟫) h).choose else 0 := rfl

/--
Paper: Section 2.1.
The center is the affine projection of the half-ones vector. -/
theorem affine_center : center V = if h : V.Nonempty then
    h.choose + (L V).starProjection (half1 - h.choose) else half1 := rfl

/--
Paper: Section 2.1.
The radius is the square root of the squared radius. -/
theorem radius : rho V = Real.sqrt (rho2 V) := rfl

/--
Paper: (3.2).
The paper's H_v has the sign `z - v`. -/
abbrev H (g v : E ι) : ℝ := ⟪g, center V - v⟫

/--
Paper: (3.2).
The Gaussian height H_v(g) = ⟪g, z - v⟫. -/
theorem selected_gaussian (g : E ι) : H V g v = ⟪g, center V - v⟫ := rfl

/--
Paper: Section 2.1.
A neutral base cost assigns equal costs to every vertex. -/
theorem neutral_iff : c ∈ (L V)ᗮ ↔ ∀ v ∈ V, ∀ w ∈ V, ⟪c, v⟫ = ⟪c, w⟫ :=
  mem_orth_iff_equal_vertex_costs c

/--
Paper: Section 2.1.
Neutral assignment base costs are exactly the additive matrices with entries
c̄_ij = a_i + b_j, represented by the Lean helper `oplus`. -/
theorem assignment_neutral_iff {n : ℕ} [Fact (2 ≤ n)] (C : E (Sq n)) :
    C ∈ (L (perms n))ᗮ ↔ ∃ a b : Fin n → ℝ, C = oplus a b :=
  mem_orth_perms_iff C

/--
Paper: Corollary 3.5.
The exponent delta in Corollary 3.5. -/
theorem safe_exponent (t : ℝ) :
    safeExponent V t = 2 * t * B V + (t * B V) ^ 2 / Real.log V.card := rfl

/--
Paper: Lemma 2.1.
The finite minimum used in (2.2). -/
theorem minimum_ratio : minRatio V p c v = if h : (V.erase v).Nonempty then
    (V.erase v).inf' h (fun w => (⟪c, w⟫ - ⟪c, v⟫) / hamming w v ^ dualExp p) else 0 := rfl

end definitions

/--
Paper: Corollary 4.1.
The two ordinary mathematical hypotheses bundled by ExtremalHyp. -/
theorem extremal_hypotheses {κ : ℕ → Type} [∀ n, Fintype (κ n)]
     (Vn : ∀ n, Finset (E (κ n))) [∀ n, IsZeroOne (Vn n)] :
    ExtremalHyp Vn ↔ Tendsto (fun n => (Vn n).card) atTop atTop ∧
      Tendsto (fun n => (∫ g, Y (Vn n) g ∂gauss (κ n)) / B (Vn n)) atTop (𝓝 1) := Iff.rfl

end StabilityRadius.Dictionary
