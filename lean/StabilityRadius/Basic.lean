import Mathlib

/-!
# Definitions and binary geometry

Defines the cost space, binary vertex sets, optimality, distances, Hamming
parameters, the affine center, the circumsphere radius and Gaussian width.
The identities `norm_sub_center_sq` and `inner_center_sub` establish the
geometry in (2.1).
-/
open scoped RealInnerProductSpace ENNReal
open Finset

noncomputable section

namespace StabilityRadius

/--
Paper: Section 1.
The cost space `ℝ^d` with the Euclidean inner product. -/
abbrev E (ι : Type*) := EuclideanSpace ℝ ι

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/--
Paper: Section 2.1.
`V ⊂ {0,1}^d` is a finite set with at least two points. -/
class IsZeroOne (V : Finset (E ι)) : Prop where
  binary : ∀ v ∈ V, ∀ i, v i = 0 ∨ v i = 1
  two_le_card : 2 ≤ V.card

/-! ### Norms -/

/--
Paper: Lemma 2.2.
The `ℓ¹` norm. -/
def l1 (x : E ι) : ℝ := ∑ i, |x i|

/--
Paper: Lemma 2.2.
The `ℓ^∞` norm `max_i |x_i|` (zero when `ι` is empty). -/
def linf (x : E ι) : ℝ := ⨆ i, |x i|

/--
Paper: Lemma 2.2.
The `ℓ^p` norm for `p ∈ (0, ∞]`; for `1 ≤ p` it is the norm of `PiLp p`. -/
def pnorm (p : ℝ≥0∞) (x : E ι) : ℝ :=
  if p = ∞ then linf x else (∑ i, |x i| ^ p.toReal) ^ (1 / p.toReal)

/--
Paper: Lemma 2.2.
The exponent `1/q = 1 - 1/p` of the conjugate exponent `q` of `p`
(`1/p + 1/q = 1`). It is `1` at `p = ∞` and `0` at `p = 1`. -/
def dualExp (p : ℝ≥0∞) : ℝ := 1 - (p⁻¹).toReal

/--
Paper: (2.1).
Hamming distance `h(v,w) = ‖v - w‖₁`. -/
def hamming (v w : E ι) : ℝ := l1 (v - w)

/-! ### Vertex costs, optimality, optimality cones -/

variable (V : Finset (E ι))

/--
Paper: Section 2.1.
`v` is an optimal vertex for the cost `c`. -/
def IsOpt (c v : E ι) : Prop := v ∈ V ∧ ∀ w ∈ V, ⟪c, v⟫ ≤ ⟪c, w⟫

/--
Paper: Section 2.1.
The optimality cone `𝒩_v = {c : ⟪c, w - v⟫ ≥ 0 for all w ∈ V}`. -/
def cone (v : E ι) : Set (E ι) := {c | ∀ w ∈ V, 0 ≤ ⟪c, w - v⟫}

/--
Paper: Lemma 2.2.
`Σ`: the set of costs with more than one optimal vertex. -/
def nonUnique : Set (E ι) := {c | ∃ v w, v ≠ w ∧ IsOpt V c v ∧ IsOpt V c w}

/--
Paper: Section 2.1.
`c` has the unique optimal vertex `v`. -/
def IsUniqueOpt (c v : E ι) : Prop := IsOpt V c v ∧ ∀ w, IsOpt V c w → w = v

/--
Paper: Lemma 2.2.
Distance in the `p`-norm from `c` to a set `S`: `inf {‖e‖_p : c + e ∈ S}`. -/
def distTo (p : ℝ≥0∞) (S : Set (E ι)) (c : E ι) : ℝ := sInf (pnorm p '' {e | c + e ∈ S})

/--
Paper: Lemma 2.2.
The distance to non-uniqueness `dist_p(c) = dist_p(c, Σ)`. -/
def distP (p : ℝ≥0∞) (c : E ι) : ℝ := distTo p (nonUnique V) c

/--
Paper: Lemma 2.2.
The `ℓ^∞` stability radius `dist_∞(c)`. -/
def rinf (c : E ι) : ℝ := distP V ∞ c

/--
Paper: (2.1).
A chosen optimal vertex `v⋆(c)` (unique off `Σ`). -/
def vstar (c : E ι) : E ι :=
  if h : V.Nonempty then (V.exists_min_image (fun v => ⟪c, v⟫) h).choose else 0

/--
Paper: Corollary 2.3.
The optimality gap `Δ(c) = min_{v ≠ v⋆} (c_v - c_{v⋆})` (zero on `Σ`). -/
def gap (c : E ι) : ℝ :=
  if h : (V.erase (vstar V c)).Nonempty then
    (V.erase (vstar V c)).inf' h (fun w => ⟪c, w⟫ - ⟪c, vstar V c⟫)
  else 0

/--
Paper: Section 2.1.
`h̲`, the least Hamming distance between two distinct vertices. -/
def hmin : ℝ :=
  if h : V.offDiag.Nonempty then V.offDiag.inf' h (fun p => hamming p.1 p.2) else 0

/--
Paper: Section 2.1.
`v` and `w` are adjacent: `[v, w]` is an edge of `P = conv V`, i.e. some cost has
exactly `{v, w}` as its set of optimal vertices. (For a 0/1 set every point of `V` is a
vertex of `P`, so the exposed face of `P` with vertex set `{v,w}` is the edge `[v,w]`.) -/
def Adjacent (v w : E ι) : Prop :=
  v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ ∃ b : E ι, ∀ x ∈ V, IsOpt V b x ↔ (x = v ∨ x = w)

/--
Paper: (2.1).
A linear functional nonnegative on every adjacent direction at a vertex
is nonnegative on every vertex direction. -/
def EdgeCone : Prop :=
  ∀ v ∈ V, ∀ ℓ : E ι, (∀ w, Adjacent V v w → 0 ≤ ⟪ℓ, w - v⟫) →
    ∀ x ∈ V, 0 ≤ ⟪ℓ, x - v⟫

/--
Paper: Section 2.1.
`h̄`, the largest Hamming distance between adjacent vertices. -/
def hedge : ℝ := sSup ((fun p : E ι × E ι => hamming p.1 p.2) '' {p | Adjacent V p.1 p.2})

/-! ### The center `z` and the radius `ρ` -/

/--
Paper: (2.1).
`L = span (V - V)`, the direction space of `aff V`. -/
def L : Submodule ℝ (E ι) := vectorSpan ℝ (V : Set (E ι))

/--
Paper: (2.1).
The vector `½ 𝟙`. -/
def half1 : E ι := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))

/--
Paper: (2.1).
The vector `𝟙`. -/
def one : E ι := WithLp.toLp 2 (fun _ => (1 : ℝ))

/--
Paper: (2.1).
`z`, the orthogonal projection of `½ 𝟙` onto `aff V`. -/
def center : E ι :=
  if h : V.Nonempty then h.choose + (L V).starProjection (half1 - h.choose) else half1

/--
Paper: (2.1).
`ρ² = d/4 - ‖½𝟙 - z‖²`. -/
def rho2 : ℝ := Fintype.card ι / 4 - ‖(half1 : E ι) - center V‖ ^ 2

/--
Paper: (2.1).
`ρ`, the radius of the smallest sphere through `V`. -/
def rho : ℝ := Real.sqrt (rho2 V)

/--
Paper: (3.6).
`B_V = ρ √(2 log |V|)`. -/
def B : ℝ := rho V * Real.sqrt (2 * Real.log V.card)

/--
Paper: (3.7).
`Y_V(g) = max_{v ∈ V} ⟪g, z - v⟫`. -/
def Y (g : E ι) : ℝ :=
  if h : V.Nonempty then V.sup' h (fun v => ⟪g, center V - v⟫) else 0

/--
Paper: Corollary 4.2.
The vertex-cost range `A_V(c̄) = max_v c̄_v - min_v c̄_v`. -/
def costRange (c : E ι) : ℝ :=
  if h : V.Nonempty then V.sup' h (fun v => ⟪c, v⟫) - V.inf' h (fun v => ⟪c, v⟫) else 0

/--
Paper: Theorem 3.1.
The standard Gaussian measure on `ℝ^d` (law of `g`). -/
abbrev gauss (ι : Type*) [Fintype ι] : MeasureTheory.Measure (E ι) :=
  ProbabilityTheory.stdGaussian (E ι)

/-! ### Basic facts about `z`, `ρ` and the Hamming identities ((2.1)) -/

section basic

variable {V}

omit [DecidableEq ι] in
lemma vsub_mem_L {v w : E ι} (hv : v ∈ V) (hw : w ∈ V) : v - w ∈ L V := by
  classical
  exact vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hv) (Finset.mem_coe.2 hw)

omit [DecidableEq ι] in
lemma center_sub_mem_L {v : E ι} (hv : v ∈ V) : center V - v ∈ L V := by
  classical
  have hne : V.Nonempty := ⟨v, hv⟩
  simp only [center, hne, dite_true]
  have h1 : hne.choose - v ∈ L V := vsub_mem_L hne.choose_spec hv
  have h2 : (L V).starProjection (half1 - hne.choose) ∈ L V :=
    Submodule.starProjection_apply_mem _ _
  have : hne.choose + (L V).starProjection (half1 - hne.choose) - v
      = (hne.choose - v) + (L V).starProjection (half1 - hne.choose) := by abel
  rw [this]
  exact (L V).add_mem h1 h2

omit [DecidableEq ι] in
lemma half1_sub_center_mem_orth (hV : V.Nonempty) : (half1 : E ι) - center V ∈ (L V)ᗮ := by
  classical
  simp only [center, hV, dite_true]
  have := Submodule.sub_starProjection_mem_orthogonal (K := L V) (half1 - hV.choose)
  convert this using 1
  abel

omit [DecidableEq ι] in
lemma inner_half1_sub_center {ℓ : E ι} (hV : V.Nonempty) (hℓ : ℓ ∈ L V) :
    ⟪(half1 : E ι) - center V, ℓ⟫ = 0 := by
  classical
  exact Submodule.inner_left_of_mem_orthogonal hℓ (half1_sub_center_mem_orth hV)

omit [DecidableEq ι] in
lemma inner_eq_sum (x y : E ι) : ⟪x, y⟫ = ∑ i, x i * y i := by
  classical
  simp [PiLp.inner_apply, mul_comm]

omit [DecidableEq ι] [Fintype ι] in
@[simp] lemma half1_apply (i : ι) : (half1 : E ι) i = 1 / 2 := by
  classical
  exact rfl

omit [DecidableEq ι] [Fintype ι] in
@[simp] lemma one_apply (i : ι) : (one : E ι) i = 1 := by
  classical
  exact rfl

omit [DecidableEq ι] in
lemma hamming_comm (v w : E ι) : hamming v w = hamming w v := by
  classical
  simp only [hamming, l1]
  exact Finset.sum_congr rfl fun i _ => by simp [abs_sub_comm]

omit [DecidableEq ι] in
lemma l1_nonneg (x : E ι) : 0 ≤ l1 x := by
  classical
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [DecidableEq ι] in
lemma hamming_nonneg (v w : E ι) : 0 ≤ hamming v w := by
  classical
  exact l1_nonneg _

variable [hV : IsZeroOne V]

variable (V) in
omit [DecidableEq ι] [Fintype ι] in
lemma card_pos : 0 < V.card := by
  classical
  exact lt_of_lt_of_le (by norm_num) hV.two_le_card

variable (V) in
omit [DecidableEq ι] [Fintype ι] in
lemma nonempty : V.Nonempty := by
  classical
  exact Finset.card_pos.1 (card_pos (V := V))

variable (V) in
omit [DecidableEq ι] [Fintype ι] in
lemma exists_ne (v : E ι) : ∃ w ∈ V, w ≠ v := by
  classical
  by_contra h
  push Not at h
  have : V ⊆ {v} := fun w hw => Finset.mem_singleton.2 (h w hw)
  have := Finset.card_le_card this
  have := hV.two_le_card
  simp at *
  omega

omit [DecidableEq ι] [Fintype ι] in
lemma sub_sq_eq_abs {v w : E ι} (hv : v ∈ V) (hw : w ∈ V) (i : ι) :
    (v i - w i) ^ 2 = |v i - w i| := by
  classical
  rcases hV.binary v hv i with h1 | h1 <;> rcases hV.binary w hw i with h2 | h2 <;>
    simp [h1, h2]

omit [DecidableEq ι] in
/--
Paper: (2.1).
(2.1), first identity: `‖v - w‖₂² = ‖v - w‖₁ = h(v,w)`. -/
lemma norm_sub_sq_eq_hamming {v w : E ι} (hv : v ∈ V) (hw : w ∈ V) :
    ‖v - w‖ ^ 2 = hamming v w := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  simp only [hamming, l1, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun i _ => by simpa using sub_sq_eq_abs hv hw i

omit [DecidableEq ι] in
lemma one_le_hamming {v w : E ι} (hv : v ∈ V) (hw : w ∈ V) (hne : v ≠ w) :
    1 ≤ hamming v w := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ w i := by
    by_contra h
    push Not at h
    exact hne (PiLp.ext h)
  have h1 : |v i - w i| = 1 := by
    rcases hV.binary v hv i with h1 | h1 <;> rcases hV.binary w hw i with h2 | h2 <;>
      simp_all
  calc (1 : ℝ) = |v i - w i| := h1.symm
    _ ≤ ∑ j, |v j - w j| :=
      Finset.single_le_sum (f := fun j => |v j - w j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
    _ = hamming v w := by simp [hamming, l1]

omit [DecidableEq ι] [Fintype ι] in
lemma mem_convexHull_coord {x : E ι} (hx : x ∈ convexHull ℝ (V : Set (E ι))) (i : ι) :
    0 ≤ x i ∧ x i ≤ 1 := by
  classical
  have hconv : Convex ℝ {y : E ι | 0 ≤ y i ∧ y i ≤ 1} := by
    have : {y : E ι | 0 ≤ y i ∧ y i ≤ 1} = (fun y : E ι => y i) ⁻¹' Set.Icc 0 1 := rfl
    rw [this]
    exact (convex_Icc 0 1).linear_preimage
      ((EuclideanSpace.proj i : E ι →L[ℝ] ℝ) : E ι →ₗ[ℝ] ℝ)
  have hsub : (V : Set (E ι)) ⊆ {y : E ι | 0 ≤ y i ∧ y i ≤ 1} := by
    intro v hv
    rcases hV.binary v hv i with h | h <;> simp [h]
  exact convexHull_min hsub hconv hx

omit hV in
omit [DecidableEq ι] in
lemma sub_mem_L_of_mem_convexHull {x v : E ι} (hx : x ∈ convexHull ℝ (V : Set (E ι)))
    (hv : v ∈ V) : x - v ∈ L V := by
  classical
  have hx' : x ∈ affineSpan ℝ (V : Set (E ι)) := convexHull_subset_affineSpan _ hx
  have hv' : v ∈ affineSpan ℝ (V : Set (E ι)) := subset_affineSpan ℝ _ (Finset.mem_coe.2 hv)
  have := AffineSubspace.vsub_mem_direction hx' hv'
  rwa [direction_affineSpan] at this

omit [DecidableEq ι] in
/--
Paper: (2.1).
(2.1), second identity: `‖x - v‖₁ = 2 ⟪z - v, x - v⟫` for `x ∈ P`. -/
lemma l1_sub_eq_two_inner {x v : E ι} (hx : x ∈ convexHull ℝ (V : Set (E ι))) (hv : v ∈ V) :
    l1 (x - v) = 2 * ⟪center V - v, x - v⟫ := by
  classical
  have h1 : l1 (x - v) = 2 * ⟪(half1 : E ι) - v, x - v⟫ := by
    rw [inner_eq_sum, Finset.mul_sum]
    simp only [l1]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨h0, h1⟩ := mem_convexHull_coord hx i
    simp only [PiLp.sub_apply, half1_apply]
    rcases hV.binary v hv i with h | h <;> rw [h]
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  have h2 : ⟪(half1 : E ι) - v, x - v⟫ = ⟪center V - v, x - v⟫ := by
    have : (half1 : E ι) - v = (half1 - center V) + (center V - v) := by abel
    rw [this, inner_add_left,
      inner_half1_sub_center (nonempty V) (sub_mem_L_of_mem_convexHull hx hv), zero_add]
  rw [h1, h2]

omit [DecidableEq ι] in
/--
Paper: (2.1).
`⟪z - v, w - v⟫ = ½ h(v, w)` for `v, w ∈ V`. -/
lemma inner_center_sub {v w : E ι} (hv : v ∈ V) (hw : w ∈ V) :
    ⟪center V - v, w - v⟫ = hamming v w / 2 := by
  classical
  have := l1_sub_eq_two_inner (V := V) (subset_convexHull ℝ _ (Finset.mem_coe.2 hw)) hv
  rw [hamming_comm, hamming]
  linarith

omit [DecidableEq ι] in
/--
Paper: (2.1).
(2.1), third identity: `‖v - z‖₂² = ρ²`. -/
lemma norm_sub_center_sq {v : E ι} (hv : v ∈ V) : ‖v - center V‖ ^ 2 = rho2 V := by
  classical
  have hd : ‖v - (half1 : E ι)‖ ^ 2 = Fintype.card ι / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    have : ∀ i, ‖(v - (half1 : E ι)) i‖ ^ 2 = 1 / 4 := by
      intro i
      rcases hV.binary v hv i with h | h <;> simp [h] <;> norm_num
    rw [Finset.sum_congr rfl (fun i _ => this i)]
    simp
    ring
  have horth : ⟪v - center V, center V - (half1 : E ι)⟫ = 0 := by
    have h1 : v - center V ∈ L V := by
      have := (L V).neg_mem (center_sub_mem_L hv); simpa using this
    have h2 : center V - (half1 : E ι) ∈ (L V)ᗮ := by
      have := (L V)ᗮ.neg_mem (half1_sub_center_mem_orth (nonempty V)); simpa using this
    exact Submodule.inner_right_of_mem_orthogonal h1 h2
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have : v - center V + (center V - half1) = v - half1 := by abel
  rw [this] at hpy
  simp only [← pow_two] at hpy
  rw [hd, norm_sub_rev (center V) half1] at hpy
  simp only [rho2]
  linarith

variable (V) in
omit [DecidableEq ι] in
lemma rho2_pos : 0 < rho2 V := by
  classical
  obtain ⟨v, hv⟩ := nonempty V
  obtain ⟨w, hw, hne⟩ := exists_ne V v
  have h1 : 1 ≤ ‖w - v‖ ^ 2 := by
    rw [norm_sub_sq_eq_hamming hw hv]; exact one_le_hamming hw hv hne
  have h2 : ‖w - v‖ ≤ ‖w - center V‖ + ‖v - center V‖ := by
    have : w - v = (w - center V) - (v - center V) := by abel
    rw [this]; exact norm_sub_le _ _
  have hw2 := norm_sub_center_sq (V := V) hw
  have hv2 := norm_sub_center_sq (V := V) hv
  by_contra hneg
  push Not at hneg
  have a : ‖w - center V‖ = 0 := by
    have : ‖w - center V‖ ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))
  have b : ‖v - center V‖ = 0 := by
    have : ‖v - center V‖ ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))
  rw [a, b] at h2
  have : ‖w - v‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  rw [this] at h1
  norm_num at h1

variable (V) in
omit [DecidableEq ι] in
lemma rho_pos : 0 < rho V := by
  classical
  exact Real.sqrt_pos.2 (rho2_pos V)

variable (V) in
omit [DecidableEq ι] in
lemma rho_sq : rho V ^ 2 = rho2 V := by
  classical
  exact Real.sq_sqrt (rho2_pos V).le

omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
The points equidistant from all vertices form `z + L^⊥`, and `z` is the closest
one to the vertices, so `ρ` is the radius of the smallest sphere through `V`. -/
lemma norm_sub_sq_of_sub_center_mem_orth {y v : E ι} (hv : v ∈ V)
    (hy : y - center V ∈ (L V)ᗮ) : ‖v - y‖ ^ 2 = rho2 V + ‖y - center V‖ ^ 2 := by
  classical
  have horth : ⟪v - center V, center V - y⟫ = 0 := by
    have h1 : v - center V ∈ L V := by
      have := (L V).neg_mem (center_sub_mem_L hv); simpa using this
    have h2 : center V - y ∈ (L V)ᗮ := by
      have := (L V)ᗮ.neg_mem hy; simpa using this
    exact Submodule.inner_right_of_mem_orthogonal h1 h2
  have := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have e : v - center V + (center V - y) = v - y := by abel
  rw [e] at this
  simp only [← pow_two] at this
  rw [norm_sub_center_sq hv, norm_sub_rev (center V) y] at this
  exact this

omit [DecidableEq ι] in
lemma sub_center_mem_orth_of_equidistant {y : E ι}
    (hy : ∀ v ∈ V, ∀ w ∈ V, ‖v - y‖ = ‖w - y‖) : y - center V ∈ (L V)ᗮ := by
  classical
  -- `L` is spanned by `v - w`; and `‖v - y‖² - ‖w - y‖² = ⟪v - w, v + w - 2y⟫`.
  -- Combined with the same identity at `y = z` we get `⟪v - w, z - y⟫ = 0`.
  rw [Submodule.mem_orthogonal']
  intro u hu
  simp only [L, vectorSpan_def] at hu
  refine Submodule.span_induction (p := fun u _ => ⟪y - center V, u⟫ = 0) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨v, hv, w, hw, rfl⟩
    have h1 := hy v hv w hw
    have e1 : ‖v - y‖ ^ 2 = ‖w - y‖ ^ 2 := by rw [h1]
    have e2 : ‖v - center V‖ ^ 2 = ‖w - center V‖ ^ 2 :=
      (norm_sub_center_sq (V := V) hv).trans (norm_sub_center_sq (V := V) hw).symm
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at e1 e2
    simp only [vsub_eq_sub]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm] at e1 e2 ⊢
    linarith
  · simp
  · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
  · intro r a _ ha; rw [inner_smul_right, ha, mul_zero]

/-! ### Optimality -/

variable (V) in
omit [DecidableEq ι] in
lemma vstar_isOpt (c : E ι) : IsOpt V c (vstar V c) := by
  classical
  simp only [vstar, nonempty V, dite_true]
  exact ⟨(V.exists_min_image (fun v => ⟪c, v⟫) (nonempty V)).choose_spec.1,
    (V.exists_min_image (fun v => ⟪c, v⟫) (nonempty V)).choose_spec.2⟩

variable (V) in
omit [DecidableEq ι] in
lemma vstar_mem (c : E ι) : vstar V c ∈ V := by
  classical
  exact (vstar_isOpt V c).1

omit hV in
omit [DecidableEq ι] in
lemma isOpt_iff_mem_cone {c v : E ι} : IsOpt V c v ↔ v ∈ V ∧ c ∈ cone V v := by
  classical
  simp only [IsOpt, cone, Set.mem_ofPred_eq, inner_sub_right, sub_nonneg]

omit hV in
omit [DecidableEq ι] in
lemma isUniqueOpt_of_isOpt_not_mem {c v : E ι} (h : IsOpt V c v) (hc : c ∉ nonUnique V) :
    IsUniqueOpt V c v := by
  classical
  refine ⟨h, fun w hw => ?_⟩
  by_contra hne
  exact hc ⟨w, v, hne, hw, h⟩

end basic

end StabilityRadius
