import StabilityRadius.Distance

/-!
# Translated cones and quadratic exactness

Proves `margin_forms`, its uniqueness consequence, translated-cone decompositions
and the center-replacement remarks. Linear minimization over the convex hull
supplies (1.1). Neutral costs are characterized by membership
in the direction space's orthogonal complement.
-/
open scoped RealInnerProductSpace ENNReal
open Finset

noncomputable section

namespace StabilityRadius

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Finset (E ι))

/--
Paper: Lemma 2.4.
`P = conv V`. -/
abbrev P : Set (E ι) := convexHull ℝ (V : Set (E ι))

/--
Paper: Lemma 2.4.
The translate `𝒩_v + s = {c : c - s ∈ 𝒩_v}`. -/
def shiftCone (v s : E ι) : Set (E ι) := {c | c - s ∈ cone V v}

/--
Paper: Lemma 2.4.
`v` is the (unique) solution of `min_{x ∈ S} f x`. -/
def IsSolution (f : E ι → ℝ) (S : Set (E ι)) (v : E ι) : Prop :=
  v ∈ S ∧ ∀ x ∈ S, x ≠ v → f v < f x

/--
Paper: (2.6).
The regularized objective `x ↦ ⟪c, x⟫ + ½ μ ‖x - y‖²` of
(2.6) (with center `y`). -/
def regObj (c y : E ι) (μ : ℝ) : E ι → ℝ := fun x => ⟪c, x⟫ + μ / 2 * ‖x - y‖ ^ 2

variable {V} [IsZeroOne V]

/-! ### Helpers -/

omit [DecidableEq ι] [IsZeroOne V] in
lemma convex_inner_ge (a : E ι) (r : ℝ) : Convex ℝ {x : E ι | r ≤ ⟪a, x⟫} :=
  convex_halfSpace_ge (IsLinearMap.mk (fun x y => inner_add_right a x y)
    (fun t x => real_inner_smul_right a x t)) r

omit [DecidableEq ι] [IsZeroOne V] in
/--
Paper: Lemma 2.4.
A lower bound for `⟪a, ·⟫` on `V` holds on `P = conv V`. -/
lemma le_inner_of_mem_P {a : E ι} {r : ℝ} (h : ∀ w ∈ V, r ≤ ⟪a, w⟫) {x : E ι}
    (hx : x ∈ P V) : r ≤ ⟪a, x⟫ :=
  convexHull_min (fun w hw => h w (Finset.mem_coe.1 hw)) (convex_inner_ge a r) hx

omit [IsZeroOne V] in
omit [DecidableEq ι] in
/--
Paper: Lemma 2.4.
`f(x) - f(v) = ⟪c - s_v, x - v⟫ + u ‖x - v‖²` for the objective with `μ = 2u`. -/
lemma regObj_sub (c y : E ι) (u : ℝ) (v x : E ι) :
    regObj c y (2 * u) x - regObj c y (2 * u) v =
      ⟪c - (2 * u) • (y - v), x - v⟫ + u * ‖x - v‖ ^ 2 := by
  classical
  simp only [regObj]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_right,
    real_inner_comm]
  ring

omit [DecidableEq ι] in
/--
Paper: Lemma 2.4.
`⟪s_v, w - v⟫ = u h(v, w)`. -/
lemma inner_shift {u : ℝ} {v w : E ι} (hv : v ∈ V) (hw : w ∈ V) :
    ⟪(2 * u) • (center V - v), w - v⟫ = u * hamming v w := by
  classical
  rw [real_inner_smul_left, inner_center_sub hv hw]; ring

/-! ### (1.1) and the optimality cones -/

omit [DecidableEq ι] in
/--
Paper: (1.1).
(1.1): `min_{v ∈ V} c_v = min_{x ∈ P} ⟪c, x⟫`. -/
theorem optValue_isLeast_convexHull (c : E ι) :
    IsLeast ((fun x => ⟪c, x⟫) '' P V) (optValue V c) := by
  classical
  have hne := nonempty V
  have hopt : optValue V c = ⟪c, vstar V c⟫ := by
    simp only [optValue, hne, dite_true]
    exact le_antisymm (Finset.inf'_le _ (vstar_mem V c))
      (Finset.le_inf' _ _ fun w hw => (vstar_isOpt V c).2 w hw)
  refine ⟨⟨vstar V c, subset_convexHull ℝ _ (Finset.mem_coe.2 (vstar_mem V c)), hopt.symm⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [hopt]
  exact le_inner_of_mem_P (fun w hw => (vstar_isOpt V c).2 w hw) hx

omit [DecidableEq ι] in
/--
Paper: Lemma 2.4.
A base cost is neutral (`c̄ ∈ L^⊥`) iff every vertex has the same base cost. -/
theorem mem_orth_iff_equal_vertex_costs (c : E ι) :
    c ∈ (L V)ᗮ ↔ ∀ v ∈ V, ∀ w ∈ V, ⟪c, v⟫ = ⟪c, w⟫ := by
  classical
  constructor
  · intro h v hv w hw
    have := Submodule.inner_left_of_mem_orthogonal (vsub_mem_L hv hw) h
    rw [inner_sub_right] at this
    linarith
  · intro h
    rw [Submodule.mem_orthogonal']
    intro u hu
    simp only [L, vectorSpan_def] at hu
    refine Submodule.span_induction (p := fun u _ => ⟪c, u⟫ = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨v, hv, w, hw, rfl⟩
      simp only [vsub_eq_sub, inner_sub_right]
      rw [h v hv w hw, sub_self]
    · simp
    · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
    · intro r a _ ha; rw [inner_smul_right, ha, mul_zero]

omit [DecidableEq ι] in
/--
Paper: Lemma 2.4.
Adding a vector of `L^⊥` changes no cost difference, hence not `dist_∞`. -/
theorem rinf_add_orth {ℓ : E ι} (hℓ : ℓ ∈ (L V)ᗮ) (c : E ι) : rinf V (ℓ + c) = rinf V c := by
  classical
  have hc := (mem_orth_iff_equal_vertex_costs ℓ).1 hℓ
  have key : ∀ x v, IsOpt V (ℓ + x) v ↔ IsOpt V x v := by
    intro x v
    simp only [IsOpt, inner_add_left]
    constructor
    · rintro ⟨hv, h⟩
      exact ⟨hv, fun w hw => by have := h w hw; have := hc v hv w hw; linarith⟩
    · rintro ⟨hv, h⟩
      exact ⟨hv, fun w hw => by have := h w hw; have := hc v hv w hw; linarith⟩
  have hS : ∀ x, ℓ + x ∈ nonUnique V ↔ x ∈ nonUnique V := by
    intro x; simp only [nonUnique, Set.mem_ofPred_eq, key]
  simp only [rinf, distP, distTo, add_assoc, hS]

/-! ### Lemma 2.4 -/

omit [DecidableEq ι] in
/--
Paper: Lemma 2.4.
Lemma 2.4: for `u > 0` and `v ∈ V`, the following are equivalent:
(a) `v` is optimal for `c` and `dist_∞(c) ≥ u`;
(b) `c ∈ 𝒩_v + 2u(z - v)`;
(c) `v` is the solution of (2.6) with `μ = 2u`. -/
theorem margin_forms {u : ℝ} (hu : 0 < u) {v : E ι} (hv : v ∈ V) (c : E ι) :
    List.TFAE [IsOpt V c v ∧ u ≤ rinf V c,
      c ∈ shiftCone V v ((2 * u) • (center V - v)),
      IsSolution (regObj c (center V) (2 * u)) (P V) v] := by
  classical
  set s := (2 * u) • (center V - v) with hs_def
  have hs : ∀ w ∈ V, ⟪s, w - v⟫ = u * hamming v w := fun w hw => inner_shift hv hw
  have hvP : v ∈ P V := subset_convexHull ℝ _ (Finset.mem_coe.2 hv)
  tfae_have 1 → 2 := by
    rintro ⟨hopt, hr⟩
    have hpos : 0 < rinf V c := lt_of_lt_of_le hu hr
    have huniq := isUniqueOpt_of_isOpt_not_mem hopt ((rinf_pos_iff c).1 hpos)
    intro w hw
    by_cases hwv : w = v
    · subst hwv; simp
    have h1 := rinf_eq_min huniq w hw hwv
    have h2 : u * hamming w v ≤ rinf V c * hamming w v :=
      mul_le_mul_of_nonneg_right hr (hamming_nonneg _ _)
    rw [inner_sub_left, hs w hw, hamming_comm, inner_sub_right]
    linarith
  tfae_have 2 → 1 := by
    intro h
    have hge : ∀ w ∈ V, w ≠ v → u * hamming v w ≤ ⟪c, w - v⟫ := by
      intro w hw _
      have := h w hw
      rw [inner_sub_left, hs w hw] at this
      linarith
    refine ⟨⟨hv, fun w hw => ?_⟩, ?_⟩
    · have := h w hw
      rw [inner_sub_left, hs w hw, inner_sub_right] at this
      have : 0 ≤ u * hamming v w := mul_nonneg hu.le (hamming_nonneg _ _)
      linarith
    · have huniq : IsUniqueOpt V c v := isUniqueOpt_of_forall_pos hv fun w hw hne =>
        lt_of_lt_of_le (mul_pos hu (hamming_pos hw hv hne.symm)) (hge w hw hne)
      change u ≤ distP V ∞ c
      rw [distP_eq_minRatio le_top huniq, le_minRatio_iff hv]
      intro w hw hne
      rw [dualExp_top, Real.rpow_one, hamming_comm, ← inner_sub_right]
      exact hge w hw hne
  tfae_have 2 → 3 := by
    intro h
    refine ⟨hvP, fun x hx hxv => ?_⟩
    have h1 : ⟪c - s, v⟫ ≤ ⟪c - s, x⟫ := by
      refine le_inner_of_mem_P (fun w hw => ?_) hx
      have := h w hw
      rw [inner_sub_right] at this
      linarith
    have h2 : 0 < u * ‖x - v‖ ^ 2 :=
      mul_pos hu (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxv)) 2)
    have := regObj_sub c (center V) u v x
    rw [inner_sub_right] at this
    linarith
  tfae_have 3 → 2 := by
    intro h w hw
    by_cases hwv : w = v
    · subst hwv; simp
    by_contra hneg
    push Not at hneg
    set a := ⟪c - s, w - v⟫ with ha_def
    set b := u * ‖w - v‖ ^ 2 with hb_def
    have hb : 0 < b := mul_pos hu (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hwv)) 2)
    have hba : 0 < b - a := by linarith
    set t := -a / (b - a) with ht_def
    have ht0 : 0 < t := div_pos (neg_pos.2 hneg) hba
    have ht1 : t ≤ 1 := (div_le_one hba).2 (by linarith)
    have hta : t * (b - a) = -a := div_mul_cancel₀ _ hba.ne'
    have hwP : w ∈ P V := subset_convexHull ℝ _ (Finset.mem_coe.2 hw)
    have hxP : v + t • (w - v) ∈ P V :=
      (convex_convexHull ℝ _).add_smul_sub_mem hvP hwP ⟨ht0.le, ht1⟩
    have hxv : v + t • (w - v) ≠ v := by
      intro hx
      have : t • (w - v) = 0 := by simpa using hx
      rcases smul_eq_zero.1 this with h0 | h0
      · exact ht0.ne' h0
      · exact hwv (sub_eq_zero.1 h0)
    have hlt := h.2 _ hxP hxv
    have hd := regObj_sub c (center V) u v (v + t • (w - v))
    rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs] at hd
    have e1 : t * b = t * a - a := by rw [mul_sub] at hta; linarith
    have e2 : t * a + u * (t ^ 2 * ‖w - v‖ ^ 2) = t ^ 2 * a := by
      have : u * (t ^ 2 * ‖w - v‖ ^ 2) = t * (t * b) := by rw [hb_def]; ring
      rw [this, e1]; ring
    have e3 : t ^ 2 * a < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  tfae_finish

omit [DecidableEq ι] in
/--
Paper: Lemma 2.4.
Lemma 2.4, final assertion: in that case `v` is the unique optimal vertex. -/
theorem margin_forms_unique {u : ℝ} (hu : 0 < u) {v c : E ι}
    (h : IsOpt V c v ∧ u ≤ rinf V c) : IsUniqueOpt V c v := by
  classical
  exact isUniqueOpt_of_isOpt_not_mem h.1 ((rinf_pos_iff c).1 (lt_of_lt_of_le hu h.2))

omit [DecidableEq ι] in
/--
Paper: Lemma 2.4.
The exactness threshold of quadratic regularization is `2 dist_∞(c)`:
if `v` is the unique optimum, the regularized problem returns `v` iff `μ ≤ 2 dist_∞(c)`. -/
theorem regularization_exact_iff {c v : E ι} (hv : IsUniqueOpt V c v) {μ : ℝ} (hμ : 0 < μ) :
    IsSolution (regObj c (center V) μ) (P V) v ↔ μ ≤ 2 * rinf V c := by
  classical
  have hu : 0 < μ / 2 := by positivity
  have := (margin_forms hu hv.1.1 c).out 1 3
  rw [show 2 * (μ / 2) = μ by ring] at this
  rw [← this]
  constructor
  · rintro ⟨_, h⟩; linarith
  · intro h; exact ⟨hv.1, by linarith⟩

omit [DecidableEq ι] in
/--
Paper: Lemma 3.2.
The radius event is a disjoint union of translated cones (used in
Lemma 3.2): for `u > 0`,
`{c : dist_∞(c) ≥ u} = ⋃_v (𝒩_v + 2u(z - v))`. -/
theorem rinf_superlevel_eq_iUnion {u : ℝ} (hu : 0 < u) :
    {c : E ι | u ≤ rinf V c} = ⋃ v ∈ V, shiftCone V v ((2 * u) • (center V - v)) := by
  classical
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion₂]
  constructor
  · intro h
    have hmf := (margin_forms hu (vstar_mem V c) c).out 1 2
    exact ⟨vstar V c, vstar_mem V c, hmf.1 ⟨vstar_isOpt V c, h⟩⟩
  · rintro ⟨v, hv, h⟩
    have hmf := (margin_forms hu hv c).out 1 2
    exact (hmf.2 h).2

omit [DecidableEq ι] in
theorem shiftCone_disjoint {u : ℝ} (hu : 0 < u) {v w : E ι} (hv : v ∈ V) (hw : w ∈ V)
    (hne : v ≠ w) :
    Disjoint (shiftCone V v ((2 * u) • (center V - v)))
      (shiftCone V w ((2 * u) • (center V - w))) := by
  classical
  rw [Set.disjoint_left]
  intro c h1 h2
  have a1 := ((margin_forms hu hv c).out 1 2).2 h1
  have a2 := ((margin_forms hu hw c).out 1 2).2 h2
  exact hne ((margin_forms_unique hu a2).2 v a1.1)

omit [DecidableEq ι] in
/--
Paper: Lemma 2.4.
The radius event is closed. -/
theorem isClosed_rinf_superlevel (u : ℝ) : IsClosed {c : E ι | u ≤ rinf V c} := by
  classical
  exact isClosed_le continuous_const continuous_rinf

omit [DecidableEq ι] in
/--
Paper: (3.3).
The shift `s_v = 2u(z - v)` lies in `L` and `‖s_v‖² = 4u²ρ²` ((3.3)). -/
theorem shift_mem_L_norm {u : ℝ} {v : E ι} (hv : v ∈ V) :
    (2 * u) • (center V - v) ∈ L V ∧ ‖(2 * u) • (center V - v)‖ ^ 2 = 4 * u ^ 2 * rho2 V := by
  classical
  refine ⟨(L V).smul_mem _ (center_sub_mem_L hv), ?_⟩
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_rev, norm_sub_center_sq hv]
  ring

/-! ### Remark after Lemma 2.4: the center of the regularizer -/

omit [DecidableEq ι] in
/--
Paper: Lemma 2.4.
The center `z` may be replaced by any `y ∈ z + L^⊥`. -/
theorem isSolution_regObj_center_shift {c y : E ι} (hy : y - center V ∈ (L V)ᗮ) {μ : ℝ}
    (v : E ι) :
    IsSolution (regObj c y μ) (P V) v ↔ IsSolution (regObj c (center V) μ) (P V) v := by
  classical
  obtain ⟨v0, hv0⟩ := nonempty V
  have key : ∀ x ∈ P V,
      regObj c y μ x = regObj c (center V) μ x + μ / 2 * ‖y - center V‖ ^ 2 := by
    intro x hx
    have hxz : x - center V ∈ L V := by
      have := (L V).sub_mem (sub_mem_L_of_mem_convexHull hx hv0) (center_sub_mem_L hv0)
      convert this using 1; abel
    have h0 : ⟪x - center V, y - center V⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hxz hy
    have e : x - y = (x - center V) - (y - center V) := by abel
    simp only [regObj]
    rw [e, norm_sub_sq_real, h0]
    ring
  constructor
  · rintro ⟨hvP, h⟩
    refine ⟨hvP, fun x hx hxv => ?_⟩
    have := h x hx hxv
    rw [key x hx, key v hvP] at this
    linarith
  · rintro ⟨hvP, h⟩
    refine ⟨hvP, fun x hx hxv => ?_⟩
    have := h x hx hxv
    rw [key x hx, key v hvP]
    linarith

omit [DecidableEq ι] in
/--
Paper: Lemma 2.4.
`½𝟙 ∈ z + L^⊥`. -/
theorem half1_mem_center_add_orth : (half1 : E ι) - center V ∈ (L V)ᗮ := by
  classical
  exact half1_sub_center_mem_orth (nonempty V)

omit [DecidableEq ι] in
/--
Paper: Lemma 2.4.
`0 ∈ z + L^⊥` iff every vertex has the same number of ones. -/
theorem zero_mem_center_add_orth_iff :
    (0 : E ι) - center V ∈ (L V)ᗮ ↔ ∃ k : ℝ, ∀ v ∈ V, l1 v = k := by
  classical
  have hh := half1_sub_center_mem_orth (V := V) (nonempty V)
  have e1 : (0 : E ι) - center V ∈ (L V)ᗮ ↔ (half1 : E ι) ∈ (L V)ᗮ := by
    constructor
    · intro h
      have := (L V)ᗮ.sub_mem hh h
      convert this using 1; abel
    · intro h
      have := (L V)ᗮ.sub_mem hh h
      convert this using 1; abel
  have hl1 : ∀ v ∈ V, ⟪(half1 : E ι), v⟫ = l1 v / 2 := by
    intro v hv
    rw [inner_eq_sum, l1, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases IsZeroOne.binary v hv i with h | h <;> rw [h] <;> norm_num
  rw [e1, mem_orth_iff_equal_vertex_costs]
  constructor
  · intro h
    obtain ⟨v0, hv0⟩ := nonempty V
    refine ⟨l1 v0, fun v hv => ?_⟩
    have := h v hv v0 hv0
    rw [hl1 v hv, hl1 v0 hv0] at this
    linarith
  · rintro ⟨k, hk⟩ v hv w hw
    rw [hl1 v hv, hl1 w hw, hk v hv, hk w hw]

end StabilityRadius
