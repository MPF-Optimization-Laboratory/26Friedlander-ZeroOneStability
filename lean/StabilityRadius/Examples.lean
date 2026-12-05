import StabilityRadius.Regularization
import StabilityRadius.EdgeCone

/-!
# Cube and coordinate-vector geometry

Computes centers, circumsphere radii and Hamming parameters for the cube and
coordinate vectors, the coordinate-vector stability radius, and the cube's
Gaussian width. These results support Table 1 and Section 4.2.
-/
open scoped RealInnerProductSpace ENNReal
open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace StabilityRadius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/--
Paper: Table 1.
The cube `{0,1}^ι`. -/
def cube (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (E ι) :=
  (Finset.univ : Finset (Finset ι)).image
    (fun S => WithLp.toLp 2 (fun i => if i ∈ S then (1 : ℝ) else 0))

/--
Paper: Table 1.
The coordinate vectors `e_i`. -/
def coordVecs (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (E ι) :=
  (Finset.univ : Finset ι).image (fun j => EuclideanSpace.single j (1 : ℝ))

/-! ### Membership and cardinality -/

lemma mem_cube_iff {x : E ι} : x ∈ cube ι ↔ ∀ i, x i = 0 ∨ x i = 1 := by
  constructor
  · intro hx i
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hx
    by_cases h : i ∈ S <;> simp [h]
  · intro h
    refine Finset.mem_image.2 ⟨Finset.univ.filter (fun i => x i = 1), Finset.mem_univ _, ?_⟩
    ext i
    rcases h i with h' | h' <;> simp [h']

lemma cube_card_aux : (cube ι).card = 2 ^ Fintype.card ι := by
  rw [cube, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_finset]
  intro S T h
  ext i
  have := congrArg (fun x : E ι => x i) h
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

omit [Fintype ι] in
lemma single_one_injective :
    Function.Injective (fun j : ι => EuclideanSpace.single j (1 : ℝ)) := by
  classical
  intro i j h
  have := congrArg (fun x : E ι => x i) h
  by_contra hij
  simp [hij] at this

lemma mem_coordVecs_iff {x : E ι} : x ∈ coordVecs ι ↔ ∃ j, x = EuclideanSpace.single j 1 := by
  simp [coordVecs, eq_comm]

lemma single_mem_coordVecs (j : ι) : EuclideanSpace.single j (1 : ℝ) ∈ coordVecs ι :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)

lemma coordVecs_card : (coordVecs ι).card = Fintype.card ι := by
  rw [coordVecs, Finset.card_image_of_injective _ single_one_injective, Finset.card_univ]

instance isZeroOne_cube [Nonempty ι] : IsZeroOne (cube ι) := by
  refine ⟨fun v hv i => mem_cube_iff.1 hv i, ?_⟩
  rw [cube_card_aux]
  have : 1 ≤ Fintype.card ι := Fintype.card_pos
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ Fintype.card ι := Nat.pow_le_pow_right (by norm_num) this

instance isZeroOne_coordVecs [Fact (2 ≤ Fintype.card ι)] : IsZeroOne (coordVecs ι) := by
  refine ⟨fun v hv i => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := mem_coordVecs_iff.1 hv
    by_cases h : i = j <;> simp [PiLp.single_apply, h]
  · rw [coordVecs_card]; exact Fact.out

omit [DecidableEq ι] in
/--
Paper: Table 1.
If `y - v₀ ∈ L` and `y - z ∈ L^⊥`, then `y = z`. -/
lemma center_eq_of_mem {V : Finset (E ι)} [IsZeroOne V] {y v0 : E ι} (hv0 : v0 ∈ V)
    (hyL : y - v0 ∈ L V) (hyO : y - center V ∈ (L V)ᗮ) : center V = y := by
  classical
  have h1 : y - center V ∈ L V := by
    have := (L V).sub_mem hyL (center_sub_mem_L hv0)
    convert this using 1; abel
  have := Submodule.inner_right_of_mem_orthogonal h1 hyO
  rw [inner_self_eq_zero, sub_eq_zero] at this
  exact this.symm

/-! ### Coordinate vectors -/

section coord

variable [Fact (2 ≤ Fintype.card ι)]

theorem hamming_coordVecs {v w : E ι} (hv : v ∈ coordVecs ι) (hw : w ∈ coordVecs ι)
    (hne : v ≠ w) : hamming v w = 2 := by
  obtain ⟨i, rfl⟩ := mem_coordVecs_iff.1 hv
  obtain ⟨j, rfl⟩ := mem_coordVecs_iff.1 hw
  have hij : i ≠ j := fun h => hne (by rw [h])
  have : ∀ k, |((EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) : E ι)) k| =
      (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  simp only [hamming, l1]
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp; norm_num

omit [DecidableEq ι] in
lemma card_pos_real : (0 : ℝ) < Fintype.card ι := by
  classical
  have : 2 ≤ Fintype.card ι := Fact.out
  exact_mod_cast (show 0 < Fintype.card ι by omega)

/--
Paper: Table 1.
`(1/d) 𝟙`, the center for the coordinate vectors. -/
def coordCenter (ι : Type*) [Fintype ι] : E ι :=
  WithLp.toLp 2 (fun _ => 1 / (Fintype.card ι : ℝ))

lemma norm_single_sub_coordCenter_sq (j : ι) :
    ‖EuclideanSpace.single j (1 : ℝ) - coordCenter ι‖ ^ 2 = 1 - 1 / Fintype.card ι := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := card_pos_real.ne'
  rw [EuclideanSpace.norm_sq_eq]
  have : ∀ k, ‖(EuclideanSpace.single j (1 : ℝ) - coordCenter ι) k‖ ^ 2 =
      (if k = j then 1 - 2 / (Fintype.card ι : ℝ) else 0) + 1 / (Fintype.card ι : ℝ) ^ 2 := by
    intro k
    by_cases hk : k = j
    · subst hk; simp [coordCenter]; ring
    · simp [coordCenter, hk, ]
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp
  field_simp
  ring

lemma coordCenter_sub_mem_L (j : ι) :
    coordCenter ι - EuclideanSpace.single j 1 ∈ L (coordVecs ι) := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := card_pos_real.ne'
  have e : coordCenter ι - EuclideanSpace.single j 1 =
      ∑ i, (1 / (Fintype.card ι : ℝ)) •
        (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1) := by
    ext k
    simp [coordCenter, PiLp.single_apply, Pi.single_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
    split_ifs <;> ring
  rw [e]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (vsub_mem_L (single_mem_coordVecs i) (single_mem_coordVecs j))

lemma center_coordVecs : center (coordVecs ι) = coordCenter ι := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by have : 2 ≤ Fintype.card ι := Fact.out; omega)
  obtain ⟨j⟩ := hne
  refine center_eq_of_mem (single_mem_coordVecs j) (coordCenter_sub_mem_L j) ?_
  refine sub_center_mem_orth_of_equidistant fun v hv w hw => ?_
  obtain ⟨a, rfl⟩ := mem_coordVecs_iff.1 hv
  obtain ⟨b, rfl⟩ := mem_coordVecs_iff.1 hw
  have h1 := norm_single_sub_coordCenter_sq (ι := ι) a
  have h2 := norm_single_sub_coordCenter_sq (ι := ι) b
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h1.trans h2.symm)

lemma inner_single_one (c : E ι) (i : ι) : ⟪c, EuclideanSpace.single i (1 : ℝ)⟫ = c i := by
  simp [EuclideanSpace.inner_single_right]

/--
Paper: Table 1.
The coordinate-vector squared radius in Table 1. -/
theorem rho2_coordVecs : rho2 (coordVecs ι) = 1 - 1 / Fintype.card ι := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by have : 2 ≤ Fintype.card ι := Fact.out; omega)
  obtain ⟨j⟩ := hne
  rw [← norm_sub_center_sq (single_mem_coordVecs j), center_coordVecs,
    norm_single_sub_coordCenter_sq]

/--
Paper: Section 1.
The coordinate-vector spacing application in Section 1. -/
theorem rinf_coordVecs {c : E ι} {j : ι} (hj : IsUniqueOpt (coordVecs ι) c
    (EuclideanSpace.single j 1)) :
    rinf (coordVecs ι) c = ((Finset.univ.erase j).inf' (by
      apply Finset.card_pos.1
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
      have : 2 ≤ Fintype.card ι := Fact.out
      omega) (fun i => c i) - c j) / 2 := by
  have hne : (Finset.univ.erase j).Nonempty := by
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
    have : 2 ≤ Fintype.card ι := Fact.out
    omega
  apply le_antisymm
  · obtain ⟨i, hi, him⟩ := Finset.exists_mem_eq_inf' hne (fun i => c i)
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have hne' : EuclideanSpace.single i (1 : ℝ) ≠ EuclideanSpace.single j 1 :=
      fun h => hij (single_one_injective h)
    have := rinf_eq_min hj _ (single_mem_coordVecs i) hne'
    rw [hamming_coordVecs (single_mem_coordVecs i) (single_mem_coordVecs j) hne',
      inner_single_one, inner_single_one] at this
    rw [him]
    linarith
  · obtain ⟨w, hw, hwne, heq⟩ := rinf_exists_attaining hj
    obtain ⟨i, rfl⟩ := mem_coordVecs_iff.1 hw
    have hij : i ≠ j := fun h => hwne (by rw [h])
    rw [hamming_coordVecs hw (single_mem_coordVecs j) hwne, inner_single_one,
      inner_single_one] at heq
    have : (Finset.univ.erase j).inf' hne (fun i => c i) ≤ c i :=
      Finset.inf'_le _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
    linarith

/--
Paper: Table 1.
The least Hamming distance in the coordinate-vector row of Table 1. -/
theorem hmin_coordVecs : hmin (coordVecs ι) = 2 := by
  obtain ⟨v, hv⟩ := nonempty (coordVecs ι)
  obtain ⟨w, hw, hne⟩ := exists_ne (coordVecs ι) v
  have hmem : (v, w) ∈ (coordVecs ι).offDiag :=
    Finset.mem_offDiag.2 ⟨hv, hw, hne.symm⟩
  have hnonempty : (coordVecs ι).offDiag.Nonempty := ⟨(v, w), hmem⟩
  simp only [hmin, hnonempty, dite_true]
  apply le_antisymm
  · have h := Finset.inf'_le (fun p : E ι × E ι => hamming p.1 p.2) hmem
    rwa [hamming_coordVecs hv hw hne.symm] at h
  · refine Finset.le_inf' _ _ fun p hp => ?_
    obtain ⟨hv, hw, hne⟩ := Finset.mem_offDiag.1 hp
    exact (hamming_coordVecs hv hw hne).ge

/--
Paper: Table 1.
The greatest edge Hamming distance in the coordinate-vector row of Table 1. -/
theorem hedge_coordVecs : hedge (coordVecs ι) = 2 := by
  have hset : (fun p : E ι × E ι => hamming p.1 p.2) ''
      {p | Adjacent (coordVecs ι) p.1 p.2} = {2} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
    · obtain ⟨v, hv⟩ := nonempty (coordVecs ι)
      obtain ⟨w, hw, hne⟩ := exists_ne (coordVecs ι) v
      have hadj : Adjacent (coordVecs ι) v w :=
        adjacent_of_nearest (IsZeroOne.binary) hv hw hne (fun y hy hyne => by
          rw [hamming_coordVecs hv hw hne.symm, hamming_coordVecs hv hy hyne.symm])
      exact ⟨(v, w), hadj, hamming_coordVecs hv hw hne.symm⟩
    · rintro _ ⟨⟨v, w⟩, hadj, rfl⟩
      exact hamming_coordVecs hadj.1 hadj.2.1 hadj.2.2.1
  simp only [hedge, hset, csSup_singleton]

end coord

/-! ### The cube -/

section cube

variable [Nonempty ι]

lemma zero_mem_cube : (0 : E ι) ∈ cube ι := mem_cube_iff.2 fun _i => Or.inl rfl

lemma one_mem_cube : (one : E ι) ∈ cube ι := mem_cube_iff.2 fun _i => Or.inr rfl

theorem center_cube : center (cube ι) = half1 := by
  refine center_eq_of_mem zero_mem_cube ?_ (half1_sub_center_mem_orth (nonempty _))
  have : (half1 : E ι) - 0 = (1 / 2 : ℝ) • (one - 0) := by
    ext i; simp
  rw [this]
  exact (L _).smul_mem _ (vsub_mem_L one_mem_cube zero_mem_cube)

/--
Paper: Table 1.
`ρ² = d/4` for the cube. -/
theorem rho2_cube : rho2 (cube ι) = Fintype.card ι / 4 := by
  simp [rho2, center_cube]

theorem card_cube : (cube ι).card = 2 ^ Fintype.card ι := cube_card_aux

/--
Paper: Table 1.
Flip coordinate `i` of `v`. -/
def cubeFlip (v : E ι) (i : ι) : E ι := WithLp.toLp 2 (fun j => if j = i then 1 - v j else v j)

omit [Fintype ι] in
lemma cubeFlip_apply (v : E ι) (i j : ι) : cubeFlip v i j = if j = i then 1 - v j else v j := by
  classical
  exact rfl

lemma cubeFlip_mem {v : E ι} (hv : v ∈ cube ι) (i : ι) : cubeFlip v i ∈ cube ι := by
  refine mem_cube_iff.2 fun j => ?_
  rw [cubeFlip_apply]
  by_cases h : j = i
  · rcases mem_cube_iff.1 hv j with h' | h' <;> simp [h, h']
  · simpa [h] using mem_cube_iff.1 hv j

lemma cubeFlip_ne {v : E ι} (hv : v ∈ cube ι) (i : ι) : cubeFlip v i ≠ v := by
  intro h
  have := congrArg (fun x : E ι => x i) h
  simp only [cubeFlip_apply, ite_true] at this
  rcases mem_cube_iff.1 hv i with h' | h' <;> rw [h'] at this <;> norm_num at this

omit [Fintype ι] in
lemma cubeFlip_sub_apply (v : E ι) (i j : ι) :
    (cubeFlip v i - v) j = if j = i then 1 - 2 * v i else 0 := by
  classical
  rw [PiLp.sub_apply, cubeFlip_apply]
  by_cases h : j = i
  · subst h; simp; ring
  · simp [h]

lemma inner_cubeFlip_sub (c v : E ι) (i : ι) : ⟪c, cubeFlip v i - v⟫ = c i * (1 - 2 * v i) := by
  rw [inner_eq_sum]
  simp_rw [cubeFlip_sub_apply]
  simp

lemma hamming_cubeFlip {v : E ι} (hv : v ∈ cube ι) (i : ι) : hamming (cubeFlip v i) v = 1 := by
  simp only [hamming, l1]
  simp_rw [cubeFlip_sub_apply]
  simp only [apply_ite, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rcases mem_cube_iff.1 hv i with h | h <;> rw [h] <;> norm_num

/--
Paper: Table 1.
The sign vertex `v_i = 1` iff `c_i < 0`. -/
def signVert (c : E ι) : E ι := WithLp.toLp 2 (fun i => if c i < 0 then 1 else 0)

omit [DecidableEq ι] [Fintype ι] in
lemma signVert_apply (c : E ι) (i : ι) : signVert c i = if c i < 0 then 1 else 0 := by
  classical
  exact rfl

lemma signVert_mem (c : E ι) : signVert c ∈ cube ι :=
  mem_cube_iff.2 fun i => by by_cases h : c i < 0 <;> simp [signVert_apply, h]

/--
Paper: Table 1.
Discussion: for the cube, adjacent vertices differ in one coordinate, so
`h̲ = h̄ = 1`. -/
theorem hmin_cube : hmin (cube ι) = 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hmem : (cubeFlip 0 i, (0 : E ι)) ∈ (cube ι).offDiag :=
    Finset.mem_offDiag.2 ⟨cubeFlip_mem zero_mem_cube i, zero_mem_cube, cubeFlip_ne zero_mem_cube i⟩
  have hne : (cube ι).offDiag.Nonempty := ⟨_, hmem⟩
  simp only [hmin, hne, dite_true]
  apply le_antisymm
  · have := Finset.inf'_le (fun p : E ι × E ι => hamming p.1 p.2) hmem
    rwa [hamming_cubeFlip zero_mem_cube i] at this
  · refine Finset.le_inf' _ _ fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hp
    exact one_le_hamming h1 h2 h3

lemma hamming_of_adjacent_cube {v w : E ι} (h : Adjacent (cube ι) v w) : hamming v w = 1 := by
  obtain ⟨hv, hw, hne, b, hb⟩ := h
  have hbv : IsOpt (cube ι) b v := (hb v hv).2 (Or.inl rfl)
  have hbw : IsOpt (cube ι) b w := (hb w hw).2 (Or.inr rfl)
  have ediff : ∀ k, w k ≠ v k → w k - v k = 1 - 2 * v k := by
    intro k hk
    rcases mem_cube_iff.1 hv k with h1 | h1 <;> rcases mem_cube_iff.1 hw k with h2 | h2 <;>
      simp_all ; norm_num
  have hterm : ∀ k, 0 ≤ b k * (w k - v k) := by
    intro k
    by_cases hk : w k = v k
    · simp [hk]
    · have := hbv.2 (cubeFlip v k) (cubeFlip_mem hv k)
      rw [← sub_nonneg, ← inner_sub_right, inner_cubeFlip_sub] at this
      rw [ediff k hk]; exact this
  have hsum : ∑ k, b k * (w k - v k) = 0 := by
    have e : ⟪b, w - v⟫ = ∑ k, b k * (w k - v k) := by rw [inner_eq_sum]; simp
    rw [← e, inner_sub_right]
    have := hbv.2 w hw; have := hbw.2 v hv; linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hterm k)).1 hsum
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ v k := by
    by_contra h; push Not at h; exact hne (PiLp.ext fun k => (h k).symm)
  have hfopt : IsOpt (cube ι) b (cubeFlip v k) := by
    refine ⟨cubeFlip_mem hv k, fun y hy => ?_⟩
    have h1 := hbv.2 y hy
    have : ⟪b, cubeFlip v k - v⟫ = 0 := by
      rw [inner_cubeFlip_sub, ← ediff k hk]; exact hzero k (Finset.mem_univ k)
    rw [inner_sub_right] at this
    linarith
  rcases (hb _ (cubeFlip_mem hv k)).1 hfopt with h | h
  · exact absurd h (cubeFlip_ne hv k)
  · rw [← h, hamming_comm, hamming_cubeFlip hv]

lemma adjacent_zero_cubeFlip (i : ι) : Adjacent (cube ι) 0 (cubeFlip 0 i) := by
  refine ⟨zero_mem_cube, cubeFlip_mem zero_mem_cube i, (cubeFlip_ne zero_mem_cube i).symm, ?_⟩
  set b : E ι := WithLp.toLp 2 (fun j => if j = i then 0 else 1) with hb_def
  have hbsum : ∀ x : E ι, ⟪b, x⟫ = ∑ j, (if j = i then 0 else 1) * x j := by
    intro x; rw [inner_eq_sum]
  have hnn : ∀ x ∈ cube ι, ∀ j ∈ Finset.univ, 0 ≤ (if j = i then (0 : ℝ) else 1) * x j := by
    intro x hx j _
    rcases mem_cube_iff.1 hx j with h | h <;> by_cases hj : j = i <;> simp [h, hj]
  have hb0 : ∀ x ∈ cube ι, 0 ≤ ⟪b, x⟫ := fun x hx => by
    rw [hbsum]; exact Finset.sum_nonneg (hnn x hx)
  refine ⟨b, fun x hx => ⟨fun hopt => ?_, fun h => ?_⟩⟩
  · have h1 := hopt.2 0 zero_mem_cube
    rw [inner_zero_right, hbsum] at h1
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (hnn x hx)).1
      (le_antisymm h1 (Finset.sum_nonneg (hnn x hx)))
    have hxj : ∀ j, j ≠ i → x j = 0 := fun j hj => by
      simpa [hj] using hz j (Finset.mem_univ j)
    rcases mem_cube_iff.1 hx i with h | h
    · left
      ext j; by_cases hj : j = i
      · subst hj; simpa using h
      · simpa using hxj j hj
    · right
      ext j; rw [cubeFlip_apply]; by_cases hj : j = i
      · subst hj; simp [h]
      · simp [hj, hxj j hj]
  · have hval : ⟪b, x⟫ = 0 := by
      rcases h with rfl | rfl
      · simp
      · rw [hbsum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [cubeFlip_apply]
        by_cases hj : j = i <;> simp [hj]
    exact ⟨hx, fun y hy => hval ▸ hb0 y hy⟩

theorem hedge_cube : hedge (cube ι) = 1 := by
  have hset : (fun p : E ι × E ι => hamming p.1 p.2) '' {p | Adjacent (cube ι) p.1 p.2} = {1} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
    · obtain ⟨i⟩ := ‹Nonempty ι›
      refine ⟨(0, cubeFlip 0 i), adjacent_zero_cubeFlip i, ?_⟩
      simp only
      rw [hamming_comm, hamming_cubeFlip zero_mem_cube i]
    · rintro _ ⟨⟨v, w⟩, hadj, rfl⟩
      exact hamming_of_adjacent_cube hadj
  simp only [hedge, hset, csSup_singleton]

/--
Paper: Section 4.
Section 4: for the cube, `𝔼 Y_V = d/√(2π)`. -/
lemma integral_abs_gaussianReal :
    ∫ x, |x| ∂(gaussianReal 0 1) = 2 / Real.sqrt (2 * Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-|x| ^ 2 / 2)) := by
    funext x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, sq_abs]
    ring
  rw [e, integral_const_mul]
  have h := integral_comp_abs (f := fun y : ℝ => y * Real.exp (-y ^ 2 / 2))
  rw [h]
  have h2 : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / 2) = 1 := by
    have := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [show (-(1 + 1) / 2 : ℝ) = -1 by norm_num, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
      Real.Gamma_one, Real.rpow_neg_one] at this
    norm_num at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    ring_nf
  rw [h2]
  ring

omit [DecidableEq ι] in
lemma integral_abs_coord (i : ι) : ∫ g, |g i| ∂gauss ι = 2 / Real.sqrt (2 * Real.pi) := by
  classical
  have hmp : MeasurePreserving (fun x : E ι => x i) (gauss ι) (gaussianReal 0 1) := by
    have := measurePreserving_eval_multivariateGaussian (μ := (0 : E ι))
      (S := (1 : Matrix ι ι ℝ)) (i := i) Matrix.PosSemidef.one
    simpa using this
  rw [← integral_abs_gaussianReal, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable continuous_abs.aestronglyMeasurable]

omit [DecidableEq ι] in
lemma integrable_abs_coord (i : ι) : Integrable (fun g : E ι => |g i|) (gauss ι) := by
  classical
  have : Integrable (fun g : E ι => g i) (gauss ι) :=
    (EuclideanSpace.proj i : E ι →L[ℝ] ℝ).integrable_comp (IsGaussian.integrable_id)
  exact this.abs

lemma Y_cube (g : E ι) : Y (cube ι) g = ∑ i, |g i| / 2 := by
  simp only [Y, nonempty (cube ι), dite_true, center_cube]
  have hterm : ∀ v ∈ cube ι, ⟪g, half1 - v⟫ = ∑ i, g i * (1 / 2 - v i) := by
    intro v _; rw [inner_eq_sum]; simp
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun v hv => ?_
    rw [hterm v hv]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases mem_cube_iff.1 hv i with h | h <;> rw [h]
    · have := le_abs_self (g i); linarith
    · have := neg_abs_le (g i); linarith
  · refine le_trans (le_of_eq ?_)
      (Finset.le_sup' (fun v => ⟪g, half1 - v⟫) (signVert_mem g))
    rw [hterm _ (signVert_mem g)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [signVert_apply]
    by_cases hc : g i < 0
    · simp only [hc, ite_true]; rw [abs_of_neg hc]; ring
    · simp only [hc, ite_false]; rw [abs_of_nonneg (not_lt.1 hc)]; ring

/--
Paper: Section 4.2.
The cube expected width in Section 4.2. -/
theorem integral_Y_cube :
    ∫ g, Y (cube ι) g ∂gauss ι = Fintype.card ι / Real.sqrt (2 * Real.pi) := by
  simp_rw [Y_cube]
  rw [integral_finsetSum _ fun i _ => (integrable_abs_coord i).div_const 2]
  simp_rw [integral_div, integral_abs_coord]
  simp
  ring

/--
Paper: Table 1.
The cube B_V value in Table 1. -/
theorem B_cube : B (cube ι) = Fintype.card ι * Real.sqrt (Real.log 2 / 2) := by
  rw [B, rho, rho2_cube, card_cube, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat,
    ← Real.sqrt_mul (by positivity)]
  rw [show (Fintype.card ι : ℝ) * Real.sqrt (Real.log 2 / 2) =
      Real.sqrt ((Fintype.card ι : ℝ) ^ 2 * (Real.log 2 / 2)) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
  congr 1
  ring

/--
Paper: Section 4.2.
The exact cube width ratio in Section 4.2. -/
theorem integral_Y_div_B_cube :
    (∫ g, Y (cube ι) g ∂gauss ι) / B (cube ι) = 1 / Real.sqrt (Real.pi * Real.log 2) := by
  have h : Real.sqrt (2 * Real.pi) * Real.sqrt (Real.log 2 / 2) =
      Real.sqrt (Real.pi * Real.log 2) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    positivity
  have h1 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have h2 : Real.sqrt (Real.log 2 / 2) ≠ 0 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  rw [integral_Y_cube, B_cube, ← h]
  field_simp

end cube

/--
Paper: Section 4.2.
`1/√(π log 2) ≈ 0.68`. -/
theorem one_div_sqrt_pi_log_two_approx :
    0.67 < 1 / Real.sqrt (Real.pi * Real.log 2) ∧ 1 / Real.sqrt (Real.pi * Real.log 2) < 0.69 := by
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have ha1 : 3.14 * 0.6931471803 < Real.pi * Real.log 2 := by nlinarith
  have ha2 : Real.pi * Real.log 2 < 3.15 * 0.6931471808 := by nlinarith
  have hpos : 0 < Real.sqrt (Real.pi * Real.log 2) := Real.sqrt_pos.2 (by linarith)
  constructor
  · rw [lt_one_div (by norm_num) hpos, Real.sqrt_lt' (by norm_num)]
    norm_num at ha2 ⊢
    linarith
  · rw [one_div_lt hpos (by norm_num), Real.lt_sqrt (by norm_num)]
    norm_num at ha1 ⊢
    linarith

end StabilityRadius
