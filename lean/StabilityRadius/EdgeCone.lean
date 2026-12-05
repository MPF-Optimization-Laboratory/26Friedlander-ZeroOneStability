import StabilityRadius.Basic

/-!
# Edge directions and vertex directions

Proves `adjacent_of_nearest`, adjacency lifting and `edgeCone_of_isZeroOne`.
The functional dual form of the edge-cone property suffices for the adjacent
minimum in Lemma 2.1 and the upper gap-radius bound.
The induction uses exposed faces and Hamming-nearest neighbors.
-/
open scoped RealInnerProductSpace
open Finset

noncomputable section

namespace StabilityRadius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/--
Paper: Lemma 2.1.
A finite set of 0/1 vectors (no cardinality condition). -/
def Binary (V : Finset (E ι)) : Prop := ∀ v ∈ V, ∀ i, v i = 0 ∨ v i = 1

/--
Paper: Lemma 2.1.
The cost `∑_{i ∈ S} (1 - 2 v_i) e_i`. -/
def bS (v : E ι) (S : Finset ι) : E ι := WithLp.toLp 2 (fun i => if i ∈ S then 1 - 2 * v i else 0)

lemma abs_sub_binary {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    |b - a| = (1 - 2 * a) * (b - a) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

lemma inner_bS {v y : E ι} (hv : ∀ i, v i = 0 ∨ v i = 1) (hy : ∀ i, y i = 0 ∨ y i = 1)
    (S : Finset ι) : ⟪bS v S, y - v⟫ = ∑ i ∈ S, |y i - v i| := by
  rw [inner_eq_sum]
  simp only [bS, PiLp.sub_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : ∑ x ∈ Finset.univ.filter (fun x => x ∉ S),
      (if x ∈ S then 1 - 2 * v x else 0) * (y x - v x) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.1 hi).2]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [hi, abs_sub_binary (hv i) (hy i)]

lemma hamming_eq_inner_bS_univ {v y : E ι} (hv : ∀ i, v i = 0 ∨ v i = 1)
    (hy : ∀ i, y i = 0 ∨ y i = 1) : hamming v y = ⟪bS v Finset.univ, y - v⟫ := by
  rw [inner_bS hv hy, hamming_comm, hamming, l1]
  simp

omit [DecidableEq ι] in
lemma one_le_hamming_of_binary {v w : E ι} (hv : ∀ i, v i = 0 ∨ v i = 1)
    (hw : ∀ i, w i = 0 ∨ w i = 1) (hne : v ≠ w) : 1 ≤ hamming v w := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ w i := by
    by_contra h; push Not at h; exact hne (PiLp.ext h)
  have h1 : |v i - w i| = 1 := by
    rcases hv i with h1 | h1 <;> rcases hw i with h2 | h2 <;> simp_all
  calc (1 : ℝ) = |v i - w i| := h1.symm
    _ ≤ ∑ j, |v j - w j| :=
      Finset.single_le_sum (f := fun j => |v j - w j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
    _ = hamming v w := by simp [hamming, l1]

omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
(1) A Hamming-nearest vertex is adjacent. -/
lemma adjacent_of_nearest {V : Finset (E ι)} (hB : Binary V) {v u : E ι} (hv : v ∈ V)
    (hu : u ∈ V) (hne : u ≠ v) (hmin : ∀ y ∈ V, y ≠ v → hamming v u ≤ hamming v y) :
    Adjacent V v u := by
  classical
  classical
  set D : Finset ι := Finset.univ.filter fun i => u i ≠ v i
  refine ⟨hv, hu, hne.symm, bS v Dᶜ, fun x hx => ?_⟩
  have hval : ∀ y ∈ V, ⟪bS v Dᶜ, y⟫ - ⟪bS v Dᶜ, v⟫ = ∑ i ∈ Dᶜ, |y i - v i| := by
    intro y hy; rw [← inner_sub_right, inner_bS (hB v hv) (hB y hy)]
  -- points agreeing with `v` off `D`
  have key : ∀ y ∈ V, (∑ i ∈ Dᶜ, |y i - v i| = 0) → y = v ∨ y = u := by
    intro y hy h0
    have hoff : ∀ i ∉ D, y i = v i := by
      intro i hi
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (y j - v j))).1 h0 i
        (Finset.mem_compl.2 hi)
      exact sub_eq_zero.1 (abs_eq_zero.1 this)
    by_cases hyv : y = v
    · exact Or.inl hyv
    right
    -- `diff(y, v) ⊆ D`, and `h(v,y) ≥ h(v,u) = |D|`, so `diff(y,v) = D`, so `y = u`.
    have hsub : ∀ i, y i ≠ v i → i ∈ D := fun i h => by
      by_contra hi; exact h (hoff i hi)
    have hu_h : hamming v u = ∑ i ∈ D, |u i - v i| := by
      rw [hamming_comm, hamming, l1]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => u i ≠ v i)]
      have : ∑ x ∈ Finset.univ.filter (fun i => ¬ u i ≠ v i), |(u - v) x| = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have := (Finset.mem_filter.1 hi).2; push Not at this; simp [this]
      rw [this, add_zero]; rfl
    have hy_h : hamming v y = ∑ i ∈ D, |y i - v i| := by
      rw [hamming_comm, hamming, l1]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => u i ≠ v i)]
      have : ∑ x ∈ Finset.univ.filter (fun i => ¬ u i ≠ v i), |(y - v) x| = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have h1 := (Finset.mem_filter.1 hi).2
          have : i ∉ D := by simp [D, h1]
          simp [hoff i this]
      rw [this, add_zero]; rfl
    have hle := hmin y hy hyv
    rw [hu_h, hy_h] at hle
    -- on `D`, `|u i - v i| = 1` and `|y i - v i| ≤ 1`
    have hDu : ∀ i ∈ D, |u i - v i| = 1 := by
      intro i hi
      have h1 := (Finset.mem_filter.1 hi).2
      rcases hB u hu i with a | a <;> rcases hB v hv i with b | b <;> simp_all
    have hDy : ∀ i ∈ D, |y i - v i| ≤ 1 := by
      intro i _
      rcases hB y hy i with a | a <;> rcases hB v hv i with b | b <;> simp [a, b]
    have heq : ∀ i ∈ D, |y i - v i| = 1 := by
      have hs : ∑ i ∈ D, (1 - |y i - v i|) ≤ 0 := by
        rw [Finset.sum_sub_distrib]
        have : ∑ i ∈ D, (1 : ℝ) = ∑ i ∈ D, |u i - v i| :=
          Finset.sum_congr rfl fun i hi => (hDu i hi).symm
        linarith
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => sub_nonneg.2 (hDy i hi))).1
        (le_antisymm hs (Finset.sum_nonneg fun i hi => sub_nonneg.2 (hDy i hi)))
      exact fun i hi => by linarith [h0 i hi]
    apply PiLp.ext
    intro i
    by_cases hi : i ∈ D
    · have h1 := heq i hi
      have h2 := (Finset.mem_filter.1 hi).2
      rcases hB y hy i with a | a <;> rcases hB v hv i with b | b <;>
        rcases hB u hu i with c | c <;> simp_all
    · have : u i = v i := by simpa [D] using hi
      rw [hoff i hi, this]
  constructor
  · intro hopt
    apply key x hx
    have h1 := hopt.2 v hv
    have h2 := hval x hx
    have h3 : 0 ≤ ∑ i ∈ Dᶜ, |x i - v i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · intro hxe
    refine ⟨hx, fun y hy => ?_⟩
    have h1 := hval y hy
    have h2 : 0 ≤ ∑ i ∈ Dᶜ, |y i - v i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h3 : ⟪bS v Dᶜ, x⟫ = ⟪bS v Dᶜ, v⟫ := by
      rcases hxe with rfl | rfl
      · rfl
      · have := hval x hx
        have hz : ∑ i ∈ Dᶜ, |x i - v i| = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have : x i = v i := by
              by_contra h
              exact (Finset.mem_compl.1 hi) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            simp [this]
        linarith
    linarith

open Classical in
omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
Adjacency in an exposed face lifts to `V`. -/
lemma adjacent_lift {V : Finset (E ι)} (b : E ι) {v w : E ι}
    (h : Adjacent (V.filter fun x => IsOpt V b x) v w) : Adjacent V v w := by
  classical
  classical
  set M := V.filter fun x => IsOpt V b x
  obtain ⟨hvM, hwM, hne, b', hb'⟩ := h
  have hv : v ∈ V := (Finset.mem_filter.1 hvM).1
  have hw : w ∈ V := (Finset.mem_filter.1 hwM).1
  -- m = optimal value of b
  set m := ⟪b, v⟫
  have hm : ∀ x ∈ V, m ≤ ⟪b, x⟫ := (Finset.mem_filter.1 hvM).2.2
  have hMm : ∀ x ∈ M, ⟪b, x⟫ = m := fun x hx =>
    le_antisymm ((Finset.mem_filter.1 hx).2.2 v hv) (hm x (Finset.mem_filter.1 hx).1)
  -- positive gap outside M
  have hout : ∀ x ∈ V, x ∉ M → m < ⟪b, x⟫ := by
    intro x hx hxM
    by_contra hle; push Not at hle
    apply hxM
    refine Finset.mem_filter.2 ⟨hx, hx, fun y hy => le_trans hle (hm y hy)⟩
  set S : ℝ := ∑ x ∈ V, |⟪b', x⟫|
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ x ∈ V, x ∉ M → m + δ ≤ ⟪b, x⟫ := by
    by_cases hne' : (V.filter fun x => x ∉ M).Nonempty
    · refine ⟨(V.filter fun x => x ∉ M).inf' hne' (fun x => ⟪b, x⟫ - m), ?_, ?_⟩
      · change 0 < _
        rw [Finset.lt_inf'_iff]
        intro x hx
        have := hout x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
        linarith
      · intro x hx hxM
        have hmem : x ∈ V.filter fun x => x ∉ M := by rw [Finset.mem_filter]; exact ⟨hx, hxM⟩
        have := Finset.inf'_le (fun x => ⟪b, x⟫ - m) hmem
        linarith
    · refine ⟨1, one_pos, fun x hx hxM => ?_⟩
      have hmem : x ∈ V.filter fun x => x ∉ M := by rw [Finset.mem_filter]; exact ⟨hx, hxM⟩
      exact absurd ⟨x, hmem⟩ hne'
  have hSabs : ∀ x ∈ V, |⟪b', x⟫| ≤ S := fun x hx =>
    Finset.single_le_sum (f := fun x => |⟪b', x⟫|) (fun _ _ => abs_nonneg _) hx
  set K : ℝ := (2 * S + 1) / δ
  have hK : K * δ = 2 * S + 1 := by simp only [K]; exact div_mul_cancel₀ _ hδ.ne'
  have hKpos : 0 ≤ K := by
    have : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  refine ⟨hv, hw, hne, K • b + b', fun x hx => ?_⟩
  have hval : ∀ y, ⟪K • b + b', y⟫ = K * ⟪b, y⟫ + ⟪b', y⟫ := fun y => by
    rw [inner_add_left, real_inner_smul_left]
  constructor
  · intro hopt
    -- x must be in M
    have hxM : x ∈ M := by
      by_contra hxM
      have h1 := hopt.2 v hv
      rw [hval, hval] at h1
      have h2 := hδle x hx hxM
      have h3 := hSabs x hx
      have h4 := hSabs v hv
      have h5 : K * (m + δ) ≤ K * ⟪b, x⟫ := mul_le_mul_of_nonneg_left h2 hKpos
      have := neg_abs_le ⟪b', x⟫
      have := le_abs_self ⟪b', v⟫
      nlinarith
    apply (hb' x hxM).1
    refine ⟨hxM, fun y hyM => ?_⟩
    have h1 := hopt.2 y (Finset.mem_filter.1 hyM).1
    rw [hval, hval, hMm x hxM, hMm y hyM] at h1
    linarith
  · intro hxe
    have hxM : x ∈ M := by rcases hxe with rfl | rfl <;> assumption
    have hoptM := (hb' x hxM).2 hxe
    refine ⟨hx, fun y hy => ?_⟩
    rw [hval, hval, hMm x hxM]
    by_cases hyM : y ∈ M
    · rw [hMm y hyM]; linarith [hoptM.2 y hyM]
    · have h2 := hδle y hy hyM
      have h3 := hSabs x hx
      have h4 := hSabs y hy
      have h5 : K * (m + δ) ≤ K * ⟪b, y⟫ := mul_le_mul_of_nonneg_left h2 hKpos
      have := le_abs_self ⟪b', x⟫
      have := neg_abs_le ⟪b', y⟫
      nlinarith

omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
(2) The edge-cone property for binary sets, by strong induction on `|V|`. -/
theorem edgeCone_binary : ∀ (N : ℕ) (V : Finset (E ι)), V.card ≤ N → Binary V →
    ∀ v ∈ V, ∀ ℓ : E ι, (∀ w, Adjacent V v w → 0 ≤ ⟪ℓ, w - v⟫) → ∀ x ∈ V, 0 ≤ ⟪ℓ, x - v⟫ := by
  classical
  classical
  intro N
  induction N with
  | zero =>
    intro V hV _ v hv
    exact absurd (Finset.card_pos.2 ⟨v, hv⟩) (by omega)
  | succ N ih =>
    intro V hcard hB v hv ℓ hadj x hx
    by_contra hneg
    push Not at hneg
    have hbv := hB v hv
    -- the tilt
    set Nn := V.filter fun y => ⟪ℓ, y - v⟫ < 0
    have hNn : Nn.Nonempty := ⟨x, Finset.mem_filter.2 ⟨hx, hneg⟩⟩
    set f : E ι → ℝ := fun y => hamming v y / (-⟪ℓ, y - v⟫)
    obtain ⟨ys, hysN, hys⟩ := Nn.exists_min_image f hNn
    have hys' := Finset.mem_filter.1 hysN
    have hysv : ys ≠ v := by
      intro h; rw [h, sub_self, inner_zero_right] at hys'; exact lt_irrefl _ hys'.2
    set lam := f ys
    have hlam : 0 < lam := by
      have := one_le_hamming_of_binary hbv (hB ys hys'.1) hysv.symm
      exact div_pos (by linarith) (by linarith [hys'.2])
    set b : E ι := bS v Finset.univ + lam • ℓ
    have hbval : ∀ y ∈ V, ⟪b, y - v⟫ = hamming v y + lam * ⟪ℓ, y - v⟫ := by
      intro y hy
      rw [inner_add_left, real_inner_smul_left, ← hamming_eq_inner_bS_univ hbv (hB y hy)]
    have hbnn : ∀ y ∈ V, 0 ≤ ⟪b, y - v⟫ := by
      intro y hy
      rw [hbval y hy]
      by_cases hly : ⟪ℓ, y - v⟫ < 0
      · have h1 := hys y (Finset.mem_filter.2 ⟨hy, hly⟩)
        have h2 : lam * (-⟪ℓ, y - v⟫) ≤ hamming v y := by
          have := (le_div_iff₀ (by linarith : (0:ℝ) < -⟪ℓ, y - v⟫)).1 h1
          linarith
        linarith
      · push Not at hly
        have := hamming_nonneg v y
        nlinarith
    have hys0 : ⟪b, ys - v⟫ = 0 := by
      rw [hbval ys hys'.1]
      have : lam * (-⟪ℓ, ys - v⟫) = hamming v ys := by
        simp only [lam, f]; exact div_mul_cancel₀ _ (by linarith [hys'.2])
      linarith
    have hvopt : IsOpt V b v := ⟨hv, fun y hy => by
      have := hbnn y hy; rw [inner_sub_right] at this; linarith⟩
    set M := V.filter fun y => IsOpt V b y
    have hvM : v ∈ M := Finset.mem_filter.2 ⟨hv, hvopt⟩
    have hysM : ys ∈ M := Finset.mem_filter.2 ⟨hys'.1, hys'.1, fun y hy => by
      have h1 := hbnn y hy
      rw [inner_sub_right] at h1 hys0
      linarith⟩
    by_cases hMV : M = V
    · -- every `y ≠ v` has `⟪ℓ, y - v⟫ < 0`; the nearest vertex is adjacent: contradiction.
      have hall : ∀ y ∈ V, y ≠ v → ⟪ℓ, y - v⟫ < 0 := by
        intro y hy hyv
        have hyM : y ∈ M := hMV ▸ hy
        have hopt := (Finset.mem_filter.1 hyM).2
        have h1 : ⟪b, y - v⟫ = 0 := by
          have a := hopt.2 v hv
          have c := hvopt.2 y hy
          rw [inner_sub_right]; linarith
        rw [hbval y hy] at h1
        have := one_le_hamming_of_binary hbv (hB y hy) (Ne.symm hyv)
        nlinarith
      have hne : (V.erase v).Nonempty := ⟨ys, Finset.mem_erase.2 ⟨hysv, hys'.1⟩⟩
      obtain ⟨u, huV, hu⟩ := (V.erase v).exists_min_image (fun y => hamming v y) hne
      have huv := Finset.mem_erase.1 huV
      have hadjU := adjacent_of_nearest hB hv huv.2 huv.1 (fun y hy hyv =>
        hu y (Finset.mem_erase.2 ⟨hyv, hy⟩))
      have := hadj u hadjU
      have := hall u huv.2 huv.1
      linarith
    · -- `M` is a proper face: induction.
      have hMsub : M ⊆ V := Finset.filter_subset _ _
      have hMcard : M.card ≤ N := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hMsub, hMV⟩)
        omega
      have hBM : Binary M := fun y hy => hB y (hMsub hy)
      have := ih M hMcard hBM v hvM ℓ (fun w hw => hadj w (adjacent_lift b hw)) ys hysM
      linarith [hys'.2]

omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
The edge-cone property holds for every 0/1 set. -/
theorem edgeCone_of_isZeroOne (V : Finset (E ι)) [hV : IsZeroOne V] : EdgeCone V :=
  open scoped Classical in
  fun v hv ℓ h x hx => edgeCone_binary V.card V le_rfl hV.binary v hv ℓ h x hx

end StabilityRadius
