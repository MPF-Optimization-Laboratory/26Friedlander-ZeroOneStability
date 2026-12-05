import StabilityRadius.Basic

/-!
# Distance to non-uniqueness

Proves the distance formula, the maximum stability-radius characterization,
both attained minima of (2.3), weak sharpness, differentiability
and the gap bounds. Edge directions are treated in `EdgeCone.lean`.
-/
open scoped RealInnerProductSpace ENNReal
open Finset

noncomputable section

namespace StabilityRadius

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Finset (E ι))

/--
Paper: (2.2).
The minimum in (2.2): `min_{w ≠ v} (c_w - c_v) / h(w, v)^{1/q}`,
with `1/q = dualExp p`. -/
def minRatio (p : ℝ≥0∞) (c v : E ι) : ℝ :=
  if h : (V.erase v).Nonempty then
    (V.erase v).inf' h (fun w => (⟪c, w⟫ - ⟪c, v⟫) / hamming w v ^ dualExp p)
  else 0

/--
Paper: Lemma 2.1.
The largest Hamming distance between two vertices. -/
def hmax : ℝ :=
  if h : V.offDiag.Nonempty then V.offDiag.sup' h (fun p => hamming p.1 p.2) else 0

/--
Paper: Lemma 2.1.
The optimal value `c ↦ min_{v ∈ V} c_v`. -/
def optValue (c : E ι) : ℝ :=
  if h : V.Nonempty then V.inf' h (fun v => ⟪c, v⟫) else 0

variable {V} [IsZeroOne V]

/-! ### Elementary facts -/

lemma dualExp_top : dualExp ∞ = 1 := by simp [dualExp]

lemma dualExp_one : dualExp 1 = 0 := by simp [dualExp]

omit [DecidableEq ι] in
lemma pnorm_top (e : E ι) : pnorm ∞ e = linf e := by
  classical
  simp [pnorm]

omit [DecidableEq ι] in
omit [Fintype ι] in
lemma linf_nonneg (x : E ι) : 0 ≤ linf x := by
  classical
  exact Real.iSup_nonneg fun _ => abs_nonneg _

omit [DecidableEq ι] in
omit [Fintype ι] in
lemma abs_le_linf [Finite ι] (x : E ι) (i : ι) : |x i| ≤ linf x := by
  classical
  exact le_ciSup (f := fun i => |x i|) (Set.finite_range _).bddAbove i

omit [DecidableEq ι] in
lemma linf_le_norm (x : E ι) : linf x ≤ ‖x‖ :=
  Real.iSup_le (fun i => by simpa using PiLp.norm_apply_le x i) (norm_nonneg _)

omit [DecidableEq ι] in
omit [Fintype ι] in
lemma linf_add_le [Finite ι] (x y : E ι) : linf (x + y) ≤ linf x + linf y := by
  classical
  exact Real.iSup_le (fun i => by
    simp only [PiLp.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (abs_le_linf x i) (abs_le_linf y i)))
    (add_nonneg (linf_nonneg x) (linf_nonneg y))

omit [DecidableEq ι] in
lemma pnorm_nonneg (p : ℝ≥0∞) (x : E ι) : 0 ≤ pnorm p x := by
  unfold pnorm
  split_ifs
  · exact linf_nonneg x
  · exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

omit [DecidableEq ι] in
lemma one_le_toReal {p : ℝ≥0∞} (hp : 1 ≤ p) (htop : p ≠ ∞) : 1 ≤ p.toReal := by
  have := ENNReal.toReal_mono htop hp
  simpa using this

omit [DecidableEq ι] in
lemma pnorm_zero {p : ℝ≥0∞} (hp : 1 ≤ p) : pnorm p (0 : E ι) = 0 := by
  classical
  by_cases htop : p = ∞
  · subst htop
    rw [pnorm_top]
    exact le_antisymm (Real.iSup_le (fun i => by simp) le_rfl) (linf_nonneg _)
  · have h0 : 0 < p.toReal := lt_of_lt_of_le one_pos (one_le_toReal hp htop)
    simp only [pnorm, htop, ↓reduceIte, PiLp.zero_apply, abs_zero]
    simp [Real.zero_rpow h0.ne', Real.zero_rpow (inv_pos.2 h0).ne']

omit [DecidableEq ι] in
lemma distTo_nonneg (p : ℝ≥0∞) (S : Set (E ι)) (c : E ι) : 0 ≤ distTo p S c :=
  Real.sInf_nonneg (by rintro _ ⟨e, -, rfl⟩; exact pnorm_nonneg p e)

omit [DecidableEq ι] in
lemma distTo_le {p : ℝ≥0∞} {S : Set (E ι)} {c e : E ι} (he : c + e ∈ S) :
    distTo p S c ≤ pnorm p e :=
  csInf_le ⟨0, by rintro _ ⟨e, -, rfl⟩; exact pnorm_nonneg p e⟩ ⟨e, he, rfl⟩

omit [DecidableEq ι] in
lemma distTo_eq_of {p : ℝ≥0∞} {S : Set (E ι)} {c : E ι} {r : ℝ}
    (h1 : ∃ e, c + e ∈ S ∧ pnorm p e = r) (h2 : ∀ e, c + e ∈ S → r ≤ pnorm p e) :
    distTo p S c = r := by
  unfold distTo
  apply IsLeast.csInf_eq
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := h1
    exact ⟨e, he, rfl⟩
  · rintro _ ⟨e, he, rfl⟩
    exact h2 e he

omit [DecidableEq ι] in
lemma distP_nonneg (p : ℝ≥0∞) (c : E ι) : 0 ≤ distP V p c := by
  classical
  exact distTo_nonneg _ _ _

omit [DecidableEq ι] in
lemma distP_eq_zero_of_mem {p : ℝ≥0∞} (hp : 1 ≤ p) {c : E ι} (hc : c ∈ nonUnique V) :
    distP V p c = 0 := by
  classical
  refine le_antisymm ?_ (distP_nonneg p c)
  have : c + 0 ∈ nonUnique V := by simpa using hc
  exact (distTo_le this).trans (pnorm_zero hp).le

variable (V) in
omit [DecidableEq ι] in
lemma erase_nonempty (v : E ι) : (V.erase v).Nonempty := by
  classical
  obtain ⟨w, hw, hne⟩ := exists_ne V v
  exact ⟨w, Finset.mem_erase.2 ⟨hne, hw⟩⟩

omit [DecidableEq ι] in
lemma gap_eq_zero_of_mem {c : E ι} (hc : c ∈ nonUnique V) : gap V c = 0 := by
  classical
  obtain ⟨a, b, hab, ha, hb⟩ := hc
  have hs := vstar_isOpt V c
  obtain ⟨u, hu, hune⟩ : ∃ u, IsOpt V c u ∧ u ≠ vstar V c := by
    by_cases h : a = vstar V c
    · exact ⟨b, hb, fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a, ha, h⟩
  unfold gap
  rw [dite_eq_left (erase_nonempty V _)]
  apply le_antisymm
  · refine (Finset.inf'_le _ (Finset.mem_erase.2 ⟨hune, hu.1⟩)).trans ?_
    have := hu.2 _ hs.1
    linarith
  · exact Finset.le_inf' _ _ fun w hw => by
      have := hs.2 w (Finset.mem_erase.1 hw).2
      linarith

/-! ### Hölder for `0/±1` vectors and the extremal perturbation -/

omit [DecidableEq ι] [Fintype ι] in
lemma abs_sub_coord {v w : E ι} (hv : v ∈ V) (hw : w ∈ V) (i : ι) :
    |w i - v i| = 0 ∨ |w i - v i| = 1 := by
  classical
  rcases IsZeroOne.binary v hv i with h1 | h1 <;>
    rcases IsZeroOne.binary w hw i with h2 | h2 <;> simp [h1, h2]

omit [DecidableEq ι] [Fintype ι] in
lemma abs_sub_coord_rpow {v w : E ι} (hv : v ∈ V) (hw : w ∈ V) {t : ℝ} (ht : 0 < t)
    (i : ι) : |w i - v i| ^ t = |w i - v i| := by
  classical
  rcases abs_sub_coord hv hw i with h | h <;> rw [h]
  · exact Real.zero_rpow ht.ne'
  · exact Real.one_rpow t

omit [DecidableEq ι] in
lemma hamming_eq_sum (v w : E ι) : hamming w v = ∑ i, |w i - v i| := by
  simp [hamming, l1]

omit [DecidableEq ι] in
lemma dualExp_eq {p : ℝ≥0∞} : dualExp p = 1 - (p.toReal)⁻¹ := by
  simp [dualExp, ENNReal.toReal_inv]

omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
Hölder's inequality for `a = w - v`, whose entries lie in `{0, ±1}`:
`∑ |e_i| |a_i| ≤ ‖e‖_p h(w, v)^{1/q}`. -/
lemma sum_abs_mul_le {p : ℝ≥0∞} (hp : 1 ≤ p) {v w : E ι} (hv : v ∈ V) (hw : w ∈ V)
    (e : E ι) : ∑ i, |e i| * |w i - v i| ≤ pnorm p e * hamming w v ^ dualExp p := by
  classical
  by_cases htop : p = ∞
  · subst htop
    rw [pnorm_top, dualExp_top, Real.rpow_one, hamming_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (abs_le_linf e i) (abs_nonneg _)
  · have hp1 := one_le_toReal hp htop
    have hpn : pnorm p e = (∑ i, |e i| ^ p.toReal) ^ (1 / p.toReal) := by
      simp [pnorm, htop]
    rcases hp1.eq_or_lt with h1 | h1
    · rw [hpn, dualExp_eq, ← h1]
      simp only [Real.rpow_one, div_one, inv_one, sub_self, Real.rpow_zero, mul_one]
      exact Finset.sum_le_sum fun i _ => by
        rcases abs_sub_coord hv hw i with h | h <;> rw [h] <;> simp
    · have hpq := Real.HolderConjugate.conjExponent h1
      have := Real.inner_le_Lp_mul_Lq (s := Finset.univ) (f := fun i => |e i|)
        (g := fun i => |w i - v i|) hpq
      simp only [abs_abs] at this
      rw [hpn, dualExp_eq, hpq.one_sub_inv, hamming_eq_sum]
      refine this.trans_eq ?_
      congr 1
      rw [one_div]
      congr 1
      exact Finset.sum_congr rfl fun i _ => abs_sub_coord_rpow hv hw hpq.symm.pos i

omit [DecidableEq ι] in
lemma neg_le_inner_sub {p : ℝ≥0∞} (hp : 1 ≤ p) {v w : E ι} (hv : v ∈ V) (hw : w ∈ V)
    (e : E ι) : -(pnorm p e * hamming w v ^ dualExp p) ≤ ⟪e, w - v⟫ := by
  classical
  have h := sum_abs_mul_le hp hv hw e
  have hsum : ⟪e, w - v⟫ = ∑ i, e i * (w i - v i) := by rw [inner_eq_sum]; simp
  have : -(∑ i, |e i| * |w i - v i|) ≤ ∑ i, e i * (w i - v i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => by rw [← abs_mul]; exact neg_abs_le _
  rw [hsum]
  linarith

omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
`‖t (w - v)‖_p = t h(w, v)^{1/p}` for distinct vertices and `t ≥ 0`. -/
lemma pnorm_smul_sub {p : ℝ≥0∞} (hp : 1 ≤ p) {v w : E ι} (hv : v ∈ V) (hw : w ∈ V)
    (hne : w ≠ v) {t : ℝ} (ht : 0 ≤ t) :
    pnorm p (t • (w - v)) = t * hamming w v ^ (1 - dualExp p) := by
  classical
  have hcoord : ∀ i, |(t • (w - v)) i| = t * |w i - v i| := fun i => by
    simp [abs_mul, abs_of_nonneg ht]
  by_cases htop : p = ∞
  · subst htop
    rw [pnorm_top, dualExp_top, sub_self, Real.rpow_zero, mul_one]
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ v i := by
      by_contra h
      push Not at h
      exact hne (PiLp.ext h)
    have hi1 : |w i - v i| = 1 :=
      (abs_sub_coord hv hw i).resolve_left (by simpa [sub_eq_zero] using hi)
    apply le_antisymm
    · refine Real.iSup_le (fun j => ?_) ht
      rw [hcoord]
      rcases abs_sub_coord hv hw j with h | h <;> rw [h] <;> simp [ht]
    · calc t = |(t • (w - v)) i| := by rw [hcoord, hi1, mul_one]
        _ ≤ _ := abs_le_linf _ i
  · have hp0 : 0 < p.toReal := lt_of_lt_of_le one_pos (one_le_toReal hp htop)
    have hdual : 1 - dualExp p = 1 / p.toReal := by rw [dualExp_eq]; ring
    simp only [pnorm, htop, ↓reduceIte, hdual, hcoord]
    have : ∑ i, (t * |w i - v i|) ^ p.toReal = t ^ p.toReal * hamming w v := by
      rw [hamming_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Real.mul_rpow ht (abs_nonneg _), abs_sub_coord_rpow hv hw hp0 i]
    rw [this, Real.mul_rpow (Real.rpow_nonneg ht _) (hamming_nonneg _ _), ← Real.rpow_mul ht,
      mul_one_div_cancel hp0.ne', Real.rpow_one]

omit [DecidableEq ι] in
lemma hamming_pos {v w : E ι} (hv : v ∈ V) (hw : w ∈ V) (hne : w ≠ v) : 0 < hamming w v := by
  classical
  exact lt_of_lt_of_le one_pos (one_le_hamming hw hv hne)

omit [DecidableEq ι] in
lemma excess_pos {c v : E ι} (hv : IsUniqueOpt V c v) {w : E ι} (hw : w ∈ V) (hne : w ≠ v) :
    0 < ⟪c, w⟫ - ⟪c, v⟫ := by
  classical
  by_contra h
  push Not at h
  apply hne
  apply hv.2
  refine ⟨hw, fun x hx => ?_⟩
  have := hv.1.2 x hx
  linarith

omit [DecidableEq ι] in
lemma minRatio_eq (p : ℝ≥0∞) (c v : E ι) :
    minRatio V p c v = (V.erase v).inf' (erase_nonempty V v)
      (fun w => (⟪c, w⟫ - ⟪c, v⟫) / hamming w v ^ dualExp p) := by
  classical
  unfold minRatio
  rw [dite_eq_left (erase_nonempty V v)]

omit [DecidableEq ι] in
lemma minRatio_mul_le {p : ℝ≥0∞} {c v w : E ι} (hv : v ∈ V) (hw : w ∈ V) (hne : w ≠ v) :
    minRatio V p c v * hamming w v ^ dualExp p ≤ ⟪c, w⟫ - ⟪c, v⟫ := by
  classical
  have hpos := Real.rpow_pos_of_pos (hamming_pos hv hw hne) (dualExp p)
  have : minRatio V p c v ≤ (⟪c, w⟫ - ⟪c, v⟫) / hamming w v ^ dualExp p := by
    rw [minRatio_eq]
    exact Finset.inf'_le _ (Finset.mem_erase.2 ⟨hne, hw⟩)
  rwa [le_div_iff₀ hpos] at this

omit [DecidableEq ι] in
lemma minRatio_attained (p : ℝ≥0∞) (c v : E ι) : ∃ w ∈ V, w ≠ v ∧
    minRatio V p c v = (⟪c, w⟫ - ⟪c, v⟫) / hamming w v ^ dualExp p := by
  classical
  rw [minRatio_eq]
  obtain ⟨w, hw, h⟩ := Finset.exists_mem_eq_inf' (erase_nonempty V v)
    (fun w => (⟪c, w⟫ - ⟪c, v⟫) / hamming w v ^ dualExp p)
  exact ⟨w, (Finset.mem_erase.1 hw).2, (Finset.mem_erase.1 hw).1, h⟩

omit [DecidableEq ι] in
lemma minRatio_pos {p : ℝ≥0∞} {c v : E ι} (hv : IsUniqueOpt V c v) : 0 < minRatio V p c v := by
  classical
  obtain ⟨w, hw, hne, h⟩ := minRatio_attained (V := V) p c v
  rw [h]
  exact div_pos (excess_pos hv hw hne) (Real.rpow_pos_of_pos (hamming_pos hv.1.1 hw hne) _)

omit [DecidableEq ι] in
lemma le_minRatio_iff {p : ℝ≥0∞} {c v : E ι} (hvV : v ∈ V) {u : ℝ} :
    u ≤ minRatio V p c v ↔ ∀ w ∈ V, w ≠ v → u * hamming w v ^ dualExp p ≤ ⟪c, w⟫ - ⟪c, v⟫ := by
  classical
  rw [minRatio_eq, Finset.le_inf'_iff]
  constructor
  · intro h w hw hne
    have := h w (Finset.mem_erase.2 ⟨hne, hw⟩)
    rwa [le_div_iff₀ (Real.rpow_pos_of_pos (hamming_pos hvV hw hne) _)] at this
  · intro h w hw
    obtain ⟨hne, hw⟩ := Finset.mem_erase.1 hw
    rw [le_div_iff₀ (Real.rpow_pos_of_pos (hamming_pos hvV hw hne) _)]
    exact h w hw hne

omit [DecidableEq ι] in
lemma isOpt_of_forall_nonneg {c v : E ι} (hvV : v ∈ V)
    (h : ∀ w ∈ V, w ≠ v → 0 ≤ ⟪c, w - v⟫) : IsOpt V c v := by
  classical
  refine ⟨hvV, fun w hw => ?_⟩
  by_cases hne : w = v
  · rw [hne]
  · have := h w hw hne
    rw [inner_sub_right] at this
    linarith

omit [DecidableEq ι] in
lemma isUniqueOpt_of_forall_pos {c v : E ι} (hvV : v ∈ V)
    (h : ∀ w ∈ V, w ≠ v → 0 < ⟪c, w - v⟫) : IsUniqueOpt V c v := by
  classical
  refine ⟨isOpt_of_forall_nonneg hvV fun w hw hne => (h w hw hne).le, fun w hw => ?_⟩
  by_contra hne
  have h1 := h w hw.1 hne
  have h2 := hw.2 v hvV
  rw [inner_sub_right] at h1
  linarith

omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
The Hölder step: `⟪c + e, w - v⟫ ≥ (c_w - c_v) - ‖e‖_p h(w,v)^{1/q}`. -/
lemma inner_add_sub_ge {p : ℝ≥0∞} (hp : 1 ≤ p) {c v w : E ι} (hv : v ∈ V) (hw : w ∈ V)
    (e : E ι) :
    ⟪c, w⟫ - ⟪c, v⟫ - pnorm p e * hamming w v ^ dualExp p ≤ ⟪c + e, w - v⟫ := by
  classical
  have h1 := neg_le_inner_sub hp hv hw e
  rw [inner_add_left, inner_sub_right c]
  linarith

omit [DecidableEq ι] in
lemma inner_add_pos_of_lt {p : ℝ≥0∞} (hp : 1 ≤ p) {c v : E ι} (hv : IsUniqueOpt V c v)
    {e : E ι} (he : pnorm p e < minRatio V p c v) {w : E ι} (hw : w ∈ V) (hne : w ≠ v) :
    0 < ⟪c + e, w - v⟫ := by
  classical
  have h1 := inner_add_sub_ge (c := c) hp hv.1.1 hw e
  have h2 := minRatio_mul_le (p := p) (c := c) hv.1.1 hw hne
  have hpos := Real.rpow_pos_of_pos (hamming_pos hv.1.1 hw hne) (dualExp p)
  have h3 := mul_lt_mul_of_pos_right he hpos
  linarith

omit [DecidableEq ι] in
lemma inner_add_nonneg_of_le {p : ℝ≥0∞} (hp : 1 ≤ p) {c v : E ι} (hvV : v ∈ V)
    {e : E ι} (he : pnorm p e ≤ minRatio V p c v) {w : E ι} (hw : w ∈ V) (hne : w ≠ v) :
    0 ≤ ⟪c + e, w - v⟫ := by
  classical
  have h1 := inner_add_sub_ge (c := c) hp hvV hw e
  have h2 := minRatio_mul_le (p := p) (c := c) hvV hw hne
  have hpos := Real.rpow_pos_of_pos (hamming_pos hvV hw hne) (dualExp p)
  have h3 := mul_le_mul_of_nonneg_right he hpos.le
  linarith

omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
The extremal perturbations `e = λ (g_{w₀}/s) (v - w₀)` along an attaining `w₀`. -/
lemma exists_extremal {p : ℝ≥0∞} (hp : 1 ≤ p) {c v : E ι} (hv : IsUniqueOpt V c v) :
    ∃ w₀ ∈ V, w₀ ≠ v ∧ ∀ l : ℝ, 0 ≤ l → ∃ e, pnorm p e = l * minRatio V p c v ∧
      ⟪c + e, w₀ - v⟫ = (1 - l) * (⟪c, w₀⟫ - ⟪c, v⟫) := by
  classical
  obtain ⟨w₀, hw₀, hne, hr⟩ := minRatio_attained (V := V) p c v
  refine ⟨w₀, hw₀, hne, fun l hl => ?_⟩
  have hvV := hv.1.1
  set g := ⟪c, w₀⟫ - ⟪c, v⟫
  set s := hamming w₀ v
  have hg : 0 < g := excess_pos hv hw₀ hne
  have hs : 0 < s := hamming_pos hvV hw₀ hne
  refine ⟨(l * (g / s)) • (v - w₀), ?_, ?_⟩
  · rw [pnorm_smul_sub hp hw₀ hvV (Ne.symm hne) (by positivity), hamming_comm, hr,
      Real.rpow_sub hs, Real.rpow_one]
    have : 0 < s ^ dualExp p := Real.rpow_pos_of_pos hs _
    field_simp
  · have hss : ⟪w₀ - v, w₀ - v⟫ = s := by
      rw [real_inner_self_eq_norm_sq, norm_sub_sq_eq_hamming hw₀ hvV]
    have : v - w₀ = -(w₀ - v) := by abel
    rw [inner_add_left, this, real_inner_smul_left, inner_neg_left, hss, inner_sub_right c]
    field_simp
    ring

/-! ### Lemma 2.1 -/

omit [DecidableEq ι] in
lemma minRatio_le_of_mem_nonUnique {p : ℝ≥0∞} (hp : 1 ≤ p) {c v : E ι}
    (hv : IsUniqueOpt V c v) {e : E ι} (he : c + e ∈ nonUnique V) :
    minRatio V p c v ≤ pnorm p e := by
  classical
  by_contra h
  push Not at h
  have hu := isUniqueOpt_of_forall_pos hv.1.1 fun w hw hne => inner_add_pos_of_lt hp hv h hw hne
  obtain ⟨a, b, hab, ha, hb⟩ := he
  exact hab ((hu.2 a ha).trans (hu.2 b hb).symm)

omit [DecidableEq ι] in
lemma exists_tight {p : ℝ≥0∞} (hp : 1 ≤ p) {c v : E ι} (hv : IsUniqueOpt V c v) :
    ∃ w₀ ∈ V, w₀ ≠ v ∧ ∃ e, pnorm p e = minRatio V p c v ∧ IsOpt V (c + e) v ∧
      ⟪c + e, w₀ - v⟫ = 0 := by
  classical
  obtain ⟨w₀, hw₀, hne, h⟩ := exists_extremal hp hv
  obtain ⟨e, he1, he2⟩ := h 1 zero_le_one
  rw [one_mul] at he1
  rw [sub_self, zero_mul] at he2
  exact ⟨w₀, hw₀, hne, e, he1, isOpt_of_forall_nonneg hv.1.1 fun w hw hne' =>
    inner_add_nonneg_of_le hp hv.1.1 he1.le hw hne', he2⟩

omit [DecidableEq ι] in
/--
Paper: (2.2).
(2.2), first equality with the minimum:
`dist_p(c) = min_{v ≠ v⋆} (c_v - c_{v⋆}) / h(v, v⋆)^{1/q}`. -/
theorem distP_eq_minRatio {p : ℝ≥0∞} (hp : 1 ≤ p) {c v : E ι} (hv : IsUniqueOpt V c v) :
    distP V p c = minRatio V p c v := by
  classical
  apply distTo_eq_of
  · obtain ⟨w₀, hw₀, hne, e, he1, hopt, h0⟩ := exists_tight hp hv
    refine ⟨e, ⟨v, w₀, hne.symm, hopt, hw₀, fun x hx => ?_⟩, he1⟩
    have := hopt.2 x hx
    rw [inner_sub_right] at h0
    linarith
  · exact fun e he => minRatio_le_of_mem_nonUnique hp hv he

omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
`v⋆` stays optimal for every `c + e` with `‖e‖_p ≤ dist_p(c)`. -/
theorem isOpt_add_of_pnorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) {c v : E ι} (hv : IsUniqueOpt V c v)
    {e : E ι} (he : pnorm p e ≤ distP V p c) : IsOpt V (c + e) v := by
  classical
  rw [distP_eq_minRatio hp hv] at he
  exact isOpt_of_forall_nonneg hv.1.1 fun w hw hne => inner_add_nonneg_of_le hp hv.1.1 he hw hne

omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
Every `c + e` with `‖e‖_p < dist_p(c)` has unique optimum `v⋆`. -/
theorem isUniqueOpt_add_of_pnorm_lt {p : ℝ≥0∞} (hp : 1 ≤ p) {c v : E ι}
    (hv : IsUniqueOpt V c v) {e : E ι} (he : pnorm p e < distP V p c) :
    IsUniqueOpt V (c + e) v := by
  classical
  rw [distP_eq_minRatio hp hv] at he
  exact isUniqueOpt_of_forall_pos hv.1.1 fun w hw hne => inner_add_pos_of_lt hp hv he hw hne

omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
`dist_p(c)` is the largest `r` for which `v⋆` is optimal for every `c + e` with
`‖e‖_p ≤ r`. At `p = ∞` this identifies the classical stability radius with `dist_∞(c)`. -/
theorem distP_isGreatest {p : ℝ≥0∞} (hp : 1 ≤ p) {c v : E ι} (hv : IsUniqueOpt V c v) :
    IsGreatest {r : ℝ | 0 ≤ r ∧ ∀ e, pnorm p e ≤ r → IsOpt V (c + e) v} (distP V p c) := by
  classical
  refine ⟨⟨distP_nonneg p c, fun e he => isOpt_add_of_pnorm_le hp hv he⟩, ?_⟩
  rintro r ⟨hr0, hr⟩
  rw [distP_eq_minRatio hp hv]
  by_contra hlt
  push Not at hlt
  have hm := minRatio_pos (p := p) hv
  obtain ⟨w₀, hw₀, hne, h⟩ := exists_extremal hp hv
  obtain ⟨e, he1, he2⟩ := h (r / minRatio V p c v) (div_nonneg hr0 hm.le)
  rw [div_mul_cancel₀ _ hm.ne'] at he1
  have h1 := (hr e he1.le).2 w₀ hw₀
  have hg := excess_pos hv hw₀ hne
  have hl : 1 < r / minRatio V p c v := (one_lt_div hm).2 hlt
  have := mul_pos (sub_pos.2 hl) hg
  rw [inner_sub_right] at he2
  nlinarith

omit [DecidableEq ι] in
/--
Paper: (2.2).
(2.2) at `p = ∞`: `dist_∞(c) = min_{v ≠ v⋆} (c_v - c_{v⋆}) / h(v, v⋆)`. -/
theorem rinf_eq_min {c v : E ι} (hv : IsUniqueOpt V c v) :
    ∀ w ∈ V, w ≠ v → rinf V c * hamming w v ≤ ⟪c, w⟫ - ⟪c, v⟫ := by
  classical
  intro w hw hne
  have h := minRatio_mul_le (p := ∞) (c := c) hv.1.1 hw hne
  rw [dualExp_top, Real.rpow_one, ← distP_eq_minRatio le_top hv] at h
  exact h

omit [DecidableEq ι] in
theorem rinf_exists_attaining {c v : E ι} (hv : IsUniqueOpt V c v) :
    ∃ w ∈ V, w ≠ v ∧ rinf V c * hamming w v = ⟪c, w⟫ - ⟪c, v⟫ := by
  classical
  obtain ⟨w, hw, hne, h⟩ := minRatio_attained (V := V) ∞ c v
  refine ⟨w, hw, hne, ?_⟩
  rw [dualExp_top, Real.rpow_one] at h
  change distP V ∞ c * _ = _
  rw [distP_eq_minRatio le_top hv, h, div_mul_cancel₀ _ (hamming_pos hv.1.1 hw hne).ne']

omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
Lemma 2.1, `p = ∞`: the minimum is attained at a vertex adjacent
to `v⋆` (needs the locally proved edge-cone interface). -/
theorem rinf_attained_adjacent (hEC : EdgeCone V) {c v : E ι}
    (hv : IsUniqueOpt V c v) :
    ∃ w, Adjacent V v w ∧ rinf V c * hamming w v = ⟪c, w⟫ - ⟪c, v⟫ := by
  classical
  have hvV := hv.1.1
  set A := V.filter (fun w => Adjacent V v w) with hAdef
  have hA : A.Nonempty := by
    by_contra hA
    rw [Finset.not_nonempty_iff_eq_empty] at hA
    obtain ⟨x, hx, hne⟩ := exists_ne V v
    have h0 := hEC v hvV (v - x) (fun w hw => by
      have : w ∈ A := Finset.mem_filter.2 ⟨hw.2.1, hw⟩
      rw [hA] at this
      simp at this) x hx
    have h1 : ⟪v - x, x - v⟫ = -hamming x v := by
      rw [show v - x = -(x - v) by abel, inner_neg_left, real_inner_self_eq_norm_sq,
        norm_sub_sq_eq_hamming hx hvV]
    have := hamming_pos hvV hx hne
    linarith
  obtain ⟨w', hw'A, hw'⟩ := Finset.exists_mem_eq_inf' hA
    (fun w => (⟪c, w⟫ - ⟪c, v⟫) / hamming w v)
  set α := A.inf' hA (fun w => (⟪c, w⟫ - ⟪c, v⟫) / hamming w v) with hαdef
  have hadj : ∀ w ∈ A, α * hamming w v ≤ ⟪c, w⟫ - ⟪c, v⟫ := fun w hw => by
    have hw2 := (Finset.mem_filter.1 hw).2
    have := Finset.inf'_le (fun w => (⟪c, w⟫ - ⟪c, v⟫) / hamming w v) hw
    rwa [le_div_iff₀ (hamming_pos hvV hw2.2.1 (Ne.symm hw2.2.2.1))] at this
  have hall : ∀ x ∈ V, α * hamming x v ≤ ⟪c, x⟫ - ⟪c, v⟫ := by
    intro x hx
    have := hEC v hvV (c - (2 * α) • (center V - v)) (fun w hw => by
      have h := hadj w (Finset.mem_filter.2 ⟨hw.2.1, hw⟩)
      rw [inner_sub_left, real_inner_smul_left, inner_center_sub hvV hw.2.1, inner_sub_right,
        hamming_comm v w]
      linarith) x hx
    rw [inner_sub_left, real_inner_smul_left, inner_center_sub hvV hx, inner_sub_right,
      hamming_comm v x] at this
    linarith
  obtain ⟨x0, hx0, hne0, h0⟩ := rinf_exists_attaining hv
  have hw'adj := (Finset.mem_filter.1 hw'A).2
  have hs' := hamming_pos hvV hw'adj.2.1 (Ne.symm hw'adj.2.2.1)
  have hs0 := hamming_pos hvV hx0 hne0
  have h1 : α ≤ rinf V c := by
    have := hall x0 hx0
    rw [← h0] at this
    exact le_of_mul_le_mul_right this hs0
  have h2 : rinf V c * hamming w' v ≤ ⟪c, w'⟫ - ⟪c, v⟫ :=
    rinf_eq_min hv w' hw'adj.2.1 (Ne.symm hw'adj.2.2.1)
  have h3 : α * hamming w' v = ⟪c, w'⟫ - ⟪c, v⟫ := by
    rw [hw', div_mul_cancel₀ _ hs'.ne']
  refine ⟨w', hw'adj, le_antisymm h2 ?_⟩
  rw [← h3]
  exact mul_le_mul_of_nonneg_right h1 hs'.le

omit [DecidableEq ι] in
/--
Paper: (2.3).
The all-vertex minimum in (2.3), including attainment. -/
theorem rinf_isLeast_ratios {c v : E ι} (hv : IsUniqueOpt V c v) :
    IsLeast {r | ∃ w ∈ V, w ≠ v ∧ r = (⟪c, w⟫ - ⟪c, v⟫) / hamming w v}
      (rinf V c) := by
  classical
  obtain ⟨w, hw, hne, he⟩ := rinf_exists_attaining hv
  refine ⟨⟨w, hw, hne, ?_⟩, ?_⟩
  · exact (eq_div_iff (hamming_pos hv.1.1 hw hne).ne').2 he
  · rintro r ⟨w, hw, hne, rfl⟩
    exact (le_div_iff₀ (hamming_pos hv.1.1 hw hne)).2 (rinf_eq_min hv w hw hne)

omit [DecidableEq ι] in
/--
Paper: (2.3).
The adjacent-vertex minimum in (2.3), including attainment.
The edge-cone interface is proved locally in `EdgeCone.lean`. -/
theorem rinf_isLeast_adjacent_ratios (hEC : EdgeCone V) {c v : E ι}
    (hv : IsUniqueOpt V c v) :
    IsLeast {r | ∃ w, Adjacent V v w ∧ r = (⟪c, w⟫ - ⟪c, v⟫) / hamming w v}
      (rinf V c) := by
  obtain ⟨w, hw, he⟩ := rinf_attained_adjacent hEC hv
  refine ⟨⟨w, hw, ?_⟩, ?_⟩
  · exact (eq_div_iff (hamming_pos hv.1.1 hw.2.1 hw.2.2.1.symm).ne').2 he
  · rintro r ⟨w, hw, rfl⟩
    exact (rinf_isLeast_ratios hv).2 ⟨w, hw.2.1, hw.2.2.1.symm, rfl⟩

omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
Lemma 2.1, `p = ∞`: `dist_∞(c)` is the largest `α` with
`⟪c, x - v⋆⟫ ≥ α ‖x - v⋆‖₁` for every `x ∈ P` (weak sharp minimum). -/
theorem rinf_isGreatest_weakSharp {c v : E ι} (hv : IsUniqueOpt V c v) :
    IsGreatest {α : ℝ | ∀ x ∈ convexHull ℝ (V : Set (E ι)), α * l1 (x - v) ≤ ⟪c, x - v⟫}
      (rinf V c) := by
  classical
  have hvV := hv.1.1
  refine ⟨fun x hx => ?_, fun α hα => ?_⟩
  · set ℓ := c - (2 * rinf V c) • (center V - v)
    have hsub : (V : Set (E ι)) ⊆ {y | ⟪ℓ, v⟫ ≤ innerₛₗ ℝ ℓ y} := by
      intro y hy
      have hy' : y ∈ V := hy
      simp only [Set.mem_ofPred_eq, innerₛₗ_apply_apply]
      rw [← sub_nonneg, ← inner_sub_right, inner_sub_left, real_inner_smul_left,
        inner_center_sub hvV hy', inner_sub_right]
      by_cases hne : y = v
      · rw [hne]
        simp [hamming, l1]
      · have := rinf_eq_min hv y hy' hne
        rw [hamming_comm] at this
        linarith
    have hconv := convex_halfSpace_ge (innerₛₗ ℝ ℓ).isLinear ⟪ℓ, v⟫
    have h1 := convexHull_min hsub hconv hx
    simp only [Set.mem_ofPred_eq, innerₛₗ_apply_apply] at h1
    rw [← sub_nonneg, ← inner_sub_right, inner_sub_left, real_inner_smul_left] at h1
    rw [l1_sub_eq_two_inner hx hvV]
    linarith
  · obtain ⟨x0, hx0, hne0, h0⟩ := rinf_exists_attaining hv
    have h1 := hα x0 (subset_convexHull ℝ _ (Finset.mem_coe.2 hx0))
    change α * hamming x0 v ≤ ⟪c, x0 - v⟫ at h1
    rw [inner_sub_right, ← h0] at h1
    exact le_of_mul_le_mul_right h1 (hamming_pos hvV hx0 hne0)

omit [DecidableEq ι] in
/--
Paper: Section 1.
Section 1: at `p = 1`, the distance is the optimality gap, `dist_1(c) = Δ(c)`. -/
theorem distP_one_eq_gap (c : E ι) : distP V 1 c = gap V c := by
  classical
  by_cases hc : c ∈ nonUnique V
  · rw [distP_eq_zero_of_mem le_rfl hc, gap_eq_zero_of_mem hc]
  · have hv := isUniqueOpt_of_isOpt_not_mem (vstar_isOpt V c) hc
    rw [distP_eq_minRatio le_rfl hv, minRatio_eq, gap, dite_eq_left (erase_nonempty V _)]
    simp only [dualExp_one, Real.rpow_zero, div_one]

omit [DecidableEq ι] in
/--
Paper: Section 1.
Section 1: the optimal value is differentiable at `c` exactly when the optimal vertex is
unique, so `dist_p(c)` is the distance to the non-differentiability set. -/
theorem optValue_differentiableAt_iff (c : E ι) :
    DifferentiableAt ℝ (optValue V) c ↔ c ∉ nonUnique V := by
  classical
  have hval : ∀ c' v, IsOpt V c' v → optValue V c' = ⟪c', v⟫ := fun c' v hv => by
    unfold optValue
    rw [dite_eq_left (nonempty V)]
    exact le_antisymm (Finset.inf'_le _ hv.1) (Finset.le_inf' _ _ hv.2)
  have hle : ∀ c' v, v ∈ V → optValue V c' ≤ ⟪c', v⟫ := fun c' v hv => by
    unfold optValue
    rw [dite_eq_left (nonempty V)]
    exact Finset.inf'_le _ hv
  constructor
  · rintro hd ⟨a, b, hab, ha, hb⟩
    have key : ∀ u, IsOpt V c u → fderiv ℝ (optValue V) c = innerSL ℝ u := by
      intro u hu
      have hmax : IsLocalMax (fun x => optValue V x - innerSL ℝ u x) c := by
        refine Filter.Eventually.of_forall fun x => ?_
        simp only [innerSL_apply_apply]
        have e1 := real_inner_comm u x
        have e2 := real_inner_comm u c
        have := hle x u hu.1
        have := hval c u hu
        linarith
      have h0 := hmax.fderiv_eq_zero
      have hD := (hd.hasFDerivAt.sub (innerSL ℝ u).hasFDerivAt).fderiv
      exact sub_eq_zero.1 (hD.symm.trans h0)
    have hab' := (key a ha).symm.trans (key b hb)
    apply hab
    have h2 := congrArg (fun L => L (a - b)) hab'
    simp only [innerSL_apply_apply] at h2
    have : ⟪a - b, a - b⟫ = 0 := by rw [inner_sub_left, h2, sub_self]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
  · intro hc
    have hv := isUniqueOpt_of_isOpt_not_mem (vstar_isOpt V c) hc
    set v := vstar V c
    let U : Set (E ι) := ⋂ w ∈ V.erase v, {c' | 0 < ⟪c', w - v⟫}
    have hU : IsOpen U := isOpen_biInter_finset fun w _ =>
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have hcU : c ∈ U := Set.mem_iInter₂.2 fun w hw => by
      have := excess_pos hv (Finset.mem_erase.1 hw).2 (Finset.mem_erase.1 hw).1
      change 0 < ⟪c, w - v⟫
      rw [inner_sub_right]
      exact this
    have heq : optValue V =ᶠ[nhds c] (innerSL ℝ v) := by
      filter_upwards [hU.mem_nhds hcU] with x hx
      rw [innerSL_apply_apply, hval x v ?_]
      · exact real_inner_comm _ _
      · exact (isUniqueOpt_of_forall_pos hv.1.1 fun w hw hne =>
          Set.mem_iInter₂.1 hx w (Finset.mem_erase.2 ⟨hne, hw⟩)).1
    exact (innerSL ℝ v).differentiableAt.congr_of_eventuallyEq heq

omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
`dist_∞` is positive exactly off `Σ`. -/
theorem rinf_pos_iff (c : E ι) : 0 < rinf V c ↔ c ∉ nonUnique V := by
  classical
  constructor
  · intro h hc
    have : distP V ∞ c = 0 := distP_eq_zero_of_mem le_top hc
    exact h.ne' this
  · intro hc
    have hv := isUniqueOpt_of_isOpt_not_mem (vstar_isOpt V c) hc
    change 0 < distP V ∞ c
    rw [distP_eq_minRatio le_top hv]
    exact minRatio_pos hv

/-! ### (2.5) -/

omit [DecidableEq ι] in
lemma rinf_eq_zero_of_mem {c : E ι} (hc : c ∈ nonUnique V) : rinf V c = 0 := by
  classical
  exact distP_eq_zero_of_mem le_top hc

omit [DecidableEq ι] in
lemma rinf_nonneg (c : E ι) : 0 ≤ rinf V c := by
  classical
  exact distP_nonneg _ _

omit [DecidableEq ι] in
lemma gap_le_excess {c w : E ι} (hw : w ∈ V) (hne : w ≠ vstar V c) :
    gap V c ≤ ⟪c, w⟫ - ⟪c, vstar V c⟫ := by
  classical
  unfold gap
  rw [dite_eq_left (erase_nonempty V _)]
  exact Finset.inf'_le _ (Finset.mem_erase.2 ⟨hne, hw⟩)

omit [DecidableEq ι] in
/--
Paper: (2.5).
Lower bound in (2.5): `h̲ dist_∞(c) ≤ Δ(c)`. -/
theorem hmin_mul_rinf_le_gap (c : E ι) : hmin V * rinf V c ≤ gap V c := by
  classical
  by_cases hc : c ∈ nonUnique V
  · rw [gap_eq_zero_of_mem hc, rinf_eq_zero_of_mem hc, mul_zero]
  · have hv := isUniqueOpt_of_isOpt_not_mem (vstar_isOpt V c) hc
    have hr := rinf_nonneg (V := V) c
    unfold gap
    rw [dite_eq_left (erase_nonempty V _)]
    refine Finset.le_inf' _ _ fun w hw => ?_
    obtain ⟨hne, hw⟩ := Finset.mem_erase.1 hw
    have h1 := rinf_eq_min hv w hw hne
    have hmem : (w, vstar V c) ∈ V.offDiag := Finset.mem_offDiag.2 ⟨hw, hv.1.1, hne⟩
    have h2 : hmin V ≤ hamming w (vstar V c) := by
      unfold hmin
      rw [dite_eq_left ⟨_, hmem⟩]
      exact Finset.inf'_le (fun p : E ι × E ι => hamming p.1 p.2) hmem
    calc hmin V * rinf V c ≤ hamming w (vstar V c) * rinf V c :=
          mul_le_mul_of_nonneg_right h2 hr
      _ = rinf V c * hamming w (vstar V c) := mul_comm _ _
      _ ≤ _ := h1

omit [DecidableEq ι] in
/--
Paper: (2.5).
Upper bound in (2.5): `Δ(c) ≤ h̄ dist_∞(c)` (uses the
edge-cone property through `rinf_attained_adjacent`). -/
theorem gap_le_hedge_mul_rinf (hEC : EdgeCone V) (c : E ι) :
    gap V c ≤ hedge V * rinf V c := by
  by_cases hc : c ∈ nonUnique V
  · rw [gap_eq_zero_of_mem hc, rinf_eq_zero_of_mem hc, mul_zero]
  · have hv := isUniqueOpt_of_isOpt_not_mem (vstar_isOpt V c) hc
    have hr := rinf_nonneg (V := V) c
    obtain ⟨w, hadj, h⟩ := rinf_attained_adjacent hEC hv
    have hg := gap_le_excess (c := c) hadj.2.1 (Ne.symm hadj.2.2.1)
    have hh : hamming w (vstar V c) ≤ hedge V := by
      unfold hedge
      apply le_csSup
      · have hfin : {p : E ι × E ι | Adjacent V p.1 p.2}.Finite :=
          (V ×ˢ V).finite_toSet.subset fun p hp =>
            Finset.mem_coe.2 (Finset.mem_product.2 ⟨hp.1, hp.2.1⟩)
        exact (hfin.image _).bddAbove
      · exact ⟨(vstar V c, w), hadj, hamming_comm _ _⟩
    calc gap V c ≤ _ := hg
      _ = rinf V c * hamming w (vstar V c) := h.symm
      _ ≤ rinf V c * hedge V := mul_le_mul_of_nonneg_left hh hr
      _ = hedge V * rinf V c := mul_comm _ _

omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
The weaker bound with the largest Hamming distance, which needs no polytope theory. -/
theorem gap_le_hmax_mul_rinf (c : E ι) : gap V c ≤ hmax V * rinf V c := by
  classical
  by_cases hc : c ∈ nonUnique V
  · rw [gap_eq_zero_of_mem hc, rinf_eq_zero_of_mem hc, mul_zero]
  · have hv := isUniqueOpt_of_isOpt_not_mem (vstar_isOpt V c) hc
    have hr := rinf_nonneg (V := V) c
    obtain ⟨w, hw, hne, h⟩ := rinf_exists_attaining hv
    have hg := gap_le_excess (c := c) hw hne
    have hmem : (w, vstar V c) ∈ V.offDiag := Finset.mem_offDiag.2 ⟨hw, hv.1.1, hne⟩
    have hh : hamming w (vstar V c) ≤ hmax V := by
      unfold hmax
      rw [dite_eq_left ⟨_, hmem⟩]
      exact Finset.le_sup' (fun p : E ι × E ι => hamming p.1 p.2) hmem
    calc gap V c ≤ _ := hg
      _ = rinf V c * hamming w (vstar V c) := h.symm
      _ ≤ rinf V c * hmax V := mul_le_mul_of_nonneg_left hh hr
      _ = hmax V * rinf V c := mul_comm _ _

omit [DecidableEq ι] in
/--
Paper: Lemma 2.1.
`dist_∞` is `1`-Lipschitz for the sup norm, hence continuous. -/
theorem continuous_rinf : Continuous (rinf V) := by
  classical
  have hne : (nonUnique V).Nonempty := by
    obtain ⟨v, hv⟩ := nonempty V
    obtain ⟨w, hw, hne⟩ := exists_ne V v
    exact ⟨0, w, v, hne, ⟨hw, fun x _ => by simp⟩, ⟨hv, fun x _ => by simp⟩⟩
  obtain ⟨s, hs⟩ := hne
  refine (LipschitzWith.of_le_add fun c c' => ?_).continuous
  change distTo ∞ (nonUnique V) c ≤ distTo ∞ (nonUnique V) c' + dist c c'
  rw [← sub_le_iff_le_add]
  change _ ≤ sInf (pnorm ∞ '' {e | c' + e ∈ nonUnique V})
  apply le_csInf
  · exact ⟨_, s - c', by simpa using hs, rfl⟩
  · rintro _ ⟨e, he, rfl⟩
    rw [sub_le_iff_le_add]
    have hmem : c + (e + (c' - c)) ∈ nonUnique V := by
      have : c + (e + (c' - c)) = c' + e := by abel
      rw [this]
      exact he
    have h1 := distTo_le (p := ∞) hmem
    rw [pnorm_top] at h1
    rw [pnorm_top, dist_eq_norm, ← norm_neg, neg_sub]
    have h2 := linf_add_le e (c' - c)
    have h3 := linf_le_norm (c' - c)
    linarith

end StabilityRadius
