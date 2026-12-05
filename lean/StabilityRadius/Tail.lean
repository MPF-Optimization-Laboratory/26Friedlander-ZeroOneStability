import StabilityRadius.GaussianShift

/-!
# Uniform Gaussian radius tails

Proves `integral_Y_le_B`, `width_tail` and `probably_exact`, supporting (3.6),
(3.8) and Theorem 3.1. Also proves random-base and covariance
extensions for Corollary 3.3, and radius invariance at neutral bases.
No external analytic hypothesis is used. The ratio estimate `base_comparison`
is a support estimate for Corollary 4.2, not its (4.5).
-/
open scoped RealInnerProductSpace ENNReal
open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace StabilityRadius

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Finset (E ι))

/--
Paper: Theorem 3.1.
The radius tail `ℙ[dist_∞(c̄ + σ g) ≥ r]`. -/
def tailProb (cbar : E ι) (σ r : ℝ) : ℝ := (gauss ι).real {g | r ≤ rinf V (cbar + σ • g)}

variable [IsZeroOne V]

/-! ### Helpers -/

/--
Paper: Theorem 3.1.
Jensen's inequality for `exp`, via the tangent line: if `exp ∘ f ≤ h` pointwise, then
`exp (𝔼 f) ≤ 𝔼 h`. -/
lemma exp_integral_le_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f h : α → ℝ} (hf : Integrable f μ) (hh : Integrable h μ)
    (hle : ∀ x, Real.exp (f x) ≤ h x) :
    Real.exp (∫ x, f x ∂μ) ≤ ∫ x, h x ∂μ := by
  set a := ∫ x, f x ∂μ with ha
  have key : ∀ x, Real.exp a * (f x - a + 1) ≤ h x := by
    intro x
    have h1 := Real.add_one_le_exp (f x - a)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
    have e : Real.exp a * Real.exp (f x - a) = Real.exp (f x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e] at h2
    exact h2.trans (hle x)
  have hfa : Integrable (fun x => f x - a) μ := hf.sub (integrable_const a)
  have hint : Integrable (fun x => Real.exp a * (f x - a + 1)) μ :=
    (hfa.add (integrable_const 1)).const_mul _
  have e : ∫ x, (f x - a + 1) ∂μ = 1 := by
    rw [integral_add hfa (integrable_const 1), integral_sub hf (integrable_const a)]
    simp [ha]
  have := integral_mono hint hh key
  rwa [integral_const_mul, e, mul_one] at this

lemma sup'_const_add {β : Type*} {s : Finset β} (H : s.Nonempty) (c : ℝ) (f : β → ℝ) :
    s.sup' H (fun v => c + f v) = c + s.sup' H f := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun v hv => by linarith [Finset.le_sup' f hv]
  · obtain ⟨v, hv, h⟩ := Finset.exists_mem_eq_sup' H f
    rw [h]
    exact Finset.le_sup' (fun v => c + f v) hv

omit [DecidableEq ι] [Fintype ι] in
lemma one_lt_card : (1 : ℝ) < V.card := by
  classical
  have := (IsZeroOne.two_le_card (V := V))
  exact_mod_cast (by omega : 1 < V.card)

omit [DecidableEq ι] [Fintype ι] in
lemma log_card_pos : 0 < Real.log V.card := by
  classical
  exact Real.log_pos (one_lt_card V)

omit [DecidableEq ι] in
lemma norm_center_sub {v : E ι} (hv : v ∈ V) : ‖center V - v‖ = rho V := by
  classical
  rw [rho, ← norm_sub_center_sq hv, norm_sub_rev, Real.sqrt_sq (norm_nonneg _)]

omit [DecidableEq ι] in
lemma Y_eq (g : E ι) : Y V g = V.sup' (nonempty V) (fun v => ⟪g, center V - v⟫) := by
  classical
  simp [Y, nonempty V]

omit [DecidableEq ι] in
lemma inner_le_Y (g : E ι) {v : E ι} (hv : v ∈ V) : ⟪g, center V - v⟫ ≤ Y V g := by
  classical
  rw [Y_eq]; exact Finset.le_sup' (fun v => ⟪g, center V - v⟫) hv

omit [DecidableEq ι] in
/--
Paper: Corollary 4.1.
`Y_V` is `ρ`-Lipschitz (used in Corollary 4.1(ii)). -/
theorem lipschitzWith_Y : LipschitzWith ⟨rho V, (rho_pos V).le⟩ (Y V) := by
  classical
  refine LipschitzWith.of_le_add_mul _ fun x y => ?_
  rw [Y_eq V x]
  refine Finset.sup'_le _ _ fun v hv => ?_
  have h1 := inner_le_Y V y hv
  have h2 : ⟪x - y, center V - v⟫ ≤ ‖x - y‖ * ‖center V - v‖ := real_inner_le_norm _ _
  rw [norm_center_sub V hv, ← dist_eq_norm] at h2
  have e : ⟪x, center V - v⟫ = ⟪y, center V - v⟫ + ⟪x - y, center V - v⟫ := by
    rw [inner_sub_left]; ring
  change _ ≤ Y V y + rho V * dist x y
  rw [e]
  linarith [mul_comm (dist x y) (rho V)]

omit [DecidableEq ι] in
lemma continuous_Y : Continuous (Y V) := by
  classical
  exact (lipschitzWith_Y V).continuous

/-! ### (3.6): the Gaussian maximal inequality -/

omit [DecidableEq ι] in
theorem integrable_Y : Integrable (Y V) (gauss ι) := by
  classical
  refine Integrable.mono' (g := fun g => ∑ v ∈ V, |⟪g, center V - v⟫|)
    (integrable_finsetSum _ fun v _ => (integrable_inner (center V - v)).abs)
    (continuous_Y V).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨v₀, hv₀⟩ := nonempty V
  have hsum : ∀ v ∈ V, |⟪g, center V - v⟫| ≤ ∑ v ∈ V, |⟪g, center V - v⟫| := fun v hv =>
    Finset.single_le_sum (f := fun v => |⟪g, center V - v⟫|) (fun _ _ => abs_nonneg _) hv
  constructor
  · have h1 := inner_le_Y V g hv₀
    have h2 := hsum v₀ hv₀
    have h3 := neg_abs_le ⟪g, center V - v₀⟫
    linarith
  · rw [Y_eq]
    exact Finset.sup'_le _ _ fun v hv => (le_abs_self _).trans (hsum v hv)

omit [DecidableEq ι] in
/--
Paper: (3.6).
(3.6): `𝔼 max_v H_v = 𝔼 Y_V ≤ ρ √(2 log |V|) = B_V`. -/
theorem integral_Y_le_B : ∫ g, Y V g ∂gauss ι ≤ B V := by
  classical
  set s := Real.sqrt (2 * Real.log V.card) with hs
  have hlog := log_card_pos V
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = 2 * Real.log V.card := Real.sq_sqrt (by linarith)
  have hρ := rho_pos V
  set lam := s / rho V with hlam
  have hlam_pos : 0 < lam := div_pos hs_pos hρ
  have hbound : ∀ g, Real.exp (lam * Y V g) ≤ ∑ v ∈ V, Real.exp ⟪g, lam • (center V - v)⟫ := by
    intro g
    obtain ⟨v, hv, hY⟩ := Finset.exists_mem_eq_sup' (nonempty V) (fun v => ⟪g, center V - v⟫)
    have e : Real.exp (lam * Y V g) = Real.exp ⟪g, lam • (center V - v)⟫ := by
      rw [Y_eq, hY, inner_smul_right]
    rw [e]
    exact Finset.single_le_sum (f := fun v => Real.exp ⟪g, lam • (center V - v)⟫)
      (fun _ _ => (Real.exp_pos _).le) hv
  have hsumint : Integrable (fun g => ∑ v ∈ V, Real.exp ⟪g, lam • (center V - v)⟫) (gauss ι) :=
    integrable_finsetSum _ fun v _ => integrable_exp_inner _
  have hexpint : Integrable (fun g => Real.exp (lam * Y V g)) (gauss ι) := by
    refine Integrable.mono' hsumint
      (Real.continuous_exp.comp (continuous_const.mul (continuous_Y V))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hbound g
  have hJ := exp_integral_le_of_le ((integrable_Y V).const_mul lam) hexpint (fun g => le_rfl)
  rw [integral_const_mul] at hJ
  have hsum : ∫ g, ∑ v ∈ V, Real.exp ⟪g, lam • (center V - v)⟫ ∂gauss ι =
      V.card * Real.exp ((lam * rho V) ^ 2 / 2) := by
    rw [integral_finsetSum _ fun v _ => integrable_exp_inner _]
    rw [Finset.sum_congr rfl fun v hv => by
      rw [integral_exp_inner, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos,
        norm_center_sub V hv]]
    rw [Finset.sum_const, nsmul_eq_mul]
  have h2 := integral_mono hexpint hsumint hbound
  rw [hsum] at h2
  have h3 : Real.exp (lam * ∫ g, Y V g ∂gauss ι) ≤
      Real.exp (Real.log V.card + (lam * rho V) ^ 2 / 2) := by
    rw [Real.exp_add, Real.exp_log (by linarith [one_lt_card V])]
    exact hJ.trans h2
  rw [Real.exp_le_exp] at h3
  have hlr : lam * rho V = s := by rw [hlam]; field_simp
  rw [hlr] at h3
  have hB : B V = rho V * s := rfl
  rw [hB]
  by_contra hcon
  push Not at hcon
  have h4 := mul_lt_mul_of_pos_left hcon hlam_pos
  have h5 : lam * (rho V * s) = s ^ 2 := by rw [← mul_assoc, hlr]; ring
  linarith

omit [DecidableEq ι] in
/--
Paper: Theorem 3.1.
`𝔼 Y_V` is the Gaussian width `𝔼 max_v ⟪g, v⟫`. -/
theorem integral_Y_eq_width :
    ∫ g, Y V g ∂gauss ι = ∫ g, V.sup' (nonempty V) (fun v => ⟪g, v⟫) ∂gauss ι := by
  classical
  set W : E ι → ℝ := fun g => V.sup' (nonempty V) (fun v => ⟪g, v⟫) with hW
  have hY : ∀ g, Y V g = ⟪g, center V⟫ + W (-g) := by
    intro g
    rw [Y_eq, hW]
    simp only
    rw [← sup'_const_add]
    congr 1
    funext v
    rw [inner_sub_right, inner_neg_left]
    ring
  have hWi : Integrable (fun g => W (-g)) (gauss ι) :=
    ((integrable_Y V).sub (integrable_inner (center V))).congr
      (Filter.Eventually.of_forall fun g => by
        change Y V g - ⟪g, center V⟫ = W (-g)
        rw [hY g]; ring)
  have hneg : MeasurePreserving (MeasurableEquiv.neg (E ι)) (gauss ι) (gauss ι) := by
    refine ⟨measurable_neg, ?_⟩
    have := stdGaussian_map (E := E ι) (LinearIsometryEquiv.neg ℝ (E := E ι))
    convert this using 2
    funext x
    rfl
  calc ∫ g, Y V g ∂gauss ι = ∫ g, (⟪g, center V⟫ + W (-g)) ∂gauss ι := by simp only [hY]
    _ = ∫ g, W (-g) ∂gauss ι := by
        rw [integral_add (integrable_inner _) hWi, integral_inner, zero_add]
    _ = ∫ g, W g ∂gauss ι := hneg.integral_comp' (f := MeasurableEquiv.neg (E ι)) W

omit [DecidableEq ι] in
theorem integral_Y_pos : 0 < ∫ g, Y V g ∂gauss ι := by
  classical
  obtain ⟨v₀, hv₀⟩ := nonempty V
  obtain ⟨w, hw, hne⟩ := exists_ne V v₀
  have hfi : Integrable (fun g => Y V g - ⟪g, center V - v₀⟫) (gauss ι) :=
    (integrable_Y V).sub (integrable_inner _)
  have hf0 : 0 ≤ fun g => Y V g - ⟪g, center V - v₀⟫ := fun g =>
    sub_nonneg.2 (inner_le_Y V g hv₀)
  have hint : ∫ g, (Y V g - ⟪g, center V - v₀⟫) ∂gauss ι = ∫ g, Y V g ∂gauss ι := by
    rw [integral_sub (integrable_Y V) (integrable_inner _), integral_inner, sub_zero]
  rw [← hint, integral_pos_iff_support_of_nonneg hf0 hfi]
  have hU : IsOpen {g : E ι | 0 < ⟪g, v₀ - w⟫} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hUne : ({g : E ι | 0 < ⟪g, v₀ - w⟫}).Nonempty :=
    ⟨v₀ - w, real_inner_self_pos.2 (sub_ne_zero.2 (Ne.symm hne))⟩
  refine lt_of_lt_of_le (gauss_isOpen_pos hU hUne) (measure_mono fun g hg => ?_)
  have hg' : 0 < ⟪g, v₀ - w⟫ := hg
  have h1 := inner_le_Y V g hw
  have e : ⟪g, center V - w⟫ - ⟪g, center V - v₀⟫ = ⟪g, v₀ - w⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [Function.mem_support]
  exact ne_of_gt (by linarith)

omit [DecidableEq ι] in
theorem B_sq : B V ^ 2 = 2 * rho2 V * Real.log V.card := by
  classical
  have hlog := log_card_pos V
  rw [B, mul_pow, rho_sq, Real.sq_sqrt (by linarith)]
  ring

omit [DecidableEq ι] in
theorem B_pos : 0 < B V := by
  classical
  exact mul_pos (rho_pos V) (Real.sqrt_pos.2 (by linarith [log_card_pos V]))

/-! ### Theorem 3.1 -/

omit [DecidableEq ι] in
/--
Paper: (3.8).
(3.8): `ℙ[dist_∞(c) ≥ σt] ≥ exp(-2t 𝔼 Y_V - 2ρ²t²)`. -/
theorem width_tail (cbar : E ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Real.exp (-2 * t * (∫ g, Y V g ∂gauss ι) - 2 * rho2 V * t ^ 2) ≤
      (gauss ι).real {g | σ * t ≤ rinf V (cbar + σ • g)} := by
  classical
  have hu : 0 ≤ σ * t := (mul_pos hσ ht).le
  have hmi := margin_identity V cbar hσ hu
  have e1 : 2 * (σ * t) / σ = 2 * t := by field_simp
  have e2 : -2 * rho2 V * (σ * t) ^ 2 / σ ^ 2 = -2 * rho2 V * t ^ 2 := by field_simp
  simp only [e1, e2] at hmi
  rw [hmi]
  have hF := integrable_margin_integrand V cbar hσ (σ * t)
  simp only [e1] at hF
  have hJ := exp_integral_le_of_le ((integrable_Y V).const_mul (-2 * t)) hF (fun g => by
    apply Real.exp_le_exp.2
    have h1 := inner_le_Y V g (vstar_mem V (cbar + σ • g))
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * t)
    linarith)
  rw [integral_const_mul] at hJ
  have e3 : Real.exp (-2 * t * (∫ g, Y V g ∂gauss ι) - 2 * rho2 V * t ^ 2) =
      Real.exp (-2 * rho2 V * t ^ 2) * Real.exp (-2 * t * ∫ g, Y V g ∂gauss ι) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e3]
  exact mul_le_mul_of_nonneg_left hJ (Real.exp_pos _).le

omit [DecidableEq ι] in
/--
Paper: Theorem 3.1.
**Theorem 3.1**, probability bound (3.1): for every `c̄`, `σ > 0`, `t > 0`,
`ℙ[dist_∞(c̄ + σ g) ≥ σt] ≥ exp(-2tρ√(2 log |V|) - 2ρ²t²)`. -/
theorem probably_exact (cbar : E ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Real.exp (-2 * t * (rho V * Real.sqrt (2 * Real.log V.card)) - 2 * rho2 V * t ^ 2) ≤
      (gauss ι).real {g | σ * t ≤ rinf V (cbar + σ • g)} := by
  classical
  refine le_trans ?_ (width_tail V cbar hσ ht)
  apply Real.exp_le_exp.2
  have h1 := mul_le_mul_of_nonneg_left (integral_Y_le_B V) ht.le
  have hB : B V = rho V * Real.sqrt (2 * Real.log V.card) := rfl
  rw [hB] at h1
  linarith

omit [DecidableEq ι] in
/--
Paper: Theorem 3.1.
The radius tail is positive. -/
theorem tailProb_pos (cbar : E ι) {σ : ℝ} (hσ : 0 < σ) (r : ℝ) : 0 < tailProb V cbar σ r := by
  classical
  have key : ∀ t, 0 < t → 0 < tailProb V cbar σ (σ * t) := fun t ht =>
    lt_of_lt_of_le (Real.exp_pos _) (probably_exact V cbar hσ ht)
  rcases lt_or_ge 0 r with hr | hr
  · have := key (r / σ) (div_pos hr hσ)
    have e : σ * (r / σ) = r := by field_simp
    rwa [e] at this
  · refine lt_of_lt_of_le (key 1 one_pos) ?_
    unfold tailProb
    refine measureReal_mono fun g hg => ?_
    simp only [Set.mem_ofPred_eq] at hg ⊢
    linarith

/-! ### (4.5) -/

omit [DecidableEq ι] in
/--
Paper: (4.5).
Ratio comparison used to transfer the centered radius tail to an arbitrary
base cost in the proof of (4.5). -/
theorem base_comparison (cbar : E ι) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) :
    1 ≤ tailProb V cbar σ r / tailProb V 0 σ r ∧
      tailProb V cbar σ r / tailProb V 0 σ r ≤ Real.exp (2 * r * costRange V cbar / σ ^ 2) := by
  classical
  unfold tailProb
  rw [margin_identity V cbar hσ hr, margin_identity V 0 hσ hr]
  have hI1 := integrable_margin_integrand V cbar hσ r
  have hI0 := integrable_margin_integrand V 0 hσ r
  have hk0 : 0 ≤ 2 * r / σ := by positivity
  have hpt : ∀ g : E ι, ⟪g, vstar V (0 + σ • g)⟫ ≤ ⟪g, vstar V (cbar + σ • g)⟫ ∧
      ⟪g, vstar V (cbar + σ • g)⟫ - ⟪g, vstar V (0 + σ • g)⟫ ≤ costRange V cbar / σ := by
    intro g
    have ha := vstar_isOpt V (cbar + σ • g)
    have hb := vstar_isOpt V (0 + σ • g)
    have h1 := hb.2 _ ha.1
    have h2 := ha.2 _ hb.1
    have hA : ⟪cbar, vstar V (0 + σ • g)⟫ - ⟪cbar, vstar V (cbar + σ • g)⟫ ≤
        costRange V cbar := by
      unfold costRange
      rw [dite_eq_left_of_eq_true (eq_true (nonempty V))]
      have := Finset.le_sup' (fun v => ⟪cbar, v⟫) hb.1
      have := Finset.inf'_le (fun v => ⟪cbar, v⟫) ha.1
      linarith
    generalize vstar V (cbar + σ • g) = a at *
    generalize vstar V (0 + σ • g) = b at *
    simp only [zero_add, inner_add_left, real_inner_smul_left] at h1 h2
    refine ⟨le_of_mul_le_mul_left h1 hσ, ?_⟩
    rw [le_div_iff₀ hσ]
    linarith
  have hle01 : ∀ g : E ι,
      Real.exp (-(2 * r / σ) * ⟪g, center V - vstar V (0 + σ • g)⟫) ≤
        Real.exp (-(2 * r / σ) * ⟪g, center V - vstar V (cbar + σ • g)⟫) := by
    intro g
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left (hpt g).1 hk0
    rw [inner_sub_right, inner_sub_right]
    linarith
  have hle10 : ∀ g : E ι,
      Real.exp (-(2 * r / σ) * ⟪g, center V - vstar V (cbar + σ • g)⟫) ≤
        Real.exp (2 * r * costRange V cbar / σ ^ 2) *
          Real.exp (-(2 * r / σ) * ⟪g, center V - vstar V (0 + σ • g)⟫) := by
    intro g
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left (hpt g).2 hk0
    have e : 2 * r / σ * (costRange V cbar / σ) = 2 * r * costRange V cbar / σ ^ 2 := by ring
    rw [inner_sub_right, inner_sub_right]
    linarith
  have hI01 := integral_mono hI0 hI1 hle01
  have hI10 := integral_mono hI1 (hI0.const_mul _) hle10
  rw [integral_const_mul] at hI10
  have hI0pos : 0 < ∫ g, Real.exp (-(2 * r / σ) * ⟪g, center V - vstar V (0 + σ • g)⟫)
      ∂gauss ι := by
    rw [integral_pos_iff_support_of_nonneg (fun g => (Real.exp_pos _).le) hI0]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Set.univ)
      fun g _ => Function.mem_support.2 (Real.exp_pos _).ne')
    simp
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']
  exact ⟨(one_le_div hI0pos).2 hI01, (div_le_iff₀ hI0pos).2 hI10⟩

omit [DecidableEq ι] in
/--
Paper: Theorem 3.1.
`A_V(c̄) = 0` iff `c̄` is neutral. -/
theorem costRange_eq_zero_iff (cbar : E ι) : costRange V cbar = 0 ↔ cbar ∈ (L V)ᗮ := by
  classical
  rw [mem_orth_iff_equal_vertex_costs (V := V)]
  unfold costRange
  rw [dite_eq_left_of_eq_true (eq_true (nonempty V))]
  constructor
  · intro h v hv w hw
    have h1 := Finset.le_sup' (fun v => ⟪cbar, v⟫) hv
    have h2 := Finset.inf'_le (fun v => ⟪cbar, v⟫) hv
    have h3 := Finset.le_sup' (fun v => ⟪cbar, v⟫) hw
    have h4 := Finset.inf'_le (fun v => ⟪cbar, v⟫) hw
    linarith
  · intro h
    obtain ⟨v₀, hv₀⟩ := nonempty V
    have hs : V.sup' (nonempty V) (fun v => ⟪cbar, v⟫) ≤ ⟪cbar, v₀⟫ :=
      Finset.sup'_le _ _ fun w hw => (h w hw v₀ hv₀).le
    have hi : ⟪cbar, v₀⟫ ≤ V.inf' (nonempty V) (fun v => ⟪cbar, v⟫) :=
      Finset.le_inf' _ _ fun w hw => (h v₀ hv₀ w hw).le
    have h1 := Finset.le_sup' (fun v => ⟪cbar, v⟫) hv₀
    have h2 := Finset.inf'_le (fun v => ⟪cbar, v⟫) hv₀
    linarith

omit [DecidableEq ι] in
/--
Paper: Theorem 3.1.
Neutral base costs give the same radius tail as the zero base cost. -/
theorem tailProb_neutral {cbar : E ι} (hc : cbar ∈ (L V)ᗮ) (σ r : ℝ) :
    tailProb V cbar σ r = tailProb V 0 σ r := by
  classical
  unfold tailProb
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, zero_add, rinf_add_orth hc]

/-! ### Corollary 3.3 -/

omit [DecidableEq ι] in
/--
Paper: Corollary 3.3.
Corollary 3.3, random base cost independent of `g`: if `c̄ ∼ ν`, then the bound of
Theorem 3.1 holds for `ℙ[dist_∞(c̄ + σ g) ≥ σt]` under `ν ⊗ γ`. -/
theorem random_base (ν : Measure (E ι)) [IsProbabilityMeasure ν] {σ t : ℝ} (hσ : 0 < σ)
    (ht : 0 < t) :
    Real.exp (-2 * t * B V - 2 * rho2 V * t ^ 2) ≤
      (ν.prod (gauss ι)).real {p | σ * t ≤ rinf V (p.1 + σ • p.2)} := by
  classical
  have hcont : Continuous (fun p : E ι × E ι => p.1 + σ • p.2) := by fun_prop
  have hS : MeasurableSet {p : E ι × E ι | σ * t ≤ rinf V (p.1 + σ • p.2)} :=
    (IsClosed.preimage hcont (isClosed_rinf_superlevel (V := V) (σ * t))).measurableSet
  have hslice : ∀ b : E ι, ENNReal.ofReal (Real.exp (-2 * t * B V - 2 * rho2 V * t ^ 2)) ≤
      gauss ι (Prod.mk b ⁻¹' {p : E ι × E ι | σ * t ≤ rinf V (p.1 + σ • p.2)}) := by
    intro b
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 (probably_exact V b hσ ht)
  have key : ENNReal.ofReal (Real.exp (-2 * t * B V - 2 * rho2 V * t ^ 2)) ≤
      (ν.prod (gauss ι)) {p : E ι × E ι | σ * t ≤ rinf V (p.1 + σ • p.2)} := by
    rw [Measure.prod_apply hS]
    calc ENNReal.ofReal (Real.exp (-2 * t * B V - 2 * rho2 V * t ^ 2))
        = ∫⁻ _, ENNReal.ofReal (Real.exp (-2 * t * B V - 2 * rho2 V * t ^ 2)) ∂ν := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono hslice
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 key

open scoped Matrix in
omit [DecidableEq ι] in
/--
Paper: Corollary 3.3.
Corollary 3.3, anisotropic Gaussian noise: if `c` is Gaussian with covariance
`Γ ⪰ σ² I` (e.g. `σ² = λ_min(Γ)`), the bound of Theorem 3.1 holds. -/
theorem anisotropic (μ : Measure (E ι)) [IsGaussian μ] {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (hcov : ∀ x : E ι, σ ^ 2 * ‖x‖ ^ 2 ≤ Var[fun c => ⟪x, c⟫; μ]) :
    Real.exp (-2 * t * B V - 2 * rho2 V * t ^ 2) ≤ μ.real {c | σ * t ≤ rinf V c} := by
  classical
  have hexpand : ∀ x : E ι, x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
    intro x; ext j; simp [Pi.single_apply]
  have hbil : ∀ x y : E ι, covarianceBilin μ x y = ∑ i, ∑ j, x i * y j *
      covarianceBilin μ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
    intro x y
    conv_lhs => rw [hexpand x, hexpand y]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  set S : Matrix ι ι ℝ := Matrix.of (fun i j => covarianceBilin μ (EuclideanSpace.single i (1 : ℝ))
    (EuclideanSpace.single j (1 : ℝ))) - σ ^ 2 • (1 : Matrix ι ι ℝ) with hSdef
  have hquad : ∀ x y : ι → ℝ, x ⬝ᵥ (S *ᵥ y) =
      covarianceBilin μ (WithLp.toLp 2 x) (WithLp.toLp 2 y) - σ ^ 2 * ∑ i, x i * y i := by
    intro x y
    rw [hbil]
    simp [hSdef, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_comm,
      Matrix.one_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq]
  have hnorm : ∀ x : E ι, ‖x‖ ^ 2 = ∑ i, x i * x i := by
    intro x; rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  have hSpsd : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · refine Matrix.IsHermitian.ext fun i j => ?_
      by_cases hij : i = j
      · subst hij; simp [hSdef]
      · have hji : j ≠ i := Ne.symm hij
        simp [hSdef, hij, hji,
          covarianceBilin_comm (μ := μ) (EuclideanSpace.single j (1 : ℝ))]
    · rw [star_trivial, hquad]
      have h1 := hcov (WithLp.toLp 2 x)
      rw [← covarianceBilin_self IsGaussian.memLp_two_id, hnorm] at h1
      simp only [] at h1
      linarith
  set ν := multivariateGaussian (μ[id]) S with hν
  set γσ := (gauss ι).map (fun g : E ι => σ • g) with hγσ
  have hμ : μ = ν ∗ γσ := by
    apply Measure.ext_of_charFun
    funext x
    rw [charFun_conv, IsGaussian.charFun_eq', hν, charFun_multivariateGaussian hSpsd, hγσ,
      charFun_map_smul, charFun_stdGaussian, ← Complex.exp_add]
    congr 1
    have hq := hquad x x
    have hn : ‖σ • x‖ ^ 2 = σ ^ 2 * ∑ i, x i * x i := by
      rw [norm_smul, mul_pow, hnorm, Real.norm_eq_abs, sq_abs]
    simp only [WithLp.toLp_ofLp] at hq
    rw [hq, ← Complex.ofReal_pow, hn]
    push_cast
    ring
  have hmeas : MeasurableSet {c : E ι | σ * t ≤ rinf V c} :=
    (isClosed_rinf_superlevel (V := V) (σ * t)).measurableSet
  have hprod : ν.prod γσ = (ν.prod (gauss ι)).map (Prod.map id (fun g : E ι => σ • g)) := by
    rw [hγσ, ← Measure.map_prod_map ν (gauss ι) measurable_id (by fun_prop), Measure.map_id]
  have hset : μ {c | σ * t ≤ rinf V c} =
      (ν.prod (gauss ι)) {p | σ * t ≤ rinf V (p.1 + σ • p.2)} := by
    rw [hμ, Measure.conv, Measure.map_apply measurable_add hmeas, hprod,
      Measure.map_apply (by fun_prop) (measurable_add hmeas)]
    rfl
  have := random_base V ν hσ ht
  simp only [measureReal_def] at this ⊢
  rwa [hset]

end StabilityRadius
