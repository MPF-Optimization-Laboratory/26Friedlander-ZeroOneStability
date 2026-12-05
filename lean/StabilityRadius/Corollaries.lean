import StabilityRadius.Tail
import StabilityRadius.Birkhoff
import StabilityRadius.Cited.Assignment
import StabilityRadius.Cited.General
import StabilityRadius.Examples

/-!
# Confidence bounds, extremal bases and limits

Proves the prescribed-confidence and safe-scale bounds, extremality of neutral
bases, centered sandwiches, exponential and mean limits, nearly neutral bounds,
and the sharpness and family applications in `Supplement.lean`. Gaussian
concentration and assignment width asymptotics are explicit cited hypotheses.
-/
open scoped RealInnerProductSpace ENNReal
open Finset MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace StabilityRadius

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Finset (E ι))

/--
Paper: Corollary 3.4.
`L_ε = -log(1 - ε)`. -/
def Leps (ε : ℝ) : ℝ := -Real.log (1 - ε)

/--
Paper: Corollary 3.4.
`x_ε`, the positive root of `x + x²/(4 log |V|) = L_ε`. -/
def xeps (ε : ℝ) : ℝ := 2 * Leps ε / (1 + Real.sqrt (1 + Leps ε / Real.log V.card))

/--
Paper: (3.10).
The radius level `r̄_ε(V, σ)` of (3.10). -/
def rbar (σ ε : ℝ) : ℝ :=
  σ / B V * (Leps ε / (1 + Real.sqrt (1 + Leps ε / Real.log V.card)))

omit [DecidableEq ι] in
/--
Paper: Corollary 3.4.
The prescribed-confidence radius level in terms of x_epsilon. -/
lemma rbar_eq_level (σ ε : ℝ) : rbar V σ ε = σ / (2 * B V) * xeps V ε := by
  unfold rbar xeps
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

variable [IsZeroOne V]

/-! ### Helpers -/

omit [DecidableEq ι] in
lemma cor_Leps_pos {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : 0 < Leps ε := by
  unfold Leps
  have := Real.log_neg (by linarith : (0 : ℝ) < 1 - ε) (by linarith)
  linarith

omit [DecidableEq ι] [Fintype ι] in
lemma cor_one_lt_card : (1 : ℝ) < V.card := by
  classical
  have := (inferInstance : IsZeroOne V).two_le_card
  exact_mod_cast (by omega : 1 < V.card)

omit [DecidableEq ι] [Fintype ι] in
lemma cor_log_card_pos : 0 < Real.log V.card := by
  classical
  exact Real.log_pos (cor_one_lt_card V)

omit [DecidableEq ι] [Fintype ι] in
lemma cor_log_two_le_log_card : Real.log 2 ≤ Real.log V.card := by
  classical
  have := (inferInstance : IsZeroOne V).two_le_card
  exact Real.log_le_log (by norm_num) (by exact_mod_cast this)

omit [DecidableEq ι] in
lemma cor_B_eq : rho V * Real.sqrt (2 * Real.log V.card) = B V := by
  classical
  exact rfl

omit [DecidableEq ι] in
lemma cor_rho2_eq_B : rho2 V = B V ^ 2 / (2 * Real.log V.card) := by
  classical
  have := cor_log_card_pos V
  rw [B_sq]; field_simp

omit [DecidableEq ι] in
lemma cor_exponent_eq (x : ℝ) :
    -2 * (x / (2 * B V)) * B V - 2 * rho2 V * (x / (2 * B V)) ^ 2 =
      -x - x ^ 2 / (4 * Real.log V.card) := by
  classical
  have hB := (B_pos V).ne'
  have hl := (cor_log_card_pos V).ne'
  rw [cor_rho2_eq_B]
  field_simp
  ring

omit [DecidableEq ι] in
lemma cor_hmin_nonneg : 0 ≤ hmin V := by
  classical
  unfold hmin; split_ifs with h
  · exact Finset.le_inf' _ _ fun p _ => hamming_nonneg _ _
  · exact le_rfl

/-! ### (3.9) and Corollary 3.4 -/

omit [DecidableEq ι] in
/--
Paper: (3.9).
(3.9). -/
theorem scale_free_tail (cbar : E ι) {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    Real.exp (-x - x ^ 2 / (4 * Real.log V.card)) ≤
        (gauss ι).real {g | σ / (2 * B V) * x ≤ rinf V (cbar + σ • g)} ∧
      (gauss ι).real {g | σ / (2 * B V) * x ≤ rinf V (cbar + σ • g)} ≤
        (gauss ι).real {g | hmin V * σ / (2 * B V) * x ≤ gap V (cbar + σ • g)} := by
  classical
  have hB := B_pos V
  have ht : 0 < x / (2 * B V) := by positivity
  have h1 := probably_exact V cbar hσ ht
  rw [cor_B_eq, cor_exponent_eq] at h1
  have hs : σ / (2 * B V) * x = σ * (x / (2 * B V)) := by ring
  refine ⟨by rw [hs]; exact h1, ?_⟩
  refine measureReal_mono (fun g hg => ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hg ⊢
  have := hmin_mul_rinf_le_gap (V := V) (cbar + σ • g)
  calc hmin V * σ / (2 * B V) * x = hmin V * (σ / (2 * B V) * x) := by ring
    _ ≤ hmin V * rinf V (cbar + σ • g) := mul_le_mul_of_nonneg_left hg (cor_hmin_nonneg V)
    _ ≤ _ := this

omit [DecidableEq ι] in
/--
Paper: Corollary 3.4.
`x_ε` is the positive root, and the radius level satisfies `r̄ = σ x_ε / (2 B_V)`. -/
theorem xeps_spec {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    0 < xeps V ε ∧ xeps V ε + xeps V ε ^ 2 / (4 * Real.log V.card) = Leps ε ∧
      ∀ σ, rbar V σ ε = σ * xeps V ε / (2 * B V) := by
  classical
  have hL := cor_Leps_pos hε hε1
  have hl := cor_log_card_pos V
  have hB := B_pos V
  set L := Leps ε
  set ℓ := Real.log V.card
  set s := Real.sqrt (1 + L / ℓ) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + L / ℓ := Real.sq_sqrt (by positivity)
  have hLs : L = ℓ * (s ^ 2 - 1) := by rw [hs2]; field_simp; ring
  have hx : xeps V ε = 2 * ℓ * (s - 1) := by
    unfold xeps
    rw [div_eq_iff (by positivity)]
    linear_combination 2 * hLs
  refine ⟨by unfold xeps; positivity, ?_, fun σ => ?_⟩
  · rw [hx]; field_simp; linear_combination (-4 : ℝ) * hLs
  · unfold rbar xeps; field_simp

omit [DecidableEq ι] in
/--
Paper: Corollary 3.4.
**Corollary 3.4**. -/
theorem fixed_confidence (cbar : E ι) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε < 1) :
    1 - ε ≤ (gauss ι).real {g | rbar V σ ε ≤ rinf V (cbar + σ • g)} ∧
      ∀ c, rbar V σ ε ≤ rinf V c → hmin V * rbar V σ ε ≤ gap V c := by
  classical
  obtain ⟨hx, hroot, hr⟩ := xeps_spec V hε hε1
  refine ⟨?_, fun c hc =>
    le_trans (mul_le_mul_of_nonneg_left hc (cor_hmin_nonneg V)) (hmin_mul_rinf_le_gap c)⟩
  have h := (scale_free_tail V cbar hσ hx).1
  rw [hr σ, show σ * xeps V ε / (2 * B V) = σ / (2 * B V) * xeps V ε by ring]
  refine le_trans (le_of_eq ?_) h
  rw [show -xeps V ε - xeps V ε ^ 2 / (4 * Real.log V.card) = -(Leps ε) by rw [← hroot]; ring]
  unfold Leps; rw [neg_neg, Real.exp_log (by linarith)]

omit [DecidableEq ι] in
lemma cor_two_div_tendsto {L : ℝ} {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n => 2 / (1 + Real.sqrt (1 + L / f n))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n => L / f n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hf
  have h1 : Tendsto (fun n => 2 / (1 + Real.sqrt (1 + L / f n))) atTop
      (𝓝 (2 / (1 + Real.sqrt (1 + 0)))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add
      ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add h0))) (by positivity)
  norm_num at h1
  exact h1

omit [DecidableEq ι] in
lemma cor_rbar_ratio {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε < 1) :
    rbar V σ ε / (σ * Leps ε / (2 * B V)) =
      2 / (1 + Real.sqrt (1 + Leps ε / Real.log V.card)) := by
  classical
  have := cor_Leps_pos hε hε1
  have := B_pos V
  unfold rbar
  field_simp

instance cor_fact_two_le_add_two (n : ℕ) : Fact (2 ≤ n + 2) := ⟨by omega⟩

lemma cor_card_perms_tendsto : Tendsto (fun n : ℕ => (perms (n + 2)).card) atTop atTop := by
  simp only [card_perms]
  exact tendsto_atTop_mono (fun n => Nat.self_le_factorial _) (tendsto_add_atTop_nat 2)

lemma cor_B_perms_ratio : Tendsto (fun n : ℕ => B (perms (n + 2)) /
    (((n + 2 : ℕ) : ℝ) * Real.sqrt (2 * Real.log (n + 2 : ℕ)))) atTop (𝓝 1) := by
  refine (B_perms_asymp.comp (tendsto_add_atTop_nat 2)).congr (fun n => ?_)
  simp only [Function.comp_apply]
  rw [B_perms]

/--
Paper: Corollary 3.4.
Corollary 3.4, asymptotics: along `|V_n| → ∞`,
`r̄_ε(V_n, σ) ∼ σ L_ε / (2 B_n)`. -/
theorem rbar_asymp {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    (Vn : ∀ n, Finset (E (κ n))) [∀ n, IsZeroOne (Vn n)]
    (hcard : Tendsto (fun n => (Vn n).card) atTop atTop) {σ ε : ℝ} (hσ : 0 < σ)
    (hε : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n => rbar (Vn n) σ ε / (σ * Leps ε / (2 * B (Vn n)))) atTop (𝓝 1) := by
  classical
  have hl : Tendsto (fun n => Real.log ((Vn n).card : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  exact (cor_two_div_tendsto hl).congr (fun n => (cor_rbar_ratio (Vn n) hσ hε hε1).symm)

/--
Paper: Corollary 3.4.
Corollary 3.4, assignment problem: `r̄_ε ∼ σ L_ε / (2 n √(2 log n))`, of order
`σ/(n √(log n))`. -/
theorem rbar_assignment_asymp {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ => rbar (perms (n + 2)) σ ε /
      (σ * Leps ε / (2 * ((n + 2 : ℕ) * Real.sqrt (2 * Real.log (n + 2 : ℕ)))))) atTop (𝓝 1) := by
  have h1 := rbar_asymp (fun n => perms (n + 2)) cor_card_perms_tendsto hσ hε hε1
  have h2 := h1.mul (cor_B_perms_ratio.inv₀ one_ne_zero)
  rw [inv_one, mul_one] at h2
  refine h2.congr (fun n => ?_)
  have := cor_Leps_pos hε hε1
  have := B_pos (perms (n + 2))
  have : 0 < Real.log (n + 2 : ℕ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
  field_simp

/-! ### Vanishing failure probability, Corollary 3.5 -/

/--
Paper: Corollary 3.5.
The exponent `δ_n` in Corollary 3.5, at a single vertex set. -/
def safeExponent (t : ℝ) : ℝ :=
  2 * t * B V + (t * B V) ^ 2 / Real.log V.card

omit [DecidableEq ι] in
/--
Paper: Corollary 3.5.
Algebraic form of the exponent used by Corollary 3.5. -/
lemma safeExponent_eq (t : ℝ) :
    safeExponent V t = 2 * t * B V + 2 * rho2 V * t ^ 2 := by
  classical
  unfold safeExponent
  rw [mul_pow, B_sq]
  have := (cor_log_card_pos V).ne'
  field_simp

omit [DecidableEq ι] in
/--
Paper: Corollary 3.5.
The finite bound of Corollary 3.5; no limiting assumption is needed. -/
theorem safe_scale_bound (cbar : E ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    1 - safeExponent V t ≤ (gauss ι).real {g | σ * t ≤ rinf V (cbar + σ • g)} := by
  classical
  calc
    1 - safeExponent V t ≤ Real.exp (-safeExponent V t) := by
      linarith [Real.add_one_le_exp (-safeExponent V t)]
    _ = Real.exp (-2 * t * B V - 2 * rho2 V * t ^ 2) := by
      rw [safeExponent_eq]
      congr 1
      ring
    _ ≤ _ := probably_exact V cbar hσ ht

/--
Paper: Corollary 3.5.
The iff for the exponent itself in Corollary 3.5. -/
theorem safeExponent_tendsto_zero_iff {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
     (Vn : ∀ n, Finset (E (κ n))) [∀ n, IsZeroOne (Vn n)]
    (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) :
    Tendsto (fun n => safeExponent (Vn n) (t n)) atTop (𝓝 0) ↔
      Tendsto (fun n => t n * B (Vn n)) atTop (𝓝 0) := by
  classical
  have hlo : ∀ n, 2 * (t n * B (Vn n)) ≤ safeExponent (Vn n) (t n) := fun n => by
    unfold safeExponent
    have : 0 ≤ (t n * B (Vn n)) ^ 2 / Real.log (Vn n).card :=
      div_nonneg (sq_nonneg _) (cor_log_card_pos _).le
    linarith
  have hup : ∀ n, safeExponent (Vn n) (t n) ≤
      2 * (t n * B (Vn n)) + (t n * B (Vn n)) ^ 2 / Real.log 2 := fun n => by
    unfold safeExponent
    have := div_le_div_of_nonneg_left (sq_nonneg (t n * B (Vn n)))
      (Real.log_pos one_lt_two) (cor_log_two_le_log_card (Vn n))
    linarith
  constructor
  · intro h
    have hhalf : Tendsto (fun n => safeExponent (Vn n) (t n) / 2) atTop (𝓝 0) := by
      simpa using h.div_const 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhalf
      (fun n => mul_nonneg (ht n) (B_pos _).le) (fun n => by linarith [hlo n])
  · intro h
    have hlim : Tendsto (fun n => 2 * (t n * B (Vn n)) +
        (t n * B (Vn n)) ^ 2 / Real.log 2) atTop (𝓝 0) := by
      simpa using (h.const_mul 2).add ((h.pow 2).div_const (Real.log 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => le_trans (mul_nonneg (by norm_num)
        (mul_nonneg (ht n) (B_pos _).le)) (hlo n)) hup

omit [DecidableEq ι] in
/--
Paper: Corollary 3.4.
The uniform tail lower bound decreases as the nonnegative level increases. -/
theorem tail_lower_antitone :
    AntitoneOn (fun t : ℝ => Real.exp (-2 * t * B V - 2 * rho2 V * t ^ 2)) (Set.Ici 0) := by
  classical
  intro s hs t _ hst
  apply Real.exp_le_exp.2
  have := B_pos V
  have := rho2_pos V
  have hsq : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs hst 2
  nlinarith

/-! ### Beier–Vöcking bound, (1.5) -/

omit [DecidableEq ι] in
/--
Paper: (1.5).
(1.5), from the cited lemma. -/
theorem beier_vocking_gap (hBV : Cited.BeierVocking V) (cbar : E ι) {σ ε : ℝ} (hσ : 0 < σ)
    (hε : 0 ≤ ε) (_hε1 : ε ≤ 1) :
    1 - ε ≤ (gauss ι).real
      {g | ε * (σ * Real.sqrt (2 * Real.pi) / (2 * Fintype.card ι)) ≤ gap V (cbar + σ • g)} := by
  classical
  set s := ε * (σ * Real.sqrt (2 * Real.pi) / (2 * Fintype.card ι)) with hs_def
  have hs : 0 ≤ s := by positivity
  have h1 := hBV cbar σ s hσ hs
  have h2 : 2 * (1 / (σ * Real.sqrt (2 * Real.pi))) * Fintype.card ι * s ≤ ε := by
    by_cases hd : (Fintype.card ι : ℝ) = 0
    · simp [hd, hε]
    · have : 0 < Real.sqrt (2 * Real.pi) := by positivity
      have : 2 * (1 / (σ * Real.sqrt (2 * Real.pi))) * Fintype.card ι * s = ε := by
        rw [hs_def]
        field_simp
      exact this.le
  set A := {g | s ≤ gap V (cbar + σ • g)}
  have hc : Aᶜ ⊆ {g | gap V (cbar + σ • g) ≤ s} := fun g hg => by
    have : ¬ s ≤ gap V (cbar + σ • g) := hg
    exact le_of_lt (not_le.1 this)
  have hu := measureReal_union_le (μ := gauss ι) A Aᶜ
  rw [Set.union_compl_self, probReal_univ] at hu
  have h3 := measureReal_mono (μ := gauss ι) hc (measure_ne_top _ _)
  linarith

/-! ### Corollary 4.1 -/

omit [DecidableEq ι] in
lemma cor_inner_le_Y (g : E ι) {v : E ι} (hv : v ∈ V) : ⟪g, center V - v⟫ ≤ Y V g := by
  classical
  simp only [Y, nonempty V, dite_true]
  exact Finset.le_sup' (fun v => ⟪g, center V - v⟫) hv

omit [DecidableEq ι] in
lemma cor_inner_vstar_eq_Y {σ : ℝ} (hσ : 0 < σ) (g : E ι) :
    ⟪g, center V - vstar V (0 + σ • g)⟫ = Y V g := by
  classical
  rw [zero_add]
  apply le_antisymm (cor_inner_le_Y V g (vstar_mem V _))
  simp only [Y, nonempty V, dite_true]
  refine Finset.sup'_le _ _ fun v hv => ?_
  have h := (vstar_isOpt V (σ • g)).2 v hv
  rw [real_inner_smul_left, real_inner_smul_left] at h
  have h' : ⟪g, vstar V (σ • g)⟫ ≤ ⟪g, v⟫ := le_of_mul_le_mul_left h hσ
  rw [inner_sub_right, inner_sub_right]
  linarith

omit [DecidableEq ι] in
lemma cor_tailProb_strict {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) {cbar : E ι} (hc : cbar ∉ (L V)ᗮ) :
    tailProb V 0 σ r < tailProb V cbar σ r := by
  classical
  unfold tailProb
  rw [margin_identity V 0 hσ hr.le, margin_identity V cbar hσ hr.le]
  apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
  have ha0 : 0 < 2 * r / σ := by positivity
  have hfi := integrable_margin_integrand V cbar hσ r
  have hhi := integrable_margin_integrand V 0 hσ r
  have hpt : ∀ g, Real.exp (-(2 * r / σ) * ⟪g, center V - vstar V (0 + σ • g)⟫) ≤
      Real.exp (-(2 * r / σ) * ⟪g, center V - vstar V (cbar + σ • g)⟫) := fun g => by
    rw [Real.exp_le_exp, cor_inner_vstar_eq_Y V hσ g]
    have := cor_inner_le_Y V g (vstar_mem V (cbar + σ • g))
    nlinarith
  rw [← sub_pos, ← integral_sub hfi hhi,
    integral_pos_iff_support_of_nonneg (fun g => sub_nonneg.2 (hpt g)) (hfi.sub hhi)]
  obtain ⟨w, hw, hwmin⟩ := V.exists_min_image (fun v => ⟪cbar, v⟫) (nonempty V)
  obtain ⟨v, hv, hvw⟩ : ∃ v ∈ V, ⟪cbar, w⟫ < ⟪cbar, v⟫ := by
    by_contra hcon
    push Not at hcon
    apply hc
    rw [mem_orth_iff_equal_vertex_costs]
    intro x hx y hy
    rw [le_antisymm (hcon x hx) (hwmin x hx), le_antisymm (hcon y hy) (hwmin y hy)]
  have hvw' : v ≠ w := fun h => by rw [h] at hvw; exact lt_irrefl _ hvw
  have hβ0 : 0 < ⟪cbar, v⟫ - ⟪cbar, w⟫ := by linarith
  set β := ⟪cbar, v⟫ - ⟪cbar, w⟫ with hβ
  set U : Set (E ι) := (⋂ x ∈ V.erase v, {y | 0 < ⟪y, x - v⟫}) ∩ {y | ⟪y, w - v⟫ < β / σ}
    with hU
  have hUo : IsOpen U := by
    refine IsOpen.inter (isOpen_biInter_finset fun x _ => ?_) ?_
    · exact isOpen_lt continuous_const (continuous_id.inner continuous_const)
    · exact isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hUne : U.Nonempty := by
    have hh := one_le_hamming hv hw hvw'
    have hlam : 0 < β / (σ * hamming v w) := by positivity
    refine ⟨(β / (σ * hamming v w)) • (center V - v), ?_, ?_⟩
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro x hx
      have hxv := Finset.ne_of_mem_erase hx
      have hx' := Finset.mem_of_mem_erase hx
      rw [real_inner_smul_left, inner_center_sub hv hx']
      have := one_le_hamming hv hx' (Ne.symm hxv)
      positivity
    · simp only [Set.mem_ofPred_eq]
      rw [real_inner_smul_left, inner_center_sub hv hw]
      have e : β / (σ * hamming v w) * (hamming v w / 2) = β / σ / 2 := by
        field_simp
      have : 0 < β / σ := by positivity
      linarith
  refine lt_of_lt_of_le (gauss_isOpen_pos hUo hUne) (measure_mono fun g hg => ?_)
  obtain ⟨hg1, hg2⟩ := hg
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hg1 hg2
  simp only [Function.mem_support]
  apply ne_of_gt
  rw [sub_pos, Real.exp_lt_exp, cor_inner_vstar_eq_Y V hσ g]
  have hvs : vstar V (cbar + σ • g) ≠ v := by
    intro heq
    have h4 := (vstar_isOpt V (cbar + σ • g)).2 w hw
    rw [heq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h4
    have h3 := (lt_div_iff₀ hσ).1 hg2
    rw [inner_sub_right] at h3
    linarith
  have h1 := hg1 _ (Finset.mem_erase.2 ⟨hvs, vstar_mem V _⟩)
  have h2 := cor_inner_le_Y V g hv
  have e : ⟪g, center V - vstar V (cbar + σ • g)⟫ =
      ⟪g, center V - v⟫ - ⟪g, vstar V (cbar + σ • g) - v⟫ := by
    simp only [inner_sub_right]; ring
  have hlt : ⟪g, center V - vstar V (cbar + σ • g)⟫ < Y V g := by linarith
  have := mul_lt_mul_of_pos_left hlt ha0
  linarith

omit [DecidableEq ι] in
/--
Paper: (4.3).
(4.3): `ℙ[dist_∞(σg) ≥ σt] = e^{-2ρ²t²} 𝔼 e^{-2tY_V}`. -/
theorem centered_identity {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    tailProb V 0 σ (σ * t) =
      Real.exp (-2 * rho2 V * t ^ 2) * ∫ g, Real.exp (-2 * t * Y V g) ∂gauss ι := by
  classical
  unfold tailProb
  rw [margin_identity V 0 hσ (mul_nonneg hσ.le ht)]
  congr 1
  · congr 1
    field_simp
  · refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only
    rw [cor_inner_vstar_eq_Y V hσ g]
    congr 1
    field_simp

omit [DecidableEq ι] in
/--
Paper: Corollary 4.1.
**Corollary 4.1(i)**: for `r > 0` the minimum over base costs of the radius tail is
the tail at zero base cost, attained exactly at the neutral base costs. -/
theorem extremal_base_i {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    IsLeast (Set.range fun cbar => tailProb V cbar σ r) (tailProb V 0 σ r) ∧
      ∀ cbar, tailProb V cbar σ r = tailProb V 0 σ r ↔ cbar ∈ (L V)ᗮ := by
  classical
  have hpos0 := tailProb_pos V 0 hσ r
  have hle : ∀ cbar, tailProb V 0 σ r ≤ tailProb V cbar σ r := fun cbar => by
    have := (base_comparison V cbar hσ hr.le).1
    rwa [le_div_iff₀ hpos0, one_mul] at this
  refine ⟨⟨⟨0, rfl⟩, ?_⟩, fun cbar => ⟨fun h => ?_, fun h => tailProb_neutral V h σ r⟩⟩
  · rintro _ ⟨cbar, rfl⟩
    exact hle cbar
  · by_contra hc
    exact (cor_tailProb_strict V hσ hr hc).ne' h

/--
Paper: (4.4).
(4.4) (uses the cited Gaussian concentration inequality). -/
theorem centered_sandwich (hGC : Cited.GaussianLipschitzMGF) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t)
    {ι' : Type} [Fintype ι'] (W : Finset (E ι')) [IsZeroOne W] :
    Real.exp (-2 * rho2 W * t ^ 2 - 2 * t * ∫ g, Y W g ∂gauss ι') ≤ tailProb W 0 σ (σ * t) ∧
      tailProb W 0 σ (σ * t) ≤ Real.exp (-2 * t * ∫ g, Y W g ∂gauss ι') := by
  classical
  have hG := (hGC ι' (Y W) ⟨rho W, (rho_pos W).le⟩ (lipschitzWith_Y W) (-2 * t)).trans_eq
    (congrArg Real.exp (show (-2 * t) ^ 2 * (((⟨rho W, (rho_pos W).le⟩ : NNReal) : ℝ)) ^ 2 / 2
      = (-2 * t) ^ 2 * rho2 W / 2 by rw [← rho_sq]))
  have hid := centered_identity W hσ ht
  have hYi := integrable_Y W
  set m := ∫ g, Y W g ∂gauss ι' with hm
  have hEi : Integrable (fun g => Real.exp (-2 * t * Y W g)) (gauss ι') := by
    refine (integrable_margin_integrand W 0 hσ (σ * t)).congr
      (Eventually.of_forall fun g => ?_)
    simp only
    rw [cor_inner_vstar_eq_Y W hσ g]
    congr 1
    field_simp
  rw [hid]
  constructor
  · have hpt : ∀ g, Real.exp (-2 * t * m) * (1 + (-2 * t * Y W g - (-2 * t * m))) ≤
        Real.exp (-2 * t * Y W g) := fun g => by
      have h := Real.add_one_le_exp (-2 * t * Y W g - (-2 * t * m))
      calc Real.exp (-2 * t * m) * (1 + (-2 * t * Y W g - (-2 * t * m)))
          ≤ Real.exp (-2 * t * m) * Real.exp (-2 * t * Y W g - (-2 * t * m)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; ring_nf
    have hint : ∫ g, Real.exp (-2 * t * m) * (1 + (-2 * t * Y W g - (-2 * t * m))) ∂gauss ι' =
        Real.exp (-2 * t * m) := by
      rw [integral_const_mul]
      have e : (fun g => 1 + (-2 * t * Y W g - (-2 * t * m))) =
          fun g => (-2 * t) * Y W g + (1 + 2 * t * m) := by funext g; ring
      rw [e, integral_add (hYi.const_mul _) (integrable_const _), integral_const_mul,
        integral_const]
      simp only [probReal_univ, one_smul]
      rw [← hm]
      ring
    have hJ : Real.exp (-2 * t * m) ≤ ∫ g, Real.exp (-2 * t * Y W g) ∂gauss ι' := by
      rw [← hint]
      refine integral_mono ?_ hEi hpt
      exact ((integrable_const (1:ℝ)).add
        ((hYi.const_mul (-2 * t)).sub (integrable_const _))).const_mul _
    calc Real.exp (-2 * rho2 W * t ^ 2 - 2 * t * m)
        = Real.exp (-2 * rho2 W * t ^ 2) * Real.exp (-2 * t * m) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hJ (Real.exp_pos _).le
  · have hfac : ∫ g, Real.exp (-2 * t * Y W g) ∂gauss ι' =
        Real.exp (-2 * t * m) * ∫ g, Real.exp (-2 * t * (Y W g - m)) ∂gauss ι' := by
      rw [← integral_const_mul]
      congr 1
      funext g
      rw [← Real.exp_add]
      ring_nf
    rw [hfac]
    calc Real.exp (-2 * rho2 W * t ^ 2) *
          (Real.exp (-2 * t * m) * ∫ g, Real.exp (-2 * t * (Y W g - m)) ∂gauss ι')
        ≤ Real.exp (-2 * rho2 W * t ^ 2) *
          (Real.exp (-2 * t * m) * Real.exp ((-2 * t) ^ 2 * rho2 W / 2)) := by
          gcongr
      _ = Real.exp (-2 * t * m) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring

omit [DecidableEq ι] in
/--
Paper: (3.5).
Both inequalities of (3.5), with H_v = <g,z-v>.
The Gaussian maximum bound and Jensen step are proved locally. -/
theorem jensen_chain (cbar : E ι) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    Real.exp (-2 * t * ∫ g, Y V g ∂gauss ι) ≤
        ∫ g, Real.exp (-2 * t * Y V g) ∂gauss ι ∧
      (∫ g, Real.exp (-2 * t * Y V g) ∂gauss ι) ≤
        ∫ g, Real.exp (-2 * t * ⟪g, center V - vstar V (cbar + σ • g)⟫) ∂gauss ι := by
  classical
  have he : -(2 * (σ * t) / σ) = -2 * t := by field_simp
  have hF := integrable_margin_integrand V cbar hσ (σ * t)
  simp only [he] at hF
  have hY : Integrable (fun g => Real.exp (-2 * t * Y V g)) (gauss ι) := by
    refine (integrable_margin_integrand V 0 hσ (σ * t)).congr
      (Eventually.of_forall fun g => ?_)
    simp only
    rw [cor_inner_vstar_eq_Y V hσ g]
    congr 1
    field_simp
  have hJ := exp_integral_le_of_le ((integrable_Y V).const_mul (-2 * t)) hY
    (fun _ => le_rfl)
  rw [integral_const_mul] at hJ
  refine ⟨hJ, integral_mono hY hF fun g => ?_⟩
  apply Real.exp_le_exp.2
  have h := inner_le_Y V g (vstar_mem V (cbar + σ • g))
  nlinarith

/-! ### Real-analysis helpers for Corollary 4.1(ii) -/

omit [Fintype ι] [DecidableEq ι] in
lemma cor_exp_unif_bound {x r ℓ S : ℝ} (hx : 0 ≤ x) (hr : 1 / 2 ≤ r) (hℓ : 0 < ℓ)
    (hlo : Real.exp (-x * r - x ^ 2 / (4 * ℓ)) ≤ S) (hhi : S ≤ Real.exp (-x * r)) :
    |S - Real.exp (-x)| ≤ 2 * |r - 1| + 4 / ℓ := by
  have hm : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by
    rw [← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero]
  have e1 : x * Real.exp (-x / 2) ≤ 2 := by
    have h := Real.add_one_le_exp (x / 2)
    have hpos := Real.exp_pos (-x / 2)
    nlinarith [mul_le_mul_of_nonneg_right h hpos.le]
  have e2 : x ^ 2 * Real.exp (-x / 2) ≤ 16 := by
    have h := Real.add_one_le_exp (x / 4)
    have hsq : Real.exp (x / 4) ^ 2 = Real.exp (x / 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h4 : x / 4 ≤ Real.exp (x / 4) := by linarith
    have h5 : (x / 4) ^ 2 ≤ Real.exp (x / 4) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) h4 2
    rw [hsq] at h5
    have hpos := Real.exp_pos (-x / 2)
    nlinarith [mul_le_mul_of_nonneg_right h5 hpos.le]
  have h3 : Real.exp (-x * r) ≤ Real.exp (-x / 2) := Real.exp_le_exp.2 (by nlinarith)
  have hq : 0 ≤ x ^ 2 / (4 * ℓ) := by positivity
  have hA : Real.exp (-x * r) - S ≤ 4 / ℓ := by
    have h1 : 1 - Real.exp (-(x ^ 2 / (4 * ℓ))) ≤ x ^ 2 / (4 * ℓ) := by
      linarith [Real.add_one_le_exp (-(x ^ 2 / (4 * ℓ)))]
    have h1' : 0 ≤ 1 - Real.exp (-(x ^ 2 / (4 * ℓ))) := by
      have : Real.exp (-(x ^ 2 / (4 * ℓ))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have h2 : Real.exp (-x * r - x ^ 2 / (4 * ℓ)) =
        Real.exp (-x * r) * Real.exp (-(x ^ 2 / (4 * ℓ))) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2] at hlo
    calc Real.exp (-x * r) - S
        ≤ Real.exp (-x * r) * (1 - Real.exp (-(x ^ 2 / (4 * ℓ)))) := by nlinarith
      _ ≤ Real.exp (-x / 2) * (x ^ 2 / (4 * ℓ)) :=
          mul_le_mul h3 h1 h1' (Real.exp_pos _).le
      _ = (x ^ 2 * Real.exp (-x / 2)) / (4 * ℓ) := by ring
      _ ≤ 16 / (4 * ℓ) := by gcongr
      _ = 4 / ℓ := by ring
  have hB : |Real.exp (-x * r) - Real.exp (-x)| ≤ 2 * |r - 1| := by
    rcases le_total r 1 with h | h
    · have e : Real.exp (-x) = Real.exp (-x * r) * Real.exp (-(x * (1 - r))) := by
        rw [← Real.exp_add]; ring_nf
      have h1 : 1 - Real.exp (-(x * (1 - r))) ≤ x * (1 - r) := by
        linarith [Real.add_one_le_exp (-(x * (1 - r)))]
      have h1' : 0 ≤ 1 - Real.exp (-(x * (1 - r))) := by
        have : Real.exp (-(x * (1 - r))) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith)
        linarith
      have hle : Real.exp (-x) ≤ Real.exp (-x * r) := Real.exp_le_exp.2 (by nlinarith)
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      calc Real.exp (-x * r) - Real.exp (-x)
          = Real.exp (-x * r) * (1 - Real.exp (-(x * (1 - r)))) := by rw [e]; ring
        _ ≤ Real.exp (-x / 2) * (x * (1 - r)) := mul_le_mul h3 h1 h1' (Real.exp_pos _).le
        _ = (x * Real.exp (-x / 2)) * (1 - r) := by ring
        _ ≤ 2 * (1 - r) := mul_le_mul_of_nonneg_right e1 (by linarith)
        _ = 2 * -(r - 1) := by ring
    · have e : Real.exp (-x * r) = Real.exp (-x) * Real.exp (-(x * (r - 1))) := by
        rw [← Real.exp_add]; ring_nf
      have h1 : 1 - Real.exp (-(x * (r - 1))) ≤ x * (r - 1) := by
        linarith [Real.add_one_le_exp (-(x * (r - 1)))]
      have h1' : 0 ≤ 1 - Real.exp (-(x * (r - 1))) := by
        have : Real.exp (-(x * (r - 1))) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith)
        linarith
      have hle : Real.exp (-x * r) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by nlinarith)
      have h3' : Real.exp (-x) ≤ Real.exp (-x / 2) := Real.exp_le_exp.2 (by linarith)
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      calc -(Real.exp (-x * r) - Real.exp (-x))
          = Real.exp (-x) * (1 - Real.exp (-(x * (r - 1)))) := by rw [e]; ring
        _ ≤ Real.exp (-x / 2) * (x * (r - 1)) := mul_le_mul h3' h1 h1' (Real.exp_pos _).le
        _ = (x * Real.exp (-x / 2)) * (r - 1) := by ring
        _ ≤ 2 * (r - 1) := mul_le_mul_of_nonneg_right e1 (by linarith)
  have hS : |S - Real.exp (-x * r)| ≤ 4 / ℓ := by
    rw [abs_of_nonpos (by linarith)]; linarith
  calc |S - Real.exp (-x)| ≤ |S - Real.exp (-x * r)| + |Real.exp (-x * r) - Real.exp (-x)| :=
        abs_sub_le _ _ _
    _ ≤ 4 / ℓ + 2 * |r - 1| := add_le_add hS hB
    _ = _ := by ring

lemma cor_sandwich_tendsto {x : ℕ → ℝ} {x0 : ℝ} {r ℓ S : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 x0))
    (hr : Tendsto r atTop (𝓝 1)) (hℓ : Tendsto ℓ atTop atTop)
    (hlo : ∀ n, Real.exp (-x n * r n - x n ^ 2 / (4 * ℓ n)) ≤ S n)
    (hhi : ∀ n, S n ≤ Real.exp (-x n * r n)) :
    Tendsto S atTop (𝓝 (Real.exp (-x0))) := by
  have h1 : Tendsto (fun n => -x n * r n) atTop (𝓝 (-x0)) := by simpa using hx.neg.mul hr
  have h2 : Tendsto (fun n => x n ^ 2 / (4 * ℓ n)) atTop (𝓝 0) := by
    have := (hx.pow 2).mul (tendsto_inv_atTop_zero.comp
      (hℓ.const_mul_atTop (by norm_num : (0:ℝ) < 4)))
    simpa [div_eq_mul_inv, Function.comp_def] using this
  have h3 : Tendsto (fun n => -x n * r n - x n ^ 2 / (4 * ℓ n)) atTop (𝓝 (-x0)) := by
    simpa using h1.sub h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ((Real.continuous_exp.tendsto _).comp h3)
    ((Real.continuous_exp.tendsto _).comp h1) hlo hhi

lemma cor_integral_eq_survival {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZm : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) {a : ℝ}
    (ha : 0 < a) (hb : ∀ x, 0 < x → μ.real {ω | x ≤ Z ω} ≤ Real.exp (-a * x)) :
    Integrable Z μ ∧ ∫ ω, Z ω ∂μ = ∫ x in Set.Ioi 0, μ.real {ω | x ≤ Z ω} := by
  have hlc := lintegral_eq_lintegral_meas_le μ (Eventually.of_forall hZ0) hZm.aemeasurable
  have hexp := exp_neg_integrableOn_Ioi 0 ha
  have hexpfin : ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (Real.exp (-a * x)) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hexp.aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.exp_pos _).le)).2 hexp
  have hfin : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ ≠ ∞ := by
    rw [hlc]
    refine ne_top_of_le_ne_top hexpfin (setLIntegral_mono' measurableSet_Ioi fun x hx => ?_)
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hb x hx)
  have hint := (lintegral_ofReal_ne_top_iff_integrable hZm.aestronglyMeasurable
    (Eventually.of_forall hZ0)).1 hfin
  exact ⟨hint, hint.integral_eq_integral_meas_le (Eventually.of_forall hZ0)⟩

lemma cor_mean_tendsto {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (Z : ∀ n, Ω n → ℝ) (hZm : ∀ n, Measurable (Z n))
    (hZ0 : ∀ n ω, 0 ≤ Z n ω)
    (hb : ∀ᶠ n in atTop, ∀ x, 0 < x → (μ n).real {ω | x ≤ Z n ω} ≤ Real.exp (-(1 / 2) * x))
    (hlim : ∀ x, 0 < x →
      Tendsto (fun n => (μ n).real {ω | x ≤ Z n ω}) atTop (𝓝 (Real.exp (-x)))) :
    Tendsto (fun n => ∫ ω, Z n ω ∂μ n) atTop (𝓝 1) := by
  have hF : ∀ᶠ n in atTop, ∫ ω, Z n ω ∂μ n = ∫ x in Set.Ioi 0, (μ n).real {ω | x ≤ Z n ω} :=
    hb.mono fun n hn =>
      (cor_integral_eq_survival (hZm n) (hZ0 n) (by norm_num : (0 : ℝ) < 1 / 2) hn).2
  have hT : Tendsto (fun n => ∫ x in Set.Ioi 0, (μ n).real {ω | x ≤ Z n ω}) atTop
      (𝓝 (∫ x in Set.Ioi 0, Real.exp (-x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => Real.exp (-(1 / 2) * x))
      ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun n => ?_
      refine (Antitone.measurable (fun x y hxy => ?_)).aestronglyMeasurable
      exact measureReal_mono (fun ω (hω : y ≤ Z n ω) => (le_trans hxy hω : x ≤ Z n ω))
        (measure_ne_top _ _)
    · filter_upwards [hb] with n hn
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact hn x hx
    · exact exp_neg_integrableOn_Ioi 0 (by norm_num)
    · rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun x hx => hlim x hx
  rw [integral_exp_neg_Ioi_zero] at hT
  exact hT.congr' (hF.mono fun n hn => hn.symm)

/--
Paper: Corollary 3.4.
The centered sandwich in the normalized variable `x = 2 t B_V`. -/
lemma cor_sandwich_x (hGC : Cited.GaussianLipschitzMGF) {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x)
    {ι' : Type} [Fintype ι'] (W : Finset (E ι')) [IsZeroOne W] :
    Real.exp (-x * ((∫ g, Y W g ∂gauss ι') / B W) - x ^ 2 / (4 * Real.log W.card)) ≤
        tailProb W 0 σ (σ * (x / (2 * B W))) ∧
      tailProb W 0 σ (σ * (x / (2 * B W))) ≤ Real.exp (-x * ((∫ g, Y W g ∂gauss ι') / B W)) := by
  classical
  have hB := B_pos W
  have hl := cor_log_card_pos W
  obtain ⟨h1, h2⟩ := centered_sandwich hGC hσ (by positivity : 0 ≤ x / (2 * B W)) W
  constructor
  · convert h1 using 2
    rw [cor_rho2_eq_B W]
    field_simp
    ring
  · convert h2 using 2
    field_simp

omit [IsZeroOne V] in
omit [DecidableEq ι] in
lemma cor_prob_scaled_eq (cbar : E ι) {σ b x : ℝ} (hσ : 0 < σ) (hb : 0 < b) :
    (gauss ι).real {g | x ≤ 2 * b / σ * rinf V (cbar + σ • g)} =
      tailProb V cbar σ (σ * (x / (2 * b))) := by
  classical
  unfold tailProb
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq]
  rw [show σ * (x / (2 * b)) = x / (2 * b / σ) by field_simp, div_le_iff₀ (by positivity),
    mul_comm]

omit [DecidableEq ι] in
/--
Paper: Corollary 2.3.
Positive-radius gap/radius ratios lie between the two Hamming parameters. -/
theorem gap_div_radius_bounds (hEC : EdgeCone V) {c : E ι} (hc : 0 < rinf V c) :
    hmin V ≤ gap V c / rinf V c ∧ gap V c / rinf V c ≤ hedge V :=
  ⟨(le_div_iff₀ hc).2 (hmin_mul_rinf_le_gap c),
    (div_le_iff₀ hc).2 (gap_le_hedge_mul_rinf hEC c)⟩

/--
Paper: (4.5).
The finite upper bound (4.5) of Corollary 4.2. -/
theorem near_neutral_bound {ι0 : Type} [Fintype ι0]
    (W : Finset (E ι0)) [IsZeroOne W] (hGC : Cited.GaussianLipschitzMGF) (cbar : E ι0)
    {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) :
    tailProb W cbar σ (σ / (2 * B W) * x) ≤
      Real.exp (-x / B W * ((∫ g, Y W g ∂gauss ι0) - costRange W cbar / σ)) := by
  classical
  have hB := B_pos W
  have hr : 0 ≤ σ * (x / (2 * B W)) := by positivity
  have hpos := tailProb_pos W 0 hσ (σ * (x / (2 * B W)))
  have hbase := (base_comparison W cbar hσ hr).2
  rw [div_le_iff₀ hpos] at hbase
  have hcenter := (cor_sandwich_x hGC hσ hx W).2
  have h := hbase.trans (mul_le_mul_of_nonneg_left hcenter (Real.exp_pos _).le)
  rw [← Real.exp_add] at h
  convert h using 1
  · congr 1
    ring
  · congr 1
    field_simp
    ring

/--
Paper: (4.7).
The finite width-normalized sandwich (4.7).
This statement has no asymptotic hypothesis. -/
theorem centered_margin_scaled {ι0 : Type} [Fintype ι0]
    (W : Finset (E ι0)) [IsZeroOne W] (hGC : Cited.GaussianLipschitzMGF) {σ x : ℝ}
    (hσ : 0 < σ) (hx : 0 ≤ x) :
    Real.exp (-x - rho2 W * x ^ 2 / (2 * (∫ g, Y W g ∂gauss ι0) ^ 2)) ≤
        tailProb W 0 σ (σ / (2 * ∫ g, Y W g ∂gauss ι0) * x) ∧
      tailProb W 0 σ (σ / (2 * ∫ g, Y W g ∂gauss ι0) * x) ≤ Real.exp (-x) := by
  classical
  have hm := integral_Y_pos W
  obtain ⟨hlo, hhi⟩ := centered_sandwich hGC hσ
    (by positivity : 0 ≤ x / (2 * ∫ g, Y W g ∂gauss ι0)) W
  constructor
  · convert hlo using 1
    · congr 1
      field_simp
      ring
    · congr 1
      ring
  · convert hhi using 1
    · congr 1
      ring
    · congr 1
      field_simp

section sequences

variable {κ : ℕ → Type} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
  (Vn : ∀ n, Finset (E (κ n))) [∀ n, IsZeroOne (Vn n)]

/--
Paper: Corollary 4.1.
The hypotheses of Corollary 4.1(ii): `|V_n| → ∞` and `𝔼 Y_n / B_n → 1`. -/
def ExtremalHyp : Prop :=
  Tendsto (fun n => (Vn n).card) atTop atTop ∧
    Tendsto (fun n => (∫ g, Y (Vn n) g ∂gauss (κ n)) / B (Vn n)) atTop (𝓝 1)

omit [∀ n, DecidableEq (κ n)] in
/--
Paper: Section 4.2.
Count growth and width tightness imply the weaker width-scaled limit hypothesis
in Section 4.2. No concentration hypothesis is needed. -/
theorem ExtremalHyp.rho_div_width (hV : ExtremalHyp Vn) :
    Tendsto (fun n => rho (Vn n) / ∫ g, Y (Vn n) g ∂gauss (κ n)) atTop (𝓝 0) := by
  classical
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hV.1)
  have hs := Real.tendsto_sqrt_atTop.comp (hl.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hi : Tendsto (fun n => 1 / Real.sqrt (2 * Real.log ((Vn n).card : ℝ)))
      atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds.div_atTop hs
  have h := hi.div hV.2 one_ne_zero
  rw [zero_div] at h
  refine h.congr fun n => ?_
  have hr := (rho_pos (Vn n)).ne'
  have hm := (integral_Y_pos (Vn n)).ne'
  have hs := (Real.sqrt_pos.2 (by linarith [cor_log_card_pos (Vn n)] :
    0 < 2 * Real.log ((Vn n).card : ℝ))).ne'
  dsimp
  unfold B
  field_simp

omit [∀ n, DecidableEq (κ n)] in
/--
Paper: Corollary 4.1.
**Corollary 4.1(ii)**, (4.1): at neutral base costs,
`-log ℙ[dist_∞(c) ≥ σt_n] ∼ 2 t_n B_n` whenever `ρ_n² t_n = o(B_n)`. -/
theorem centered_margin_rate (hGC : Cited.GaussianLipschitzMGF) (hV : ExtremalHyp Vn)
    (cbar : ∀ n, E (κ n)) (hc : ∀ n, cbar n ∈ (L (Vn n))ᗮ) {σ : ℝ} (hσ : 0 < σ)
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (hρ : Tendsto (fun n => rho2 (Vn n) * t n / B (Vn n)) atTop (𝓝 0)) :
    Tendsto (fun n => -Real.log (tailProb (Vn n) (cbar n) σ (σ * t n)) / (2 * t n * B (Vn n)))
      atTop (𝓝 1) := by
  classical
  obtain ⟨_, hratio⟩ := hV
  have key : ∀ n, (∫ g, Y (Vn n) g ∂gauss (κ n)) / B (Vn n) ≤
      -Real.log (tailProb (Vn n) (cbar n) σ (σ * t n)) / (2 * t n * B (Vn n)) ∧
      -Real.log (tailProb (Vn n) (cbar n) σ (σ * t n)) / (2 * t n * B (Vn n)) ≤
        (∫ g, Y (Vn n) g ∂gauss (κ n)) / B (Vn n) + rho2 (Vn n) * t n / B (Vn n) := by
    intro n
    have hB := B_pos (Vn n)
    have htn := ht n
    rw [tailProb_neutral (Vn n) (hc n)]
    obtain ⟨h1, h2⟩ := centered_sandwich hGC hσ (ht n).le (Vn n)
    have hSp := tailProb_pos (Vn n) 0 hσ (σ * t n)
    have l1 := Real.log_le_log hSp h2
    rw [Real.log_exp] at l1
    have l2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at l2
    constructor
    · rw [le_div_iff₀ (by positivity)]
      have e : (∫ g, Y (Vn n) g ∂gauss (κ n)) / B (Vn n) * (2 * t n * B (Vn n)) =
          2 * t n * ∫ g, Y (Vn n) g ∂gauss (κ n) := by field_simp
      linarith
    · rw [div_le_iff₀ (by positivity)]
      have e : ((∫ g, Y (Vn n) g ∂gauss (κ n)) / B (Vn n) + rho2 (Vn n) * t n / B (Vn n)) *
          (2 * t n * B (Vn n)) =
          2 * t n * (∫ g, Y (Vn n) g ∂gauss (κ n)) + 2 * rho2 (Vn n) * t n ^ 2 := by
        field_simp
      linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hratio (by simpa using hratio.add hρ)
    (fun n => (key n).1) (fun n => (key n).2)

omit [∀ n, DecidableEq (κ n)] in
/--
Paper: Corollary 4.1.
**Corollary 4.1(ii)**, (4.2): uniform convergence of the
survival function of `(2B_n/σ) dist_∞(c)` to `e^{-x}` (hence convergence in distribution
to a standard exponential). -/
theorem centered_margin_limit (hGC : Cited.GaussianLipschitzMGF) (hV : ExtremalHyp Vn)
    (cbar : ∀ n, E (κ n)) (hc : ∀ n, cbar n ∈ (L (Vn n))ᗮ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun n => ⨆ x ∈ Set.Ici (0 : ℝ),
        |(gauss (κ n)).real {g | x ≤ 2 * B (Vn n) / σ * rinf (Vn n) (cbar n + σ • g)} -
          Real.exp (-x)|) atTop (𝓝 0) := by
  classical
  obtain ⟨hcard, hratio⟩ := hV
  have hl : Tendsto (fun n => Real.log ((Vn n).card : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hbound : ∀ n, 1 / 2 ≤ (∫ g, Y (Vn n) g ∂gauss (κ n)) / B (Vn n) →
      ⨆ x ∈ Set.Ici (0 : ℝ),
        |(gauss (κ n)).real {g | x ≤ 2 * B (Vn n) / σ * rinf (Vn n) (cbar n + σ • g)} -
          Real.exp (-x)| ≤
        2 * |(∫ g, Y (Vn n) g ∂gauss (κ n)) / B (Vn n) - 1| + 4 / Real.log (Vn n).card := by
    intro n hrn
    have hl0 := cor_log_card_pos (Vn n)
    have hb0 : 0 ≤ 2 * |(∫ g, Y (Vn n) g ∂gauss (κ n)) / B (Vn n) - 1| +
        4 / Real.log (Vn n).card := by positivity
    refine Real.iSup_le (fun x => Real.iSup_le (fun hx => ?_) hb0) hb0
    rw [cor_prob_scaled_eq _ _ hσ (B_pos _), tailProb_neutral _ (hc n)]
    obtain ⟨h1, h2⟩ := cor_sandwich_x hGC hσ hx (Vn n)
    exact cor_exp_unif_bound hx hrn hl0 h1 h2
  have hev : ∀ᶠ n in atTop, 1 / 2 ≤ (∫ g, Y (Vn n) g ∂gauss (κ n)) / B (Vn n) :=
    hratio.eventually (le_mem_nhds (by norm_num))
  have hup : Tendsto (fun n => 2 * |(∫ g, Y (Vn n) g ∂gauss (κ n)) / B (Vn n) - 1| +
      4 / Real.log (Vn n).card) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => |(∫ g, Y (Vn n) g ∂gauss (κ n)) / B (Vn n) - 1|) atTop (𝓝 0) := by
      simpa using (hratio.sub_const 1).abs
    simpa using (h1.const_mul 2).add (tendsto_const_nhds.div_atTop hl)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun n => ?_) (hev.mono fun n hn => hbound n hn)
  exact Real.iSup_nonneg fun x => Real.iSup_nonneg fun _ => abs_nonneg _

omit [∀ n, DecidableEq (κ n)] in
/--
Paper: Corollary 3.4.
Common core of `centered_mean` and `near_neutral`. -/
lemma cor_near_neutral_aux (hGC : Cited.GaussianLipschitzMGF) (hV : ExtremalHyp Vn)
    (cbar : ∀ n, E (κ n)) {σ : ℝ} (hσ : 0 < σ)
    (hA : Tendsto (fun n => costRange (Vn n) (cbar n) / (σ * B (Vn n))) atTop (𝓝 0)) :
    (∀ x, 0 ≤ x → Tendsto (fun n => (gauss (κ n)).real
        {g | x ≤ 2 * B (Vn n) / σ * rinf (Vn n) (cbar n + σ • g)}) atTop (𝓝 (Real.exp (-x)))) ∧
      Tendsto (fun n => (∫ g, rinf (Vn n) (cbar n + σ • g) ∂gauss (κ n)) / (σ / (2 * B (Vn n))))
        atTop (𝓝 1) := by
  classical
  obtain ⟨hcard, hratio⟩ := hV
  have hl : Tendsto (fun n => Real.log ((Vn n).card : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hbounds : ∀ n x, 0 ≤ x →
      tailProb (Vn n) 0 σ (σ * (x / (2 * B (Vn n)))) ≤
        (gauss (κ n)).real {g | x ≤ 2 * B (Vn n) / σ * rinf (Vn n) (cbar n + σ • g)} ∧
      (gauss (κ n)).real {g | x ≤ 2 * B (Vn n) / σ * rinf (Vn n) (cbar n + σ • g)} ≤
        Real.exp (x * (costRange (Vn n) (cbar n) / (σ * B (Vn n)))) *
          tailProb (Vn n) 0 σ (σ * (x / (2 * B (Vn n)))) := by
    intro n x hx
    have hB := B_pos (Vn n)
    rw [cor_prob_scaled_eq _ _ hσ hB]
    have hT0 := tailProb_pos (Vn n) 0 hσ (σ * (x / (2 * B (Vn n))))
    obtain ⟨h1, h2⟩ := base_comparison (Vn n) (cbar n) hσ (r := σ * (x / (2 * B (Vn n))))
      (by positivity)
    constructor
    · rwa [le_div_iff₀ hT0, one_mul] at h1
    · rw [div_le_iff₀ hT0] at h2
      refine h2.trans (le_of_eq ?_)
      congr 2
      field_simp
  have hT0lim : ∀ x, 0 ≤ x → Tendsto (fun n => tailProb (Vn n) 0 σ (σ * (x / (2 * B (Vn n)))))
      atTop (𝓝 (Real.exp (-x))) := fun x hx =>
    cor_sandwich_tendsto tendsto_const_nhds hratio hl
      (S := fun n => tailProb (Vn n) 0 σ (σ * (x / (2 * B (Vn n)))))
      (fun n => (cor_sandwich_x hGC hσ hx (Vn n)).1) (fun n => (cor_sandwich_x hGC hσ hx (Vn n)).2)
  have hpt : ∀ x, 0 ≤ x → Tendsto (fun n => (gauss (κ n)).real
      {g | x ≤ 2 * B (Vn n) / σ * rinf (Vn n) (cbar n + σ • g)}) atTop (𝓝 (Real.exp (-x))) := by
    intro x hx
    have hup : Tendsto (fun n => Real.exp (x * (costRange (Vn n) (cbar n) / (σ * B (Vn n)))) *
        tailProb (Vn n) 0 σ (σ * (x / (2 * B (Vn n))))) atTop (𝓝 (Real.exp (-x))) := by
      have := ((Real.continuous_exp.tendsto _).comp (hA.const_mul x)).mul (hT0lim x hx)
      simpa [Function.comp_def] using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hT0lim x hx) hup
      (fun n => (hbounds n x hx).1) (fun n => (hbounds n x hx).2)
  refine ⟨hpt, ?_⟩
  have hev : ∀ᶠ n in atTop, 1 / 2 ≤ (∫ g, Y (Vn n) g ∂gauss (κ n)) / B (Vn n) -
      costRange (Vn n) (cbar n) / (σ * B (Vn n)) := by
    have := hratio.sub hA
    rw [sub_zero] at this
    exact this.eventually (le_mem_nhds (by norm_num))
  have hb : ∀ᶠ n in atTop, ∀ x : ℝ, 0 < x → (gauss (κ n)).real
      {g | x ≤ 2 * B (Vn n) / σ * rinf (Vn n) (cbar n + σ • g)} ≤ Real.exp (-(1 / 2) * x) := by
    filter_upwards [hev] with n hn x hx
    have h1 := (hbounds n x hx.le).2
    have h2 := (cor_sandwich_x hGC hσ hx.le (Vn n)).2
    generalize (∫ g, Y (Vn n) g ∂gauss (κ n)) / B (Vn n) = r at hn h2
    generalize costRange (Vn n) (cbar n) / (σ * B (Vn n)) = a at hn h1
    generalize tailProb (Vn n) 0 σ (σ * (x / (2 * B (Vn n)))) = T at h1 h2
    have h3 : Real.exp (x * a) * Real.exp (-x * r) ≤ Real.exp (-(1 / 2) * x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    calc _ ≤ Real.exp (x * a) * T := h1
      _ ≤ Real.exp (x * a) * Real.exp (-x * r) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ _ := h3
  have hZm : ∀ n, Measurable (fun g : E (κ n) => 2 * B (Vn n) / σ * rinf (Vn n) (cbar n + σ • g)) :=
    fun n => (continuous_const.mul ((continuous_rinf (V := Vn n)).comp (by fun_prop))).measurable
  have hZ0 : ∀ n (g : E (κ n)), 0 ≤ 2 * B (Vn n) / σ * rinf (Vn n) (cbar n + σ • g) :=
    fun n g => mul_nonneg (div_nonneg (mul_nonneg zero_le_two (B_pos (Vn n)).le) hσ.le)
      (distP_nonneg _ _)
  have hmean := cor_mean_tendsto (Ω := fun n => E (κ n)) (fun n => gauss (κ n))
    (fun n g => 2 * B (Vn n) / σ * rinf (Vn n) (cbar n + σ • g)) hZm hZ0 hb
    (fun x hx => hpt x hx.le)
  refine hmean.congr (fun n => ?_)
  have := B_pos (Vn n)
  rw [integral_const_mul]
  field_simp

omit [∀ n, DecidableEq (κ n)] in
/--
Paper: Corollary 4.1.
**Corollary 4.1(ii)**: `𝔼 dist_∞(c) ∼ σ/(2B_n)`. -/
theorem centered_mean (hGC : Cited.GaussianLipschitzMGF) (hV : ExtremalHyp Vn)
    (cbar : ∀ n, E (κ n)) (hc : ∀ n, cbar n ∈ (L (Vn n))ᗮ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun n => (∫ g, rinf (Vn n) (cbar n + σ • g) ∂gauss (κ n)) / (σ / (2 * B (Vn n))))
      atTop (𝓝 1) := by
  classical
  refine (cor_near_neutral_aux Vn hGC hV cbar hσ ?_).2
  simp [(costRange_eq_zero_iff _ _).2 (hc _)]

omit [(n : ℕ) → Fintype (κ n)] [∀ n, DecidableEq (κ n)] in
/--
Paper: Corollary 3.4.
The positive confidence root tends to `L_ε` along growing vertex counts. -/
theorem xeps_tendsto (hcard : Tendsto (fun n => (Vn n).card) atTop atTop) (ε : ℝ) :
    Tendsto (fun n => xeps (Vn n) ε) atTop (𝓝 (Leps ε)) := by
  classical
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have h := (cor_two_div_tendsto (L := Leps ε) hl).const_mul (Leps ε)
  rw [mul_one] at h
  exact h.congr (fun n => by dsimp [xeps, Function.comp_def]; ring)

/--
Paper: Section 4.2.
A multiplier greater than one strictly lowers the limiting confidence. -/
theorem enlarged_confidence_lt {ε k : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hk : 1 < k) :
    (1 - ε) ^ k < 1 - ε :=
  Real.rpow_lt_self_of_lt_one (by linarith) (by linarith) hk

omit [∀ n, DecidableEq (κ n)] in
/--
Paper: (4.6).
(4.6). -/
theorem fixed_confidence_sharpness (hGC : Cited.GaussianLipschitzMGF) (hV : ExtremalHyp Vn)
    {σ ε α : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε < 1) (hα : 0 < α) :
    Tendsto (fun n => ⨅ cbar : E (κ n), tailProb (Vn n) cbar σ (α * rbar (Vn n) σ ε)) atTop
      (𝓝 ((1 - ε) ^ α)) := by
  classical
  obtain ⟨hcard, hratio⟩ := hV
  have hl : Tendsto (fun n => Real.log ((Vn n).card : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hL := cor_Leps_pos hε hε1
  have hxe : Tendsto (fun n => xeps (Vn n) ε) atTop (𝓝 (Leps ε)) := by
    have h := (cor_two_div_tendsto (L := Leps ε) hl).const_mul (Leps ε)
    rw [mul_one] at h
    refine h.congr (fun n => ?_)
    unfold xeps
    ring
  have hx := hxe.const_mul α
  have hx0 : ∀ n, 0 ≤ α * xeps (Vn n) ε := fun n => by
    have := (xeps_spec (Vn n) hε hε1).1
    positivity
  have hS := cor_sandwich_tendsto hx hratio hl
    (S := fun n => tailProb (Vn n) 0 σ (σ * (α * xeps (Vn n) ε / (2 * B (Vn n)))))
    (fun n => (cor_sandwich_x hGC hσ (hx0 n) (Vn n)).1)
    (fun n => (cor_sandwich_x hGC hσ (hx0 n) (Vn n)).2)
  have hlim : Real.exp (-(α * Leps ε)) = (1 - ε) ^ α := by
    rw [Real.rpow_def_of_pos (by linarith)]
    unfold Leps
    ring_nf
  rw [← hlim]
  refine hS.congr (fun n => ?_)
  have hspec := xeps_spec (Vn n) hε hε1
  have hr : 0 < α * rbar (Vn n) σ ε := by
    rw [hspec.2.2 σ]
    have := hspec.1
    have := B_pos (Vn n)
    positivity
  have hleast := (extremal_base_i (Vn n) hσ hr).1
  change _ = sInf (Set.range _)
  rw [hleast.csInf_eq, hspec.2.2 σ]
  congr 1
  ring

omit [∀ n, DecidableEq (κ n)] in
/--
Paper: (4.6).
At every neutral base, the moving prescribed-confidence level has the same
limit as the attained minimum in (4.6). -/
theorem neutral_confidence_sharpness (hGC : Cited.GaussianLipschitzMGF)
    (hV : ExtremalHyp Vn) (cbar : ∀ n, E (κ n))
    (hc : ∀ n, cbar n ∈ (L (Vn n))ᗮ) {σ ε k : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε < 1) (hk : 0 < k) :
    Tendsto (fun n => tailProb (Vn n) (cbar n) σ (k * rbar (Vn n) σ ε))
      atTop (𝓝 ((1 - ε) ^ k)) := by
  classical
  refine (fixed_confidence_sharpness Vn hGC hV hσ hε hε1 hk).congr fun n => ?_
  have hs := xeps_spec (Vn n) hε hε1
  have hr : 0 < k * rbar (Vn n) σ ε := by
    rw [hs.2.2 σ]
    have := hs.1
    have := B_pos (Vn n)
    positivity
  change sInf (Set.range _) = _
  rw [(extremal_base_i (Vn n) hσ hr).1.csInf_eq, tailProb_neutral _ (hc n)]

omit [∀ n, DecidableEq (κ n)] in
/--
Paper: Corollary 3.4.
A multiplier greater than one eventually fails the prescribed confidence at
every neutral base, with an index independent of that base. -/
theorem enlarged_confidence_eventually_neutral (hGC : Cited.GaussianLipschitzMGF)
    (hV : ExtremalHyp Vn) {σ ε k : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε < 1)
    (hk : 1 < k) :
    ∀ᶠ n in atTop, ∀ cbar ∈ (L (Vn n))ᗮ,
      tailProb (Vn n) cbar σ (k * rbar (Vn n) σ ε) < 1 - ε := by
  classical
  have h := neutral_confidence_sharpness Vn hGC hV (fun _ => 0)
    (fun _ => Submodule.zero_mem _) hσ hε hε1 (by linarith : 0 < k)
  have hev := h.eventually (gt_mem_nhds (enlarged_confidence_lt hε hε1 hk))
  filter_upwards [hev] with n hn cbar hc
  rwa [tailProb_neutral _ hc]

omit [∀ n, DecidableEq (κ n)] in
/--
Paper: Section 4.2.
Along each nearly neutral sequence, moving prescribed-confidence levels have
the sharpness limit in Section 4.2. -/
theorem near_neutral_confidence_sharpness (hGC : Cited.GaussianLipschitzMGF)
    (hV : ExtremalHyp Vn) (cbar : ∀ n, E (κ n)) {σ ε k : ℝ} (hσ : 0 < σ)
    (hε : 0 < ε) (hε1 : ε < 1) (hk : 0 < k)
    (hA : Tendsto (fun n => costRange (Vn n) (cbar n) / (σ * B (Vn n))) atTop (𝓝 0)) :
    Tendsto (fun n => tailProb (Vn n) (cbar n) σ (k * rbar (Vn n) σ ε))
      atTop (𝓝 ((1 - ε) ^ k)) := by
  classical
  have hcenter := neutral_confidence_sharpness Vn hGC hV (fun _ => 0)
    (fun _ => Submodule.zero_mem _) hσ hε hε1 hk
  have hfac : Tendsto (fun n => Real.exp (2 * (k * rbar (Vn n) σ ε) *
      costRange (Vn n) (cbar n) / σ ^ 2)) atTop (𝓝 1) := by
    have h := ((xeps_tendsto Vn hV.1 ε).const_mul k).mul hA
    have he := (Real.continuous_exp.tendsto _).comp h
    simp only [mul_zero, Real.exp_zero] at he
    refine he.congr fun n => ?_
    dsimp
    congr 1
    rw [(xeps_spec (Vn n) hε hε1).2.2 σ]
    field_simp
  have hb : ∀ n, tailProb (Vn n) 0 σ (k * rbar (Vn n) σ ε) ≤
      tailProb (Vn n) (cbar n) σ (k * rbar (Vn n) σ ε) ∧
      tailProb (Vn n) (cbar n) σ (k * rbar (Vn n) σ ε) ≤
        Real.exp (2 * (k * rbar (Vn n) σ ε) * costRange (Vn n) (cbar n) / σ ^ 2) *
          tailProb (Vn n) 0 σ (k * rbar (Vn n) σ ε) := by
    intro n
    have hs := xeps_spec (Vn n) hε hε1
    have hr : 0 ≤ k * rbar (Vn n) σ ε := by
      rw [hs.2.2 σ]; have := hs.1; have := B_pos (Vn n); positivity
    have hp := tailProb_pos (Vn n) 0 hσ (k * rbar (Vn n) σ ε)
    obtain ⟨hlo, hhi⟩ := base_comparison (Vn n) (cbar n) hσ hr
    exact ⟨by rwa [one_le_div hp] at hlo, (div_le_iff₀ hp).1 hhi⟩
  have hup := hfac.mul hcenter
  rw [one_mul] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hcenter hup
    (fun n => (hb n).1) (fun n => (hb n).2)

omit [∀ n, DecidableEq (κ n)] in
/--
Paper: Corollary 3.4.
Every enlargement by a fixed factor greater than one eventually falls below
confidence `1-ε` along each nearly neutral sequence. -/
theorem enlarged_confidence_eventually_near_neutral (hGC : Cited.GaussianLipschitzMGF)
    (hV : ExtremalHyp Vn) (cbar : ∀ n, E (κ n)) {σ ε k : ℝ} (hσ : 0 < σ)
    (hε : 0 < ε) (hε1 : ε < 1) (hk : 1 < k)
    (hA : Tendsto (fun n => costRange (Vn n) (cbar n) / (σ * B (Vn n))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, tailProb (Vn n) (cbar n) σ (k * rbar (Vn n) σ ε) < 1 - ε := by
  classical
  exact (near_neutral_confidence_sharpness Vn hGC hV cbar hσ hε hε1 (by linarith) hA).eventually
    (gt_mem_nhds (enlarged_confidence_lt hε hε1 hk))

omit [∀ n, DecidableEq (κ n)] in
/--
Paper: (4.6).
Remark after (4.6): if `ρ_n / 𝔼 Y_n → 0`, then at neutral base
costs `(2 𝔼Y_n/σ) dist_∞(c)` has survival function converging to `e^{-x}`. -/
theorem width_scale_limit (hGC : Cited.GaussianLipschitzMGF)
    (hρ : Tendsto (fun n => rho (Vn n) / ∫ g, Y (Vn n) g ∂gauss (κ n)) atTop (𝓝 0))
    (cbar : ∀ n, E (κ n)) (hc : ∀ n, cbar n ∈ (L (Vn n))ᗮ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ}
    (hx : 0 ≤ x) :
    Tendsto (fun n => (gauss (κ n)).real
        {g | x ≤ 2 * (∫ g', Y (Vn n) g' ∂gauss (κ n)) / σ * rinf (Vn n) (cbar n + σ • g)})
      atTop (𝓝 (Real.exp (-x))) := by
  classical
  have hbounds : ∀ n, Real.exp (-x - x ^ 2 / 2 * (rho (Vn n) / ∫ g, Y (Vn n) g ∂gauss (κ n)) ^ 2)
      ≤ (gauss (κ n)).real
        {g | x ≤ 2 * (∫ g', Y (Vn n) g' ∂gauss (κ n)) / σ * rinf (Vn n) (cbar n + σ • g)} ∧
      (gauss (κ n)).real
        {g | x ≤ 2 * (∫ g', Y (Vn n) g' ∂gauss (κ n)) / σ * rinf (Vn n) (cbar n + σ • g)}
      ≤ Real.exp (-x) := by
    intro n
    have hm := integral_Y_pos (Vn n)
    rw [cor_prob_scaled_eq _ _ hσ hm, tailProb_neutral _ (hc n)]
    obtain ⟨h1, h2⟩ := centered_sandwich hGC hσ
      (by positivity : 0 ≤ x / (2 * ∫ g, Y (Vn n) g ∂gauss (κ n))) (Vn n)
    constructor
    · convert h1 using 2
      rw [div_pow, rho_sq]
      field_simp
      ring
    · convert h2 using 2
      field_simp
  have hlo : Tendsto (fun n => Real.exp (-x - x ^ 2 / 2 *
      (rho (Vn n) / ∫ g, Y (Vn n) g ∂gauss (κ n)) ^ 2)) atTop (𝓝 (Real.exp (-x))) := by
    have := (Real.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds (x := -x)).sub ((hρ.pow 2).const_mul (x ^ 2 / 2)))
    simpa [Function.comp_def] using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun n => (hbounds n).1) (fun n => (hbounds n).2)

omit [∀ n, DecidableEq (κ n)] in
/--
Paper: Section 4.2.
At the width-based level, multiplying by k gives limiting survival `(1-ε)^k`.
This is the width-level sharpness claim in Section 4.2. -/
theorem width_confidence_sharpness (hGC : Cited.GaussianLipschitzMGF)
    (hρ : Tendsto (fun n => rho (Vn n) / ∫ g, Y (Vn n) g ∂gauss (κ n)) atTop (𝓝 0))
    (cbar : ∀ n, E (κ n)) (hc : ∀ n, cbar n ∈ (L (Vn n))ᗮ) {σ ε k : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε < 1) (hk : 0 < k) :
    Tendsto (fun n => tailProb (Vn n) (cbar n) σ
      (σ * (k * Leps ε) / (2 * ∫ g, Y (Vn n) g ∂gauss (κ n))))
      atTop (𝓝 ((1 - ε) ^ k)) := by
  classical
  have h := width_scale_limit Vn hGC hρ cbar hc hσ
    (mul_nonneg hk.le (cor_Leps_pos hε hε1).le)
  have he : Real.exp (-(k * Leps ε)) = (1 - ε) ^ k := by
    rw [Real.rpow_def_of_pos (by linarith)]
    unfold Leps
    ring_nf
  rw [he] at h
  refine h.congr fun n => ?_
  rw [cor_prob_scaled_eq _ _ hσ (integral_Y_pos _)]
  congr 1
  ring

omit [∀ n, DecidableEq (κ n)] in
/--
Paper: Corollary 4.2.
**Corollary 4.2**: if `A_{V_n}(c̄_n) = o(σ B_n)`, the scaled radius has the
exponential limit and `𝔼 dist_∞(c̄_n + σg) ∼ σ/(2B_n)`. -/
theorem near_neutral (hGC : Cited.GaussianLipschitzMGF) (hV : ExtremalHyp Vn)
    (cbar : ∀ n, E (κ n)) {σ : ℝ} (hσ : 0 < σ)
    (hA : Tendsto (fun n => costRange (Vn n) (cbar n) / (σ * B (Vn n))) atTop (𝓝 0)) :
    (∀ x, 0 ≤ x → Tendsto (fun n => (gauss (κ n)).real
        {g | x ≤ 2 * B (Vn n) / σ * rinf (Vn n) (cbar n + σ • g)}) atTop (𝓝 (Real.exp (-x)))) ∧
      Tendsto (fun n => (∫ g, rinf (Vn n) (cbar n + σ • g) ∂gauss (κ n)) / (σ / (2 * B (Vn n))))
        atTop (𝓝 1) := by
  classical
  exact cor_near_neutral_aux Vn hGC hV cbar hσ hA

end sequences

/-! ### Assignment-problem instances of Corollary 4.1 -/

/--
Paper: Section 1.
Section 1 / Section 1.2: at `C̄ = 0`, the mean quadratic exactness threshold `𝔼
2dist_∞` is
asymptotic to `σ/√(N log N)` with `N = n²` (Mordant–Segers + concentration). -/
theorem assignment_mean_threshold (hGC : Cited.GaussianLipschitzMGF) (hMS : Cited.MordantSegers)
    {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun n : ℕ => (∫ g, 2 * rinf (perms (n + 2)) (σ • g) ∂gauss (Sq (n + 2))) /
      (σ / Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 * Real.log (((n + 2 : ℕ) : ℝ) ^ 2)))) atTop (𝓝 1) := by
  have hV : ExtremalHyp (fun n => perms (n + 2)) := by
    refine ⟨cor_card_perms_tendsto, hMS.congr (fun n => ?_)⟩
    simp only
    rw [B_perms]
  have h := centered_mean (fun n => perms (n + 2)) hGC hV (fun _ => 0)
    (fun _ => Submodule.zero_mem _) hσ
  simp only [zero_add] at h
  have h2 := h.mul (cor_B_perms_ratio.inv₀ one_ne_zero)
  rw [inv_one, mul_one] at h2
  refine h2.congr (fun n => ?_)
  have hB := B_pos (perms (n + 2))
  have hlog : 0 < Real.log (n + 2 : ℕ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
  have hm : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  rw [integral_const_mul, Real.log_pow,
    show Real.sqrt (((n + 2 : ℕ) : ℝ) ^ 2 * (((2 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ))) =
      ((n + 2 : ℕ) : ℝ) * Real.sqrt (2 * Real.log ((n + 2 : ℕ) : ℝ)) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le]; norm_num]
  have : 0 < Real.sqrt (2 * Real.log ((n + 2 : ℕ) : ℝ)) := Real.sqrt_pos.2 (by positivity)
  field_simp

/--
Paper: Corollary 3.4.
The two ordinary extremal hypotheses for the assignment family, conditional
on Mordant–Segers. This is the bridge used by the assignment limit applications. -/
theorem assignment_extremalHyp (hMS : Cited.MordantSegers) :
    ExtremalHyp (fun n => perms (n + 2)) :=
  ⟨cor_card_perms_tendsto, hMS.congr (fun _ => by rw [B_perms])⟩

/--
Paper: Corollary 3.5.
The assignment safe-scale implication following Corollary 3.5. -/
theorem assignment_safe_scale_order (t : ℕ → ℝ)
    (ht : Tendsto (fun n => t n * B (perms (n + 2))) atTop (𝓝 0)) :
    Tendsto (fun n => t n * ((n + 2 : ℕ) * Real.sqrt (2 * Real.log (n + 2 : ℕ))))
      atTop (𝓝 0) := by
  have h := ht.div cor_B_perms_ratio one_ne_zero
  rw [zero_div] at h
  refine h.congr fun n => ?_
  have hb := (B_pos (perms (n + 2))).ne'
  have hn : (0 : ℝ) < (n + 2 : ℕ) := by positivity
  have hl : 0 < Real.log (n + 2 : ℕ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
  have hs : Real.sqrt (2 * Real.log (n + 2 : ℕ)) ≠ 0 := by positivity
  dsimp only [Pi.div_apply]
  field_simp

instance cor_fact_two_le_card_fin (d : ℕ) : Fact (2 ≤ Fintype.card (Fin (d + 2))) := ⟨by simp⟩

/--
Paper: Table 1.
The coordinate-vector circumsphere radius tends to one. -/
theorem rho_coordVecs_tendsto :
    Tendsto (fun d : ℕ => rho (coordVecs (Fin (d + 2)))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun d : ℕ => 1 / ((d + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have h := (Real.continuous_sqrt.tendsto _).comp
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
  simp only [sub_zero, Real.sqrt_one] at h
  refine h.congr (fun d => ?_)
  simp only [Function.comp_apply, rho, rho2_coordVecs, Fintype.card_fin]

/--
Paper: Table 1.
The B_V asymptotic in the coordinate-vector row of Table 1.
This geometric calculation needs no expected-maximum asymptotic hypothesis. -/
theorem B_coordVecs_asymp :
    Tendsto (fun d : ℕ => B (coordVecs (Fin (d + 2))) /
      Real.sqrt (2 * Real.log (d + 2 : ℕ))) atTop (𝓝 1) := by
  refine rho_coordVecs_tendsto.congr fun d => ?_
  have hl : 0 < Real.log (d + 2 : ℕ) := Real.log_pos
    (by exact_mod_cast (by omega : 1 < d + 2))
  have hs : Real.sqrt (2 * Real.log (d + 2 : ℕ)) ≠ 0 := by positivity
  rw [B, coordVecs_card, Fintype.card_fin, mul_div_cancel_right₀ _ hs]

/--
Paper: Section 4.2.
For the cube, `ρ_d / 𝔼 Y → 0`, so the width-scaled limit law applies. -/
theorem cube_rho_div_width :
    Tendsto (fun d : ℕ =>
      rho (cube (Fin (d + 1))) / ∫ g, Y (cube (Fin (d + 1))) g ∂gauss (Fin (d + 1)))
      atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => Real.sqrt (2 * Real.pi) / 2 / Real.sqrt ((d + 1 : ℕ) : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  refine h.congr (fun d => ?_)
  rw [integral_Y_cube, rho, rho2_cube]
  simp only [Fintype.card_fin]
  have hd : (0:ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hs : Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt ((d + 1 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) :=
    Real.mul_self_sqrt hd.le
  have hs0 : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hd
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpi : 0 < Real.sqrt (2 * Real.pi) := by positivity
  rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4), h4]
  field_simp
  linear_combination -hs

/--
Paper: Section 4.2.
Vertex-count growth for positive-dimensional cubes. -/
theorem cube_card_tendsto :
    Tendsto (fun d : ℕ => (cube (Fin (d + 1))).card) atTop atTop := by
  apply tendsto_atTop_mono (fun d => ?_) (tendsto_add_atTop_nat 1)
  rw [card_cube, Fintype.card_fin]
  exact (show d + 1 < 2 ^ (d + 1) from Nat.lt_two_pow_self).le

/--
Paper: Section 4.2.
The ratio in Section 4.2 is prescribed-confidence level divided by
width-based level. Its limit is exactly the cube width ratio. -/
theorem cube_confidence_level_ratio {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun d : ℕ => rbar (cube (Fin (d + 1))) σ ε /
      (σ * Leps ε / (2 * ∫ g, Y (cube (Fin (d + 1))) g ∂gauss (Fin (d + 1)))))
      atTop (𝓝 (1 / Real.sqrt (Real.pi * Real.log 2))) := by
  have h := (rbar_asymp (fun d => cube (Fin (d + 1))) cube_card_tendsto hσ hε hε1).mul_const
    (1 / Real.sqrt (Real.pi * Real.log 2))
  rw [one_mul] at h
  refine h.congr fun d => ?_
  rw [← integral_Y_div_B_cube (ι := Fin (d + 1))]
  have hb := (B_pos (cube (Fin (d + 1)))).ne'
  have hm := (integral_Y_pos (cube (Fin (d + 1)))).ne'
  have hL := (cor_Leps_pos hε hε1).ne'
  field_simp

end StabilityRadius
