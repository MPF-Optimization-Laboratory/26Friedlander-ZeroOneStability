import StabilityRadius.Regularization

/-!
# Assignment geometry and width bound

Defines permutation and additive matrices, characterizes neutral base costs,
and computes the Hamming parameters, center, squared radius and width bound.
The width-bound asymptotic follows from Stirling's formula. These results support
Table 1 and the assignment applications. The expected-optimum input is
in `Cited/Assignment.lean`.
-/
open scoped RealInnerProductSpace ENNReal
open Finset Filter Topology

noncomputable section

namespace StabilityRadius

variable {n : ℕ}

/--
Paper: Section 2.1.
Index set of `n × n` matrices. -/
abbrev Sq (n : ℕ) := Fin n × Fin n

/--
Paper: Section 2.1.
The permutation matrix `P_π`, `(P_π)_{i, π(i)} = 1`. -/
def permMat (π : Equiv.Perm (Fin n)) : E (Sq n) :=
  WithLp.toLp 2 (fun ij => if π ij.1 = ij.2 then (1 : ℝ) else 0)

/--
Paper: Section 2.1.
The vertex set of the assignment problem. -/
def perms (n : ℕ) : Finset (E (Sq n)) := (Finset.univ : Finset (Equiv.Perm (Fin n))).image permMat

/--
Paper: Section 2.1.
The additive matrix `a ⊕ b`, `(a ⊕ b)_{ij} = a_i + b_j`. -/
def oplus (a b : Fin n → ℝ) : E (Sq n) := WithLp.toLp 2 (fun ij => a ij.1 + b ij.2)

/--
Paper: Section 2.1.
The barycenter `J = (1/n) 𝟙𝟙ᵀ` of the Birkhoff polytope. -/
def Jmat (n : ℕ) : E (Sq n) := WithLp.toLp 2 (fun _ => (1 / n : ℝ))

/--
Paper: Section 2.1.
`k(π, τ)`: the number of rows in which `π` and `τ` differ. -/
def rowsDiff (π τ : Equiv.Perm (Fin n)) : ℕ := (Finset.univ.filter fun i => π i ≠ τ i).card

@[simp] lemma permMat_apply (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMat π (i, j) = if π i = j then 1 else 0 := rfl

@[simp] lemma oplus_apply (a b : Fin n → ℝ) (i j : Fin n) :
    oplus a b (i, j) = a i + b j := rfl

@[simp] lemma Jmat_apply (ij : Sq n) : Jmat n ij = 1 / n := rfl

lemma mem_perms {x : E (Sq n)} : x ∈ perms n ↔ ∃ π, permMat π = x := by
  simp [perms]

lemma permMat_mem (π : Equiv.Perm (Fin n)) : permMat π ∈ perms n := mem_perms.2 ⟨π, rfl⟩

/--
Paper: Section 2.1.
`⟪C, P_π⟫ = ∑_i C_{i, π(i)}`. -/
lemma inner_permMat (C : E (Sq n)) (π : Equiv.Perm (Fin n)) :
    ⟪C, permMat π⟫ = ∑ i, C (i, π i) := by
  rw [inner_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [permMat_apply, mul_ite]

lemma l1_permMat (π : Equiv.Perm (Fin n)) : l1 (permMat π) = n := by
  have h : ∀ i j, |(permMat π) (i, j)| = if π i = j then 1 else 0 := by
    intro i j; simp only [permMat_apply]; split_ifs <;> simp
  simp only [l1]
  rw [Fintype.sum_prod_type,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j]
  simp

theorem permMat_injective : Function.Injective (permMat (n := n)) := by
  intro π τ h
  refine Equiv.ext fun i => ?_
  have := congrArg (fun x : E (Sq n) => x (i, π i)) h
  simp only [permMat_apply, ite_true] at this
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at this
  norm_num at this

/--
Paper: Section 2.1.
`|V| = n!`. -/
theorem card_perms : (perms n).card = n.factorial := by
  rw [perms, Finset.card_image_of_injective _ permMat_injective, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

instance isZeroOne_perms [Fact (2 ≤ n)] : IsZeroOne (perms n) where
  binary := by
    intro v hv ij
    obtain ⟨π, rfl⟩ := mem_perms.1 hv
    obtain ⟨i, j⟩ := ij
    simp only [permMat_apply]
    split_ifs <;> simp
  two_le_card := by
    rw [card_perms]
    exact (Fact.out : 2 ≤ n).trans (Nat.self_le_factorial n)

/--
Paper: Section 2.1.
`k(π, π σ) = |supp σ|`. -/
lemma rowsDiff_mul_right (π σ : Equiv.Perm (Fin n)) : rowsDiff π (π * σ) = σ.support.card := by
  simp only [rowsDiff, Equiv.Perm.support]
  congr 1
  ext i
  simp [Equiv.Perm.mul_apply, eq_comm]

lemma rowsDiff_eq_card_support (π τ : Equiv.Perm (Fin n)) :
    rowsDiff π τ = (π⁻¹ * τ).support.card := by
  conv_lhs => rw [show τ = π * (π⁻¹ * τ) by group]
  exact rowsDiff_mul_right _ _

/--
Paper: Section 2.1.
`h(P_π, P_τ) = 2 k(π, τ)`. -/
theorem hamming_permMat (π τ : Equiv.Perm (Fin n)) :
    hamming (permMat π) (permMat τ) = 2 * rowsDiff π τ := by
  simp only [hamming, l1]
  rw [Fintype.sum_prod_type]
  have hrow : ∀ i : Fin n, ∑ j, |(permMat π - permMat τ) (i, j)| =
      2 * (if π i ≠ τ i then 1 else 0) := by
    intro i
    simp only [PiLp.sub_apply, permMat_apply]
    by_cases h : π i = τ i
    · simp [h]
    · have : ∀ j : Fin n, |(if π i = j then (1 : ℝ) else 0) - (if τ i = j then 1 else 0)| =
          (if π i = j then 1 else 0) + (if τ i = j then 1 else 0) := by
        intro j
        by_cases h1 : π i = j <;> by_cases h2 : τ i = j
        · exact absurd (h1.trans h2.symm) h
        all_goals simp [h1, h2]
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
      simp [h]
      norm_num
  rw [Finset.sum_congr rfl fun i _ => hrow i, ← Finset.mul_sum, Finset.sum_boole]
  simp [rowsDiff]

/--
Paper: Section 2.1.
Two distinct permutations differ in at least two rows and at most `n`. -/
theorem two_le_rowsDiff {π τ : Equiv.Perm (Fin n)} (h : π ≠ τ) :
    2 ≤ rowsDiff π τ ∧ rowsDiff π τ ≤ n := by
  constructor
  · rw [rowsDiff_eq_card_support]
    have h1 : π⁻¹ * τ ≠ 1 := by
      intro h'; apply h
      have := congrArg (π * ·) h'
      simpa using this.symm
    have h2 := Equiv.Perm.card_support_ne_one (π⁻¹ * τ)
    have h3 : (π⁻¹ * τ).support.card ≠ 0 := by
      rw [Ne, Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff]; exact h1
    omega
  · calc rowsDiff π τ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp

lemma hamming_perms_le {v w : E (Sq n)} (hv : v ∈ perms n) (hw : w ∈ perms n) :
    hamming v w ≤ 2 * n := by
  obtain ⟨π, rfl⟩ := mem_perms.1 hv
  obtain ⟨τ, rfl⟩ := mem_perms.1 hw
  rw [hamming_permMat]
  by_cases h : π = τ
  · subst h; simp [rowsDiff]
  · have := (two_le_rowsDiff h).2
    have : (rowsDiff π τ : ℝ) ≤ n := by exact_mod_cast this
    linarith

lemma four_le_hamming_perms {v w : E (Sq n)} (hv : v ∈ perms n) (hw : w ∈ perms n)
    (hne : v ≠ w) : 4 ≤ hamming v w := by
  obtain ⟨π, rfl⟩ := mem_perms.1 hv
  obtain ⟨τ, rfl⟩ := mem_perms.1 hw
  rw [hamming_permMat]
  have := (two_le_rowsDiff (fun (h : π = τ) => hne (by rw [h]))).1
  have : (2 : ℝ) ≤ rowsDiff π τ := by exact_mod_cast this
  linarith

lemma hamming_permMat_mul (π σ : Equiv.Perm (Fin n)) :
    hamming (permMat π) (permMat (π * σ)) = 2 * σ.support.card := by
  rw [hamming_permMat, rowsDiff_mul_right]

/--
Paper: Section 2.1.
General adjacency: `P_π` and `P_τ` are adjacent whenever `π⁻¹τ` is a cycle. The exposing
cost is `0` on `supp P_π ∪ supp P_τ` and `1` elsewhere. -/
theorem adjacent_of_isCycle' {π τ : Equiv.Perm (Fin n)} (hc : (π⁻¹ * τ).IsCycle) :
    Adjacent (perms n) (permMat π) (permMat τ) := by
  set σ := π⁻¹ * τ with hσ
  let b : E (Sq n) :=
    WithLp.toLp 2 (fun ij => if π ij.1 = ij.2 ∨ τ ij.1 = ij.2 then (0 : ℝ) else 1)
  have hb : ∀ ρ : Equiv.Perm (Fin n),
      ⟪b, permMat ρ⟫ = ∑ i, if π i = ρ i ∨ τ i = ρ i then (0 : ℝ) else 1 := by
    intro ρ; rw [inner_permMat]
  have hterm : ∀ (ρ : Equiv.Perm (Fin n)) (i : Fin n),
      0 ≤ (if π i = ρ i ∨ τ i = ρ i then (0 : ℝ) else 1) := by
    intro ρ i; split_ifs <;> norm_num
  have hnn : ∀ ρ : Equiv.Perm (Fin n), 0 ≤ ⟪b, permMat ρ⟫ := fun ρ => by
    rw [hb]; exact Finset.sum_nonneg fun i _ => hterm ρ i
  have hzero : ∀ ρ : Equiv.Perm (Fin n), ⟪b, permMat ρ⟫ = 0 ↔ ∀ i, π i = ρ i ∨ τ i = ρ i := by
    intro ρ
    rw [hb, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm ρ i]
    refine ⟨fun h i => ?_, fun h i _ => by simp [h i]⟩
    have := h i (Finset.mem_univ _)
    by_contra hc'
    rw [ite_eq_right hc'] at this
    norm_num at this
  have key : ∀ ρ : Equiv.Perm (Fin n), (∀ i, π i = ρ i ∨ τ i = ρ i) → ρ = π ∨ ρ = τ := by
    intro ρ hρ
    set α := π⁻¹ * ρ with hαdef
    have hα : ∀ i, α i = i ∨ α i = σ i := by
      intro i
      rcases hρ i with h | h
      · left; simp [α, Equiv.Perm.mul_apply, ← h]
      · right; simp [α, σ, Equiv.Perm.mul_apply, h]
    have hρα : ρ = π * α := by simp [α]
    by_cases hfix : ∀ i, α i = i
    · left
      have : α = 1 := Equiv.ext hfix
      rw [hρα, this, mul_one]
    · right
      push Not at hfix
      obtain ⟨i₁, hi₁⟩ := hfix
      have h1 : α i₁ = σ i₁ := (hα i₁).resolve_left hi₁
      have hs1 : σ i₁ ≠ i₁ := h1 ▸ hi₁
      have hall : ∀ k : ℕ, α ((σ ^ k) i₁) = σ ((σ ^ k) i₁) := by
        intro k
        induction k with
        | zero => simpa using h1
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases hα (σ ((σ ^ k) i₁)) with h | h
          · exfalso
            have e : (σ ^ k) i₁ = σ ((σ ^ k) i₁) := α.injective (ih.trans h.symm)
            have hm : (σ ^ k) i₁ ∈ σ.support :=
              Equiv.Perm.pow_apply_mem_support.2 (Equiv.Perm.mem_support.2 hs1)
            exact (Equiv.Perm.mem_support.1 hm) e.symm
          · exact h
      have hασ : α = σ := by
        refine Equiv.ext fun i => ?_
        by_cases hi : σ i = i
        · rcases hα i with h | h
          · rw [h, hi]
          · exact h
        · obtain ⟨k, hk⟩ := hc.exists_pow_eq hs1 hi
          rw [← hk]; exact hall k
      rw [hρα, hασ, hσ, mul_inv_cancel_left]
  refine ⟨permMat_mem π, permMat_mem τ, fun h => hc.ne_one ?_, b, ?_⟩
  · rw [hσ, permMat_injective h, inv_mul_cancel]
  intro x hx
  obtain ⟨ρ, rfl⟩ := mem_perms.1 hx
  have hπ : ⟪b, permMat π⟫ = 0 := (hzero π).2 fun i => Or.inl rfl
  have hτ : ⟪b, permMat τ⟫ = 0 := (hzero τ).2 fun i => Or.inr rfl
  constructor
  · intro hopt
    have : ⟪b, permMat ρ⟫ ≤ 0 := hπ ▸ hopt.2 _ (permMat_mem π)
    rcases key ρ ((hzero ρ).1 (le_antisymm this (hnn ρ))) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h
    have h0 : ⟪b, permMat ρ⟫ = 0 := by rcases h with h | h <;> rw [h] <;> assumption
    refine ⟨hx, fun w hw => ?_⟩
    obtain ⟨ρ', rfl⟩ := mem_perms.1 hw
    rw [h0]; exact hnn ρ'

section

variable [Fact (2 ≤ n)]

lemma two_le : 2 ≤ n := Fact.out

/--
Paper: Section 2.1.
`h̲ = 4`. -/
theorem hmin_perms : hmin (perms n) = 4 := by
  have h2 : 2 ≤ n := two_le
  set a : Fin n := ⟨0, by omega⟩
  set b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hpair : (permMat 1, permMat (Equiv.swap a b)) ∈ (perms n).offDiag := by
    refine Finset.mem_offDiag.2 ⟨permMat_mem _, permMat_mem _, fun h => ?_⟩
    have := permMat_injective h
    exact hab (Equiv.swap_eq_one_iff.1 this.symm)
  have hval : hamming (permMat 1) (permMat (Equiv.swap a b)) = 4 := by
    have := hamming_permMat_mul 1 (Equiv.swap a b)
    rw [one_mul, Equiv.Perm.card_support_swap hab] at this
    rw [this]; norm_num
  unfold hmin
  rw [dite_eq_left ⟨_, hpair⟩]
  apply le_antisymm
  · exact (Finset.inf'_le _ hpair).trans_eq hval
  · refine Finset.le_inf' _ _ fun p hp => ?_
    obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.1 hp
    exact four_le_hamming_perms hp1 hp2 hne

lemma hamming_one_finRotate :
    hamming (permMat (1 : Equiv.Perm (Fin n))) (permMat (finRotate n)) = 2 * n := by
  have := hamming_permMat_mul 1 (finRotate n)
  rw [one_mul, support_finRotate_of_le two_le] at this
  rw [this]; simp

/--
Paper: Corollary 2.3.
The largest Hamming distance is `2n`. -/
theorem hmax_perms : hmax (perms n) = 2 * n := by
  have hpair : (permMat 1, permMat (finRotate n)) ∈ (perms n).offDiag := by
    refine Finset.mem_offDiag.2 ⟨permMat_mem _, permMat_mem _, fun h => ?_⟩
    have := permMat_injective h
    exact (isCycle_finRotate_of_le two_le).ne_one this.symm
  unfold hmax
  rw [dite_eq_left ⟨_, hpair⟩]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun p hp => ?_
    obtain ⟨hp1, hp2, _⟩ := Finset.mem_offDiag.1 hp
    exact hamming_perms_le hp1 hp2
  · rw [← hamming_one_finRotate]
    exact Finset.le_sup' (f := fun p : E (Sq n) × E (Sq n) => hamming p.1 p.2) hpair

/--
Paper: Section 2.1.
`h̄ = 2n`. -/
theorem hedge_perms : hedge (perms n) = 2 * n := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨(permMat 1, permMat (finRotate n)), ?_, hamming_one_finRotate⟩, ?_⟩
  · change Adjacent _ _ _
    exact adjacent_of_isCycle' (by simpa using isCycle_finRotate_of_le two_le)
  · rintro x ⟨p, hp, rfl⟩
    exact hamming_perms_le hp.1 hp.2.1

/--
Paper: Section 1.
Section 1: for the assignment problem `4 dist_∞(C) ≤ Δ(C) ≤ 2n dist_∞(C)` (no cited input
needed: the largest vertex and edge Hamming distances are both `2n`). -/
theorem assignment_cone_distance_bounds (C : E (Sq n)) :
    4 * rinf (perms n) C ≤ gap (perms n) C ∧ gap (perms n) C ≤ 2 * n * rinf (perms n) C := by
  constructor
  · have := hmin_mul_rinf_le_gap (V := perms n) C
    rwa [hmin_perms] at this
  · have := gap_le_hmax_mul_rinf (V := perms n) C
    rwa [hmax_perms] at this

lemma inner_oplus_permMat (a b : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    ⟪oplus a b, permMat π⟫ = ∑ i, a i + ∑ j, b j := by
  rw [inner_permMat]
  simp only [oplus_apply, Finset.sum_add_distrib]
  congr 1
  exact Equiv.sum_comp π b

lemma inner_oplus_J (hn : n ≠ 0) (a b : Fin n → ℝ) :
    ⟪oplus a b, Jmat n⟫ = ∑ i, a i + ∑ j, b j := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [inner_eq_sum, Fintype.sum_prod_type]
  simp only [oplus_apply, Jmat_apply, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  field_simp

lemma norm_permMat_sub_J_sq (hn : n ≠ 0) (π : Equiv.Perm (Fin n)) :
    ‖permMat π - Jmat n‖ ^ 2 = n - 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hrow : ∀ i, ∑ j, ‖(permMat π - Jmat n) (i, j)‖ ^ 2 = 1 - 1 / n := by
    intro i
    have : ∀ j, ‖(permMat π - Jmat n) (i, j)‖ ^ 2 =
        (1 / (n : ℝ)) ^ 2 + (if π i = j then (1 : ℝ) - 2 / n else 0) := by
      intro j
      simp only [PiLp.sub_apply, permMat_apply, Jmat_apply, Real.norm_eq_abs, sq_abs]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun i _ => hrow i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/--
Paper: Section 2.1.
The neutral base costs are the additive ones: `C ∈ L^⊥ ↔ C = a ⊕ b`. -/
theorem mem_orth_perms_iff (C : E (Sq n)) :
    C ∈ (L (perms n))ᗮ ↔ ∃ a b : Fin n → ℝ, C = oplus a b := by
  rw [mem_orth_iff_equal_vertex_costs]
  constructor
  · intro h
    have h2 : 2 ≤ n := two_le
    set o : Fin n := ⟨0, by omega⟩
    refine ⟨fun i => C (i, o), fun j => C (o, j) - C (o, o), ?_⟩
    refine PiLp.ext fun ij => ?_
    obtain ⟨i, j⟩ := ij
    simp only [oplus_apply]
    by_cases hi : i = o
    · rw [hi]; ring
    by_cases hj : j = o
    · rw [hj]; ring
    set π : Equiv.Perm (Fin n) := Equiv.swap i j
    set τ : Equiv.Perm (Fin n) := π * Equiv.swap i o
    have e1 : π i = j := Equiv.swap_apply_left _ _
    have e2 : π o = o := Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)
    have e3 : τ i = o := by simp [τ, Equiv.Perm.mul_apply, e2]
    have e4 : τ o = j := by simp [τ, Equiv.Perm.mul_apply, e1]
    have heq := h _ (permMat_mem π) _ (permMat_mem τ)
    rw [inner_permMat, inner_permMat, ← sub_eq_zero, ← Finset.sum_sub_distrib,
      Fintype.sum_eq_add i o hi] at heq
    · rw [e1, e2, e3, e4] at heq
      linarith
    · rintro k ⟨hki, hko⟩
      simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hko]
  · rintro ⟨a, b, rfl⟩ v hv w hw
    obtain ⟨π, rfl⟩ := mem_perms.1 hv
    obtain ⟨τ, rfl⟩ := mem_perms.1 hw
    rw [inner_oplus_permMat, inner_oplus_permMat]

/--
Paper: Section 2.1.
`z = J`. -/
theorem center_perms : center (perms n) = Jmat n := by
  have hn : n ≠ 0 := by have := (two_le (n := n)); omega
  have h1 : Jmat n - center (perms n) ∈ (L (perms n))ᗮ := by
    apply sub_center_mem_orth_of_equidistant
    intro v hv w hw
    obtain ⟨π, rfl⟩ := mem_perms.1 hv
    obtain ⟨τ, rfl⟩ := mem_perms.1 hw
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      norm_permMat_sub_J_sq hn, norm_permMat_sub_J_sq hn]
  have h2 : Jmat n - center (perms n) ∈ L (perms n) := by
    have hJ : Jmat n - permMat 1 ∈ L (perms n) := by
      rw [← Submodule.orthogonal_orthogonal (L (perms n)), Submodule.mem_orthogonal]
      intro u hu
      obtain ⟨a, b, rfl⟩ := (mem_orth_perms_iff u).1 hu
      rw [inner_sub_right, inner_oplus_J hn, inner_oplus_permMat, sub_self]
    have hz := center_sub_mem_L (V := perms n) (permMat_mem 1)
    have : Jmat n - center (perms n) =
        (Jmat n - permMat 1) - (center (perms n) - permMat 1) := by abel
    rw [this]
    exact Submodule.sub_mem _ hJ hz
  have := Submodule.inner_right_of_mem_orthogonal h2 h1
  rw [inner_self_eq_zero, sub_eq_zero] at this
  exact this.symm

/--
Paper: Section 2.1.
`ρ² = n - 1`. -/
theorem rho2_perms : rho2 (perms n) = n - 1 := by
  have hn : n ≠ 0 := by have := (two_le (n := n)); omega
  rw [← norm_sub_center_sq (V := perms n) (permMat_mem 1), center_perms,
    norm_permMat_sub_J_sq hn]

/--
Paper: (3.7).
`B_n = √(2(n-1) log n!)`. -/
theorem B_perms : B (perms n) = Real.sqrt (2 * (n - 1) * Real.log n.factorial) := by
  have h : (0 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (two_le (n := n))
    linarith
  simp only [B, rho, rho2_perms, card_perms]
  rw [← Real.sqrt_mul h]
  congr 1
  ring

/--
Paper: Section 2.1.
Every vertex has `n` ones, so `0 ∈ z + L^⊥` and the regularizer is `½ μ ‖X‖_F²`. -/
theorem isSolution_regObj_zero_perms {C : E (Sq n)} {μ : ℝ} (v : E (Sq n)) :
    IsSolution (regObj C 0 μ) (P (perms n)) v ↔
      IsSolution (regObj C (center (perms n)) μ) (P (perms n)) v :=
  isSolution_regObj_center_shift (zero_mem_center_add_orth_iff.2 ⟨n, fun v hv => by
    obtain ⟨π, rfl⟩ := mem_perms.1 hv
    exact l1_permMat π⟩) v

end

lemma log_factorial_bounds (n : ℕ) :
    n * Real.log n - n ≤ Real.log n.factorial ∧ Real.log n.factorial ≤ n * Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  constructor
  · have h := Real.pow_div_factorial_le_exp _ hn'.le n
    rw [div_le_iff₀ hf] at h
    have := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at this
    linarith
  · have h : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have := Real.log_le_log hf h
    rwa [Real.log_pow] at this

/--
Paper: (3.7).
`B_n ∼ n √(2 log n)` (Stirling). -/
theorem B_perms_asymp :
    Tendsto (fun n : ℕ => Real.sqrt (2 * (n - 1) * Real.log n.factorial) /
      (n * Real.sqrt (2 * Real.log n))) atTop (𝓝 1) := by
  have hA : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / n) atTop (𝓝 1) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    simp only [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                             linarith
    field_simp
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hB : Tendsto (fun n : ℕ => Real.log n.factorial / (n * Real.log n)) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n : ℕ => 1 - 1 / Real.log n) atTop (𝓝 1) := by
      have := hlog.inv_tendsto_atTop.const_sub 1
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hl : 0 < Real.log n := Real.log_pos (by linarith)
      have hn0 : (0 : ℝ) < n := by linarith
      rw [le_div_iff₀ (by positivity)]
      have := (log_factorial_bounds n).1
      have e : (1 - 1 / Real.log n) * (n * Real.log n) = n * Real.log n - n := by
        field_simp
      linarith
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hl : 0 < Real.log n := Real.log_pos (by linarith)
      have hn0 : (0 : ℝ) < n := by linarith
      rw [div_le_one (by positivity)]
      exact (log_factorial_bounds n).2
  have hprod := (hA.mul hB).sqrt
  simp only [mul_one, Real.sqrt_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 ≤ Real.log n.factorial :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n))
  have hA0 : 0 ≤ ((n : ℝ) - 1) / n * (Real.log n.factorial / (n * Real.log n)) := by
    apply mul_nonneg
    · apply div_nonneg <;> linarith
    · positivity
  have hden : (n : ℝ) * Real.sqrt (2 * Real.log n) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  calc Real.sqrt (((n : ℝ) - 1) / n * (Real.log n.factorial / (n * Real.log n))) *
        (n * Real.sqrt (2 * Real.log n))
      = Real.sqrt (((n : ℝ) - 1) / n * (Real.log n.factorial / (n * Real.log n))) *
        (Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (2 * Real.log n)) := by
        rw [Real.sqrt_sq hn0.le]
    _ = Real.sqrt (((n : ℝ) - 1) / n * (Real.log n.factorial / (n * Real.log n)) *
        ((n : ℝ) ^ 2 * (2 * Real.log n))) := by
        rw [← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul hA0]
    _ = Real.sqrt (2 * (n - 1) * Real.log n.factorial) := by
        congr 1
        field_simp

end StabilityRadius
