import StabilityRadius.Birkhoff

/-!
# The Birkhoff polytope

Proves the convex-hull identity for doubly stochastic matrices and the attained
assignment minimum used in Section 1.
-/
open scoped RealInnerProductSpace ENNReal
open Finset

noncomputable section

namespace StabilityRadius

variable {n : ℕ}

/--
Paper: Section 1.
The Birkhoff polytope `Birk_n ⊂ ℝ^{n×n}`. -/
def birk (n : ℕ) : Set (E (Sq n)) :=
  {X | (∀ ij, 0 ≤ X ij) ∧ (∀ i, ∑ j, X (i, j) = 1) ∧ ∀ j, ∑ i, X (i, j) = 1}

/--
Paper: Section 1.
Vectorization of an `n × n` matrix. -/
def vecL (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E (Sq n) where
  toFun M := WithLp.toLp 2 (fun ij => M ij.1 ij.2)
  map_add' M N := by ext ij; simp
  map_smul' r M := by ext ij; simp

lemma vecL_permMatrix (σ : Equiv.Perm (Fin n)) : vecL n (σ.permMatrix ℝ) = permMat σ := by
  ext ⟨i, j⟩
  simp [vecL, permMat, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]

lemma vecL_image_doublyStochastic : vecL n '' (doublyStochastic ℝ (Fin n) : Set _) = birk n := by
  ext X
  constructor
  · rintro ⟨M, hM, rfl⟩
    rw [SetLike.mem_coe, mem_doublyStochastic_iff_sum] at hM
    exact ⟨fun ij => hM.1 ij.1 ij.2, hM.2.1, hM.2.2⟩
  · rintro ⟨h0, hr, hc⟩
    refine ⟨Matrix.of fun i j => X (i, j), ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_doublyStochastic_iff_sum]
      exact ⟨fun i j => h0 (i, j), hr, hc⟩
    · ext ⟨i, j⟩; simp [vecL]

/--
Paper: Section 1.
The Birkhoff hull identity for the assignment application in Section 1.
The matrix polytope is the convex hull of the permutation matrices
(Birkhoff–von Neumann, from Mathlib). -/
theorem birk_eq_convexHull : birk n = convexHull ℝ (perms n : Set (E (Sq n))) := by
  rw [← vecL_image_doublyStochastic, doublyStochastic_eq_convexHull_permMatrix,
    LinearMap.image_convexHull]
  congr 1
  ext X
  simp only [Set.mem_image, Set.mem_ofPred_eq, perms, Finset.coe_image, Finset.coe_univ,
    Set.image_univ, Set.mem_range]
  constructor
  · rintro ⟨M, ⟨σ, rfl⟩, rfl⟩; exact ⟨σ, (vecL_permMatrix σ).symm⟩
  · rintro ⟨σ, rfl⟩; exact ⟨_, ⟨σ, rfl⟩, vecL_permMatrix σ⟩

/--
Paper: Section 1.
Equality of assignment minima in the Birkhoff application in Section 1. -/
theorem assignment_eq_birkhoff [Fact (2 ≤ n)] (C : E (Sq n)) :
    IsLeast ((fun X => ⟪C, X⟫) '' birk n) (optValue (perms n) C) := by
  rw [birk_eq_convexHull]
  exact optValue_isLeast_convexHull C

end StabilityRadius
