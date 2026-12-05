import StabilityRadius.Basic

/-!
# General cited inputs

The analytic inputs are propositions supplied as explicit theorem arguments.
This module also contains the Gaussian specialization of the Beier–Vöcking
isolating lemma used by (1.5).
-/

open scoped RealInnerProductSpace
open MeasureTheory Filter Topology

noncomputable section

namespace StabilityRadius.Cited

/--
Paper: Corollary 4.1.
**Gaussian concentration, exponential-moment form**
[Boucheron–Lugosi–Massart, *Concentration Inequalities* (2013), Theorem 5.5;
bib key `BoucheronLugosiMassart2013`]: if `f : ℝ^ι → ℝ` is `K`-Lipschitz (Euclidean
norm) and `g` is standard Gaussian, then `𝔼 exp(λ (f(g) - 𝔼 f(g))) ≤ exp(λ² K² / 2)` for
every real `λ`. Used in Corollary 4.1(ii). -/
def GaussianLipschitzMGF : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : E ι → ℝ) (K : NNReal), LipschitzWith K f → ∀ lam : ℝ,
    ∫ g, Real.exp (lam * (f g - ∫ g', f g' ∂gauss ι)) ∂gauss ι ≤ Real.exp (lam ^ 2 * K ^ 2 / 2)

/--
Paper: (1.5).
**Cited**: Beier–Vöcking 2006, Lemma 5 (bib key `BeierVocking2006`) (generalized isolating
lemma), specialized to the
Gaussian smoothed model: `ℙ[Δ(c̄ + σg) ≤ s] ≤ 2 φ d s` with `φ = 1/(σ√(2π))`. -/
def BeierVocking {ι : Type*} [Fintype ι] (V : Finset (E ι)) [IsZeroOne V] : Prop :=
  ∀ (cbar : E ι) (σ s : ℝ), 0 < σ → 0 ≤ s →
    (gauss ι).real {g | gap V (cbar + σ • g) ≤ s} ≤
      2 * (1 / (σ * Real.sqrt (2 * Real.pi))) * Fintype.card ι * s

end StabilityRadius.Cited
