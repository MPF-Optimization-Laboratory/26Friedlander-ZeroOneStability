import StabilityRadius.Birkhoff

/-!
# Cited assignment asymptotic

The expected optimum asymptotic of Mordant–Segers is an explicit proposition,
used by the assignment applications of Corollary 4.1. The general finite
Gaussian maximum bound is proved locally in `Tail.lean`.
-/

open scoped RealInnerProductSpace
open MeasureTheory Filter Topology

noncomputable section
namespace StabilityRadius.Cited
open StabilityRadius

/--
Paper: (3.7).
**Cited**: Mordant–Segers 2021, Theorem 2.3 (bib key `MordantSegers2021`): `𝔼 Y_n / B_n → 1`
for the assignment problem.
(Their Prop 2.2 is (3.6), proved in `Tail.lean`.) -/
def MordantSegers : Prop :=
  Tendsto (fun n : ℕ => (∫ g, Y (perms (n + 2)) g ∂gauss (Sq (n + 2))) /
    Real.sqrt (2 * ((n + 2 : ℕ) - 1 : ℝ) * Real.log (n + 2).factorial)) atTop (𝓝 1)

end StabilityRadius.Cited
