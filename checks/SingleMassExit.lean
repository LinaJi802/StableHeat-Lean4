import checks.LeftMass
import StableHeat.SPDE.Zero
import StableHeat.Paper.Mass

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}
open Heat
variable {φ' ψ : ℝ → ℝ} {A : Set Ω}

def firstAbove (X : SPDE.Path Ω) (n : ℕ) (w : Ω) : WithTop ℝ :=
  sInf {t | ∃ s : ℝ, t = s ∧ 0 ≤ s ∧ (n:ℝ) < mass (X s w)}

omit m in
lemma firstAbove_eq (X : SPDE.Path Ω) (n : ℕ) (w : Ω) :
    firstAbove X n w = massExit X (fun _ _ => 0) n w := by
  simp only [firstAbove,massExit,exceed,jointMass,(mass_zero _).mpr (rfl : (0:SPDE.State) = 0),
    add_zero]

theorem firstAbove_stopping (h : SPDE.Solution N₀ μ X u) (ha : 1 < a) (n : ℕ) :
    IsStoppingTime ℱ (firstAbove X n) := by
  let _ := N₀.complete
  have hz := zero_solves N₀ ha
  intro t
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (mass_stopping h hz n t) ?_
  filter_upwards [ae_mass_exit h hz] with w hw
  simp only [firstAbove_eq,hw.1 n]

theorem firstAbove_exhaust (h : SPDE.Solution N₀ μ X u) (ha : 1 < a) :
    ∀ᵐ w ∂P, ∀ T : ℝ, ∀ᶠ n in atTop, (T : WithTop ℝ) < firstAbove X n w := by
  filter_upwards [ae_mass_exit h (zero_solves N₀ ha)] with w hw
  intro T
  filter_upwards [hw.2.1 T] with n hn
  rwa [firstAbove_eq,← hw.1]

end Details

end Manuscript

#print axioms Manuscript.Details.firstAbove_eq
#print axioms Manuscript.Details.firstAbove_stopping
#print axioms Manuscript.Details.firstAbove_exhaust

