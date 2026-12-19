import checks.OrderedStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open Ordered

/-- Strict form at every sufficiently large integer, with one threshold
for all filtered spaces and all admissible pairs. -/
def IntegerGain : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, power a ∈ Ioo (1:ℝ) (10/9) → ∀ R > 0, ∀ L > 0,
    ∀ᶠ n : ℕ in atTop,
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {μ η : State}
      {X Y : Path Ω} {v w : Density Ω} {z : ℝ},
      IsNoise a P 𝓕 N → Pair a P 𝓕 N μ η X Y v w →
      amount μ - amount η = z → 0 < z → z ≤ exp (-(n:ℝ)) →
      (∫ y, exp (-y^2/32) ∂(η : Measure ℝ)) ≤ R →
      (∫⁻ y, ENNReal.ofReal (y^2) ∂normalized μ η z) ≤ ENNReal.ofReal R →
      let Q := sizeBias P X Y z
      let g := fun t => min ((n:ℝ)+1) (log (difference X Y 1 t / z))
      IsProbabilityMeasure Q ∧ Integrable g Q ∧ L < ∫ t, g t ∂Q

end Manuscript

#print axioms Manuscript.IntegerGain

