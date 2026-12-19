import checks.QuantileStatement
import checks.GeometricStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
/-- The conditional distribution function on the *closed* mark band.
The endpoint has zero Lévy mass and makes no change to the distribution. -/
def BandLaw (a : ℝ) (J : ℕ) : Prop :=
  let Z := radius a J
  let m := levy a (Icc Z (2*Z))
  0 < m ∧ m < ∞ ∧ levy a {2*Z} = 0 ∧
  (∀ z ∈ Icc Z (2*Z), levy a (Icc Z z) = m * ENNReal.ofReal (rank a J z)) ∧
  (∀ w ∈ Icc (0:ℝ) 1, quantile a J w ∈ Icc Z (2*Z) ∧
    levy a (Icc Z (quantile a J w)) = m * ENNReal.ofReal w) ∧ QuantileSpec a J

end Marks

end Manuscript

#print axioms Manuscript.Marks.BandLaw

