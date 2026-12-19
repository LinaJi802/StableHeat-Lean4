import checks.FullCheck
import checks.SameDataUpper
import checks.SameDataLower

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

/-- Joint verification with the one-digit correction in the maximal
estimate. Includes a negative result about the original coefficient. -/
theorem checked : Checked.{u,u'} where
  fixed := full_check
  printed := Replacement.factor_one_iff
  invalid := Replacement.not_one
  corrected := Replacement.factor_four
  necessary := Replacement.necessary_factor
  universal := Replacement.every_equation
  sequence := Replacement.varying_spaces

end Manuscript

#print axioms Manuscript.checked

