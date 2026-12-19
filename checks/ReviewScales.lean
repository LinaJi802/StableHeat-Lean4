import StableHeat.Rates
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace Manuscript
open Real Set
universe u u'

namespace Details
open StableHeat

/-- Lines 302–304. Substitute the smoothing width before combining powers. -/
theorem smoothing_exponent {a h l : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) :
    h^((1-a)/2) * (h^γ a)^(2+q a l-a) = h^(l-1) := by
  rw [← rpow_mul hh.le, ← rpow_add hh, (scaling_identities ha).2.1]

/-- Lines 330–334. Convert the mark multiplier to physical jump size. -/
theorem jump_exponent {a ε : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hε : 0 < ε) :
    ε^((3:ℝ)/(2*a)) * (ε^(1/(a-1)-1/2))^(1/a) = ε^(1/(a-1)) := by
  change ε^((3:ℝ)/(2*a)) * (ε^γ a)^(1/a) = ε^p a
  rw [← rpow_mul hε.le, ← rpow_add hε]
  congr 1
  rw [← (scaling_identities (l:=0) ha).2.2.2.1]
  ring

/-- Lines 340–342. Exact criterion, including failure at the critical point. -/
theorem packing_exponent {a l : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) :
    3-2*ρ a l-2*p a = 2*(1-l) ∧
    ((∃ B : ℝ, 2*p a < B ∧ B < 3-2*ρ a l) ↔ l < 1) := by
  have e := (scaling_identities (l:=l) ha).2.2.2.2
  refine ⟨e, ?_, ?_⟩
  · rintro ⟨B,hB,h⟩
    linarith
  · intro h
    exact exists_between (by linarith : 2*p a < 3-2*ρ a l)

end Details

end Manuscript

#print axioms Manuscript.Details.smoothing_exponent
#print axioms Manuscript.Details.jump_exponent
#print axioms Manuscript.Details.packing_exponent

