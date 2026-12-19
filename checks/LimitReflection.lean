import checks.ProfileParameterC2

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}
open Mix
variable {L η d ε R : ℝ}
variable {C M : ℝ} {U V F₀ G₀ : SpaceTime}
open Shooting
variable {b l r : ℝ}

theorem profile_reflection (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    StableHeat.F a (c+x) ≤ StableHeat.F a (c-x) := by
  rw [F_eq ha]
  let P := canonical a ha
  rw [← P.even_abs (canonical_even ha) (c-x)]
  exact P.falling (abs_nonneg (c-x)) (add_nonneg hc hx)
    (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem profile_decrease (ha : a ∈ Ioo (1:ℝ) 2) :
    AntitoneOn (StableHeat.F a) (Ici 0) := by
  intro x hx y hy hxy
  have h := profile_reflection ha (show 0 ≤ (x+y)/2 by
    exact div_nonneg (add_nonneg hx hy) (by norm_num))
    (show 0 ≤ (y-x)/2 by exact div_nonneg (sub_nonneg.mpr hxy) (by norm_num))
  rwa [show (x+y)/2+(y-x)/2 = y by ring,show (x+y)/2-(y-x)/2 = x by ring] at h

end Details

end Manuscript

#print axioms Manuscript.Details.profile_reflection
#print axioms Manuscript.Details.profile_decrease

