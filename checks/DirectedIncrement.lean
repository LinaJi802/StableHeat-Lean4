import checks.MarkDirection
import checks.ScalarCharge
import checks.TangentCost
import checks.VerticalIncrement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump SPDE SPDE.Dynkin
variable {a b c d e h k s t r x y z A D w u v ι j ℓ : ℝ} (q : Tune)

def orientation (z : ℝ) : ℝ := if z < 0 then -1 else 1

lemma orientation_unit (z : ℝ) : |orientation z| = 1 := by
  unfold orientation; split <;> simp

lemma orientation_value (z : ℝ) : z = orientation z * |z| := by
  unfold orientation
  split
  next h => rw [abs_of_neg h]; ring
  next h => rw [abs_of_nonneg (le_of_not_gt h),one_mul]

lemma orientation_right (hz : z ≠ 0) (b D : ℝ) :
    rayK b D (orientation z) = reach D b z := by
  rw [rayK_reach (orientation_unit z),reach,reach]
  have h : 0 < D*z ↔ 0 < D*orientation z := by
    conv_lhs => rw [orientation_value z,← mul_assoc]
    exact mul_pos_iff_of_pos_right (abs_pos.mpr hz)
  simp only [h]

lemma directed_heat (ha : 0 < a) (hh : 0 < h) (x y : ℝ)
    {f g : ℝ → ℝ} (hf : 0 ≤ f y) (hg : 0 ≤ g y) :
    let z := f y-g y
    let e := Jump.minus a h x f g y
    e = orientation z * |e| ∧ (z = 0 → e = 0) := by
  obtain ⟨c,hc,h₀⟩ := root_increment ha hf hg
  have hp := Jump.heat_pos hh x y
  dsimp only
  rw [Jump.minus,h₀,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hc]
  exact ⟨by linear_combination heatTest h x y*c * orientation_value (f y-g y),
    fun he => by rw [he,mul_zero,mul_zero]⟩

lemma horizontal_eq (hb : 0 < b) (D ℓ : ℝ) (he : e = ι * |e|) :
    scalarRemainder b D ι (2*|e| *ℓ) = slack D b (D+2*(e*ℓ)) b := by
  have h := slack_inc D b (2*(e*ℓ)) 0
  rw [add_zero] at h
  have ht : ι*(2*|e| *ℓ) = 2*(e*ℓ) := by linear_combination -2*ℓ*he
  rw [scalarRemainder,ht,(smooth_x hb D).deriv,h,proj,smoothAbs,smoothAbs]
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.orientation
#print axioms Manuscript.Details.orientation_unit
#print axioms Manuscript.Details.orientation_value
#print axioms Manuscript.Details.orientation_right
#print axioms Manuscript.Details.directed_heat
#print axioms Manuscript.Details.horizontal_eq

