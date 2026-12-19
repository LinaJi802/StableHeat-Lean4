import checks.TiltedSupersolution
import StableHeat.Heat.Response

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}

lemma scaled_mild {Q u v : SpaceTime} (ha : a ∈ Ioo (1:ℝ) 2) (hc : 1 ≤ c)
    (hQ : Free Q) (hu : Mild a Q u) (hv : Mild a (fun t x => c * Q t x) v)
    (ht : 0 < t) (x) : v t x ≤ c * u t x := by
  have hp := zero_le_one.trans hc
  obtain ⟨b,H⟩ := exists_cap ha (hQ.scale hp)
  have H₀ := H.mono hQ (fun _ hr _ => le_mul_of_one_le_left (hQ.nonneg _ hr _) hc)
  have hs (r) (hr : 0 < r) (y) :
      c*Q r y + J (tilted a b (fun t x => c*u t x)) r y ≤ E b r * (c*u r y) := by
    rw [mul_left_comm (E b r)]
    have he : E b r * u r y = _ := H₀.tilt hu _ hr y
    rw [he,mul_add]
    exact add_le_add le_rfl (scaled_tilt_integral hQ hc hu.within H hr y)
  exact sub_nonpos.mp (compare_with H H hv.within (scale_within hu.within hp)
    (Free.constant le_rfl) (fun _ _ _ => by simp) (fun _ hr _ => (H.tilt hv _ hr _).le)
    hs ht x)

/-- The comparison with cV in the paragraph after Lemma 2.1. -/
theorem scaled_borel (ha : a ∈ Ioo (1:ℝ) 2) (hc : 1 ≤ c) (hf : Data f)
    (ht : 0 < t) (x) : functionV a (fun z => c*f z) t x ≤ c * functionV a f t x := by
  have hh := (hf.scale (zero_le_one.trans hc)).mild ha
  have he : datum (fun z => c*f z) = fun r y => c * datum f r y :=
    funext fun r => funext fun y => P_scale _ _ _ _
  rw [he] at hh
  exact scaled_mild ha hc (Free.of_function hf.toBB hf.nn) (hf.mild ha) hh ht x

end Details

end Manuscript

#print axioms Manuscript.Details.scaled_mild
#print axioms Manuscript.Details.scaled_borel

