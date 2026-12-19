import checks.HeatPreservesMass
import StableHeat.Transform.Dirac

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

def smoothed (L η : ℝ) (f : ℝ → ℝ) (x : ℝ) := point L η x + f x

lemma smoothed_data (hL : 0 ≤ L) (hη : 0 < η) (hf : Data f) :
    Data (smoothed L η f) := (point_data hL hη).add hf

lemma smoothed_free (hL : 0 ≤ L) (hη : 0 < η) (hf : Data f) (ht : 0 ≤ t) (x) :
    datum (smoothed L η f) t x = point L (t+η) x + P t f x := by
  unfold datum smoothed
  rw [P_add (point_data hL hη).toBB hf.toBB,point_at hη ht]
  rfl

lemma point_integrable (L : ℝ) (ht : 0 < t) : Integrable (point L t) := by
  have hK : Integrable (K t) := by simpa using K_integrable ht 0
  exact hK.const_mul _

lemma heat_in_L1 (hf : Data f) (hi : Integrable f) (t) : Integrable (P t f) := by
  refine ⟨(P_meas hf.meas t).aestronglyMeasurable,?_⟩
  have h := heat_mass hf t
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf.nn)] at h
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (P_nonneg hf.nn t)),h]
  exact ENNReal.ofReal_lt_top

lemma heat_L1_estimate (h : Data f) (hi : Integrable f) (ht : 0 < t) (x) :
    P t f x ≤ Form.Z / √t * ∫ y, f y := by
  rw [P_density h.meas ht,← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (K_pos ht _).le (h.nn y))
    (hi.const_mul _) (ae_of_all _ fun y => mul_le_mul_of_nonneg_right (K_bound ht _) (h.nn y))

end Details

end Manuscript

#print axioms Manuscript.Details.smoothed
#print axioms Manuscript.Details.smoothed_data
#print axioms Manuscript.Details.smoothed_free
#print axioms Manuscript.Details.point_integrable
#print axioms Manuscript.Details.heat_in_L1
#print axioms Manuscript.Details.heat_L1_estimate

