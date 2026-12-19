import checks.AmplitudeDerivative
import checks.ProductResidual

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat

/-- Both the identity and the sign in lines 590–593, at every positive
time. The trial kernel is below the unabsorbed point-source profile. -/
theorem point_subsolution {a L t : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 < L)
    (ht : 0 < t) (x : ℝ) :
    let b := lowerAmplitude a L
    let R := parabolic (fun s y => b s * K s y) t x + (b t * K t x)^a
    R = b t ^ a * K t x * (K t x ^ (a-1) - K t 0 ^ (a-1)) ∧
    R ≤ 0 ∧ b t * K t x ≤ L * K t x := by
  intro b R
  have hx := K_pos ht x
  have hp : 0 < b t := lower_positive ha hL ht
  have e : R = b t ^ a * K t x * (K t x ^ (a-1) - K t 0 ^ (a-1)) := by
    unfold R b
    rw [product_residual ht (amplitude_derivative ha hL ht),mul_rpow hp.le hx.le,
      show K t x ^ a = K t x ^ (a-1) * K t x by rw [← rpow_add_one hx.ne',sub_add_cancel]]
    ring
  refine ⟨e, ?_,mul_le_mul_of_nonneg_right (lower_le ha hL ht) hx.le⟩
  rw [e]
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (rpow_nonneg hp.le _) hx.le)
  apply sub_nonpos.mpr
  exact rpow_le_rpow hx.le (by rw [kernel_center]; exact K_bound ht x) (sub_nonneg.mpr ha.1.le)

end Details

end Manuscript

#print axioms Manuscript.Details.point_subsolution

