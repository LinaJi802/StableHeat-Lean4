import StableHeat.Paper.Modular
import StableHeat.WeakLp.Power

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T v x y : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {F : Poisson.Field Ω} {H : SPDE.Density Ω}

theorem lower_scale (hv : 0 < v) (hb : |x| ≤ |y|) (hy : |y| ≤ v) :
    x^2 ≤ 4 * v^2 * toll (v⁻¹*y) := by
  have hp : |v⁻¹*y| ≤ 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hv),inv_mul_le_iff₀ hv,mul_one]
    exact hy
  have hu : (v⁻¹*y)^2 ≤ |v⁻¹*y| := by
    rw [← sq_abs]
    exact pow_le_of_le_one (abs_nonneg _) hp (by decide)
  have h := smallLarge_toll (v⁻¹*y)
  rw [smallLarge,min_eq_left hu] at h
  calc
    x^2 ≤ y^2 := sq_le_sq.mpr hb
    _ = v^2 * (v⁻¹*y)^2 := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (sq_nonneg v)).trans_eq (by ring)

theorem upper_scale (hv : 0 < v) (hb : |x| ≤ |y|) (hy : v < |y|) :
    |x| ≤ 4 * v * toll (v⁻¹*y) := by
  have hp : 1 ≤ |v⁻¹*y| := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hv),le_inv_mul_iff₀ hv,mul_one]
    exact hy.le
  have hu : |v⁻¹*y| ≤ (v⁻¹*y)^2 := by
    rw [← sq_abs]
    nlinarith
  have h := smallLarge_toll (v⁻¹*y)
  rw [smallLarge,min_eq_right hu] at h
  calc
    |x| ≤ |y| := hb
    _ = v * |v⁻¹*y| := by rw [abs_mul,abs_of_pos (inv_pos.mpr hv)]; field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left h hv.le).trans_eq (by ring)

end Details

end Manuscript

#print axioms Manuscript.Details.lower_scale
#print axioms Manuscript.Details.upper_scale

