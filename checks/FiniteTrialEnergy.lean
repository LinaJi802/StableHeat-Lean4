import checks.MeasurableJoins

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

namespace Patch
variable (p : Patch)

lemma finite : Integrable (energy p.test p.slope) := by
  apply integrate_even p.energy_symm
  have hw : Continuous weight := continuous_iff_continuousAt.mpr fun x => (weight_deriv x).continuousAt
  have h₁ : IntegrableOn (energy p.g p.v) (Icc 0 p.b) :=
    (hw.continuousOn.mul ((p.eqn.continuous.pow 2).add (p.cv.pow 2))).integrableOn_Icc
  have h₂ : IntegrableOn (energy p.test p.slope) (Icc 0 p.b) := by
    refine h₁.congr_fun ?_ measurableSet_Icc
    intro x hx
    obtain ⟨e,_,e',_⟩ := p.inside hx
    simp only [energy,e,e']
  have h₃ : IntegrableOn (energy p.test p.slope) (Ioi p.b) := by
    refine ((poly_finite.mono_set (show Ioi p.b ⊆ Ici (0:ℝ) from fun _ h => p.hb.le.trans (le_of_lt h))).const_mul
      (p.c^2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨e,_,e',_⟩ := p.outside hx
    simp only [energy,e,e']
    ring
  rw [← Icc_union_Ioi_eq_Ici p.hb.le]
  exact h₂.union h₃

lemma component (hm : Measurable f)
    (h : ∀ x, f x ^ 2 ≤ p.test x ^ 2 + p.slope x ^ 2) : MemLp f 2 m := by
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply gaussian_integrable.mpr
  have hw : Continuous weight := continuous_iff_continuousAt.mpr fun x => (weight_deriv x).continuousAt
  apply p.finite.mono' ((hw.measurable.mul (hm.pow_const 2)).aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_pos x).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (h x) (weight_pos x).le

lemma test_mem : MemLp p.test 2 m :=
  p.component p.meas_test fun _ => le_add_of_nonneg_right (sq_nonneg _)

lemma slope_mem : MemLp p.slope 2 m :=
  p.component p.meas_slope fun _ => le_add_of_nonneg_left (sq_nonneg _)

end Patch

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.Patch.finite
#print axioms Manuscript.Enclosure.Patch.component
#print axioms Manuscript.Enclosure.Patch.test_mem
#print axioms Manuscript.Enclosure.Patch.slope_mem
