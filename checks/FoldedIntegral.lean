import StableHeat.Critical

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

/-- Integration by parts on three intervals. After reflecting the
negative half-line, the two joins are at the same positive radius.
The exterior primitive vanishes at infinity by two L¹ bounds. -/
theorem folded_integral (hb : 0 < b) (hi : Integrable f)
    (hc : ContinuousOn g (Icc 0 b))
    (hd : ∀ x ∈ Ioo 0 b, HasDerivAt g (f x + f (-x)) x)
    (ht : ContinuousWithinAt u (Ici b) b)
    (he : ∀ x ∈ Ioi b, HasDerivAt u (f x + f (-x)) x)
    (hu : IntegrableOn u (Ioi b)) :
    (∫ x, f x) = g b - g 0 - u b := by
  have hj : Integrable (fun x => f x+f (-x)) := hi.add hi.comp_neg
  have hw := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr hj.integrableOn)
  rw [intervalIntegral.integral_of_le hb.le] at hw
  have hy := integral_Ioi_of_hasDerivAt_of_tendsto ht he hj.integrableOn
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi he hj.integrableOn hu)
  have hz := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0:ℝ)) (b := b))
    measurableSet_Ioi hj.integrableOn hj.integrableOn
  rw [Ioc_union_Ioi_eq_Ioi hb.le,hw,hy,integral_add hi.integrableOn hi.comp_neg.integrableOn,
    integral_comp_neg_Ioi,neg_zero] at hz
  have hk := integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) hi
  rw [compl_Ioi] at hk
  linarith only [hk,hz]

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.folded_integral
