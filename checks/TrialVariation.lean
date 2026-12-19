import checks.TenComparison

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

/-- Integrating factor for the difference of the two slopes. -/
def multiplier (f : ℝ → ℝ) (x : ℝ) := exp (-(∫ t in (0:ℝ)..x, f t))

lemma multiplier_cont (ht : 0 ≤ t) (hf : ContinuousOn f (Icc 0 t)) :
    ContinuousOn (multiplier f) (Icc 0 t) := by
  have hi : IntegrableOn f (uIcc 0 t) := by rw [uIcc_of_le ht]; exact hf.integrableOn_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le ht] at hc
  exact hc.neg.rexp

lemma multiplier_deriv (hf : ContinuousOn f (Icc 0 t)) (hx : x ∈ Ioo 0 t) :
    HasDerivAt (multiplier f) (multiplier f x * (-f x)) x := by
  have hi : IntervalIntegrable f volume 0 x :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hx.1.le]
      exact hf.mono (Icc_subset_Icc_right hx.2.le))
  exact (intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) x hx)
    (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))).neg.exp

theorem variation_of_constants (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) (hg : ContinuousOn g (Icc 0 t))
    (hu : ContinuousOn u (Icc 0 t))
    (hd : ∀ x ∈ Ioo 0 t, HasDerivAt u (g x+f x*u x) x) :
    multiplier f t*u t = u 0 + ∫ x in Ioc 0 t, multiplier f x*g x := by
  have hm := multiplier_cont ht hf
  have dh (x) (hx : x ∈ Ioo 0 t) :
      HasDerivAt (fun z => multiplier f z*u z) (multiplier f x*g x) x := by
    refine ((multiplier_deriv hf hx).mul (hd x hx)).congr_deriv ?_
    ring
  have hi : IntervalIntegrable (fun x => multiplier f x*g x) volume 0 t :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hm.mul hg)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (show ContinuousOn (fun z => multiplier f z*u z) (Icc 0 t) from hm.mul hu) dh hi
  rw [intervalIntegral.integral_of_le ht,show multiplier f 0 = 1 by simp [multiplier],one_mul] at he
  linarith only [he]

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.multiplier_cont
#print axioms Manuscript.Enclosure.multiplier_deriv
#print axioms Manuscript.Enclosure.variation_of_constants
