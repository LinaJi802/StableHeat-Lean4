import checks.IntegratedPath

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {f : ℝ → ℝ}

lemma primitive_sub (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hf : IntegrableOn f (Ioc 0 T)) :
    (∫ x in Ioc (0:ℝ) t, f x) - (∫ x in Ioc (0:ℝ) s, f x) =
      (∫ x in Ioc s t, f x) := by
  have hi (r : ℝ) (h : 0 ≤ r) (h' : r ≤ T) : IntervalIntegrable f volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr (hf.mono_set (Ioc_subset_Ioc le_rfl h'))
  rw [← intervalIntegral.integral_of_le hs,← intervalIntegral.integral_of_le (hs.trans hst),
    ← intervalIntegral.integral_of_le hst]
  exact intervalIntegral.integral_interval_sub_left (hi t (hs.trans hst) ht) (hi s hs (hst.trans ht))

lemma square_primitive (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hf : IntegrableOn f (Ioc 0 T)) :
    (∫ x in Ioc s t, 2 * (∫ v in Ioc (0:ℝ) x, f v) * f x) =
      (∫ x in Ioc (0:ℝ) t, f x)^2 - (∫ x in Ioc (0:ℝ) s, f x)^2 := by
  have hT := hs.trans (hst.trans ht)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hf
  let F := fun x => ∫ v in (0:ℝ)..x, f v
  have hc : AbsolutelyContinuousOnInterval F s t :=
    (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).mono
      (by rw [uIcc_of_le hst,uIcc_of_le hT]; exact Icc_subset_Icc hs ht)
  have he := hc.integral_deriv_mul_eq_sub hc
  rw [← intervalIntegral.integral_of_le hs,← intervalIntegral.integral_of_le (hs.trans hst),
    ← intervalIntegral.integral_of_le hst,sq,sq,← he]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hi.ae_hasDerivAt_integral] with x hx he
  rw [uIoc_of_le hst] at he
  have hu : x ∈ uIcc (0:ℝ) T := by
    rw [uIcc_of_le hT]
    exact ⟨hs.trans he.1.le,he.2.trans ht⟩
  have hd : deriv F x = f x := (hx hu 0 (by simp)).deriv
  rw [hd,← intervalIntegral.integral_of_le (hs.trans he.1.le)]
  dsimp only [F]
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.primitive_sub
#print axioms StableHeat.Growth.Sampling.Quadratic.square_primitive

