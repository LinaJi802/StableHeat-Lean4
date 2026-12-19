import checks.ProductReduction

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-- Parabolic scaling with bounded initial function, used for the
time-dependent exponential test on the last window. -/
def rescaledData (a d : ℝ) (f : ℝ → ℝ) (x : ℝ) := d^p a * f (√d*x)

lemma rescaled_data (hf : Data f) (a) (hd : 0 < d) : Data (rescaledData a d f) := by
  obtain ⟨B,hB⟩ := hf.bound
  refine ⟨⟨measurable_const.mul (hf.meas.comp (measurable_const.mul measurable_id)),d^p a * B,
    fun x => ?_⟩,fun _ => mul_nonneg (by positivity) (hf.nn _)⟩
  rw [rescaledData,abs_mul,abs_of_pos (rpow_pos_of_pos hd _)]
  exact mul_le_mul_of_nonneg_left (hB _) (by positivity)

lemma rescaled_mild (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hd : 0 < d) :
    Mild a (datum (rescaledData a d f)) (rescale a d (functionV a f)) := by
  have hu := hf.mild ha
  refine Mild.of_standard a (measurable_const.mul (hu.meas.comp (show Measurable
    (fun z : ℝ × ℝ => (d*z.1,√d*z.2)) from by fun_prop))) ?_ ?_
  · exact fun _ ht _ => mul_nonneg (by positivity) (hu.nn _ (mul_pos hd ht) _)
  intro t ht x
  let g (s) := P (d*t-s) (fun y => functionV a f s y ^ a) (√d*x)
  have he : datum (rescaledData a d f) t x = d^p a * datum f (d*t) (√d*x) := by
    unfold datum rescaledData
    rw [P_scale,P_scale_space f hd.le]
  rw [rescale,hu.standard (mul_pos hd ht),mul_sub,he,
    ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le (mul_pos hd ht).le]
  have eq : d * (∫ s in 0..t, g (d*s)) = ∫ s in (0:ℝ)..d*t, g s := by
    simpa only [smul_eq_mul,mul_zero] using
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := t) g d
  change _ - d ^ p a * (∫ s in (0:ℝ)..d*t, g s) = _
  rw [← eq,← mul_assoc,← intervalIntegral.integral_const_mul]
  congr 1
  exact interval_congr_pos ht (fun s hs => (scale_integrand ha.1 hd hu.nn hs.1 t x).symm)

lemma rescaled_solution (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hd : 0 < d) (t : ℝ) :
    functionV a (rescaledData a d f) t = rescale a d (functionV a f) t := by
  rcases lt_or_ge 0 t with ht|ht
  · have hg := rescaled_data hf a hd
    exact Heat.unique ha (Free.of_function hg.toBB hg.nn) (hg.mild ha) (rescaled_mild ha hf hd) ht
  funext x
  rw [functionV_nonpos ht,rescale,functionV_nonpos (mul_nonpos_of_nonneg_of_nonpos hd.le ht)]
  rfl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.rescaled_data
#print axioms StableHeat.Growth.Sampling.rescaled_mild
#print axioms StableHeat.Growth.Sampling.rescaled_solution

