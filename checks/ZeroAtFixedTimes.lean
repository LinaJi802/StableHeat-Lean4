import checks.ZeroConditionalFormula

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {a : ℝ} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω}
variable (ha : a ∈ Ioo (1:ℝ) 2) (hn : IsNoise a P 𝓕 N) (hx : Solution a P 𝓕 N 0 X v)
include ha hn hx

theorem zero_by_transform (t : ℝ≥0) : X t =ᵐ[P] (fun _ => 0) := by
  let F w := exp (-SPDE.mass (X t w))
  have hbound (w) : F w ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (SPDE.mass_nn _))
  have hmeas : Measurable F :=
    ((Cut.mass_meas.comp ((hx.1 t).mono (𝓕.le t) le_rfl)).neg).exp
  have hi : Integrable F P := Integrable.of_bound hmeas.aestronglyMeasurable 1
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_of_pos (show 0 < F w from exp_pos _)]
      exact hbound w)
  have he : (∫ w, F w ∂P) = (∫ _ : Ω, (1:ℝ) ∂P) :=
    (integral_condExp (𝓕.le 0)).symm.trans (integral_congr_ae (zero_conditional ha hn hx t).1)
  have hh : (∫ w, 1 - F w ∂P) = 0 := by rw [integral_sub (integrable_const _) hi,he,sub_self]
  have hz := (integral_eq_zero_iff_of_nonneg (fun w => sub_nonneg.mpr (hbound w))
    ((integrable_const _).sub hi)).mp hh
  filter_upwards [hz] with w hw
  have hk : exp (-SPDE.mass (X t w)) = 1 := (sub_eq_zero.mp hw).symm
  exact (SPDE.mass_zero _).mp (neg_eq_zero.mp (Real.exp_injective (hk.trans Real.exp_zero.symm)))

theorem zero_by_mean (t : ℝ≥0) : X t =ᵐ[P] (fun _ => 0) := by
  have H := (dynamics_iff hn ha).mp hx
  have hi : Integrable (fun w => SPDE.mass (X t w)) P := by
    simpa only [Real.toNNReal_coe] using (H.mass_bound t.coe_nonneg).1
  have he : (∫ w, SPDE.mass (X t w) ∂P) = 0 := by
    rw [← integral_condExp (𝓕.le 0),integral_congr_ae (zero_conditional ha hn hx t).2]
    simp
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => SPDE.mass_nn _) hi).mp he
  exact hz.mono fun w hw => (SPDE.mass_zero _).mp hw

end Manuscript

#print axioms Manuscript.zero_by_transform
#print axioms Manuscript.zero_by_mean

