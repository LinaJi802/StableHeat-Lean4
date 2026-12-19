import checks.LowDensityChain
import checks.UniformDensity

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

/-- All constants are selected before quantifying over the noise and the solution. -/
theorem lemma25_by_gap : Lemma25.{u} := by
  intro a ha μ τ hτ
  obtain ⟨C,hC,B,hB,h⟩ := Details.gap_scale ha hτ
  have hm := SPDE.mass_nn μ
  refine ⟨exp 1 * ((SPDE.mass μ+1)*B),by positivity,?_⟩
  intro Ω m P hP 𝓕 N X v hn S
  have H := (dynamics_iff hn ha).mp S
  filter_upwards [H.density_point] with z hz hs b hb
  rw [Projection.raw_rate ha]
  have hl := Details.low_chain H ha hz hb
  have hu := (hl.1.trans_eq hl.2.2.1).trans hl.2.2.2
  have hv := hu.trans (mul_le_mul_of_nonneg_left
    ((h _ hs b hb).1.trans (h _ hs b hb).2) hm)
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hv
  refine hv.trans ?_
  rw [mul_assoc _ _ (b^_),mul_assoc _ B]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
    (exp_pos _).le

end Manuscript

#print axioms Manuscript.lemma25_by_gap

