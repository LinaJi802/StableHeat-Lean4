import checks.SameDataStatement
import checks.ArbitraryCutoffBound

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Replacement

theorem every_equation : EveryEquation.{u} := by
  intro a ha d hd μ Ω m P hP 𝓕 N X v hn h
  exact upper_of_equation (bundle hn) ha hd h

theorem factor_four : ValidFactor.{u} 4 := by
  intro a ha d hd μ Ω m P hP 𝓕 N X v hn h T hT φ hs hk I J hp _
  exact ((every_equation a ha d hd μ hn h T hT φ hs hk).2 I J hp).2

theorem varying_spaces : VaryingSpaces.{u} := by
  intro a ha μ T hT φ hs hk d hd hl Ω m P hP 𝓕 N X v I J hn he hpair
  have hi i := (every_equation a ha (d i) (hd i) μ (hn i) (he i) T hT φ hs hk).2 _ _ (hpair i)
  refine ⟨hi,?_⟩
  have hb : Tendsto (fun i => 4 * printed a (d i) T μ φ) atTop (𝓝 0) := by
    have hp := sub_pos.mpr ha.2
    have hc : Continuous (fun r => 4 * printed a r T μ φ) := by
      unfold printed
      exact continuous_const.mul (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hp.le))
    simpa only [comp_def,printed,zero_rpow hp.ne',mul_zero] using (hc.tendsto 0).comp hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => (hi i).2)

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.every_equation
#print axioms Manuscript.Replacement.factor_four
#print axioms Manuscript.Replacement.varying_spaces

