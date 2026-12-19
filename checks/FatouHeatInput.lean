import checks.JumpSequence
import checks.UniformMassTail

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint Cloud
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} [IsProbabilityMeasure P]


lemma cut_total_by_fatou (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 < t) :
    (∫⁻ w, ∫⁻ y, ENNReal.ofReal (Cut.density a d μ t w y) ∂volume ∂base a) ≤
      ENNReal.ofReal (mass μ) := by
  refine le_trans (le_of_eq ?_) (mass_by_fatou ha hd μ ht.le).cap
  apply lintegral_congr_ae
  filter_upwards [full_total ha hd μ ht,Cut.good ha hd μ] with w he h
  rw [← he]
  exact lintegral_congr fun y => ENNReal.ofReal_toReal
    (h.finite_limit (zero_lt_one.trans ha.1) hd.le t y)

theorem power_by_fatou (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) (T) :
    inputPower P a T (cutRoot a (R.field d μ)) ≤ ENNReal.ofReal (mass μ) * ENNReal.ofReal T := by
  rw [cutRoot_power (zero_lt_one.trans ha.1) T (R.regular ha hd μ).nonneg,
      switch_field (R.field_pred d μ)]
  refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (mass μ)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine le_trans (le_of_eq ?_) (cut_total_by_fatou ha hd μ ht.1)
    exact R.config_law.lintegral_comp
      (Cut.mdensity a d μ (measurable_const (a := t)) measurable_fst
        measurable_snd).ennreal_ofReal.lintegral_prod_right'
  rw [setLIntegral_const,Real.volume_Ioc,sub_zero]

end Details

end Manuscript

#print axioms Manuscript.Details.cut_total_by_fatou
#print axioms Manuscript.Details.power_by_fatou

