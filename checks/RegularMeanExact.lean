import checks.RegularField
import checks.StoppedLeftMass

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ}

open Cloud
lemma cut_total_mean (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : SPDE.State) (ht : 0 < t) :
    (∫⁻ ω, ∫⁻ y, ENNReal.ofReal (Cut.density a d μ t ω y) ∂volume ∂base a) =
      ENNReal.ofReal (mass μ) := by
  have hi := Cut.mass_moment ha hd μ ht.le
  conv_rhs => rw [← Cut.mass_mean ha hd μ ht.le,ofReal_integral_eq_lintegral_ofReal hi.int hi.nn]
  apply lintegral_congr_ae
  filter_upwards [full_total ha hd μ ht,Cut.good ha hd μ] with ω he h
  rw [← he]
  exact lintegral_congr fun y => ENNReal.ofReal_toReal
    (h.finite_limit (zero_lt_one.trans ha.1) hd.le t y)

variable [IsProbabilityMeasure P]
theorem field_total_mean (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) (ht : 0 < t) :
    (∫⁻ w, ∫⁻ y, ENNReal.ofReal (R.field d μ t w y) ∂volume ∂P) =
      ENNReal.ofReal (mass μ) := by
  rw [← cut_total_mean ha hd μ ht]
  exact R.config_law.lintegral_comp
    (Cut.mdensity a d μ (measurable_const (a := t)) measurable_fst measurable_snd).ennreal_ofReal.lintegral_prod_right'

end Details

end Manuscript

#print axioms Manuscript.Details.cut_total_mean
#print axioms Manuscript.Details.field_total_mean

