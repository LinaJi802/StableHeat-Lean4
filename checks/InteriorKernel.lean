import checks.AllPoints
import checks.RegularField

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Cut Cloud Heat Levy
variable {a d T t s r b x y h : ℝ} {μ η : SPDE.State} {ω : World} {p : Mark}

def interiorK (t x s y : ℝ) : ℝ := if s < t then heatTest (t-s) x y else 0

lemma interiorK_nn (t x s y) : 0 ≤ interiorK t x s y := by
  unfold interiorK
  split
  · exact (Jump.heat_pos (sub_pos.mpr ‹_›) _ _).le
  exact le_rfl

lemma interiorK_meas (t x) : Measurable (uncurry (interiorK t x)) := by
  unfold uncurry interiorK heatTest K
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) (by fun_prop) measurable_const

lemma interiorK_budget (μ : SPDE.State) (hs : 0 < s) (hst : s ≤ t) (x) :
    Budget volume (fun y => interiorK t x s y * M s y μ) (M t x μ) := by
  have hf := (Physical.state_slice hs μ).1
  rcases hst.eq_or_lt with rfl|ht
  · simp only [interiorK,lt_self_iff_false,ite_false,zero_mul]
    exact ⟨ae_of_all _ fun _ => le_rfl,integrable_zero _ _ _,by simpa using M_nn hs x μ⟩
  have hh := sub_pos.mpr ht
  let H := heatTest_data hh x
  have he := Physical.M_av μ hs hh x
  rw [add_sub_cancel] at he
  have hi : Budget volume (fun y => M s y μ * heatTest (t-s) x y) (M t x μ) :=
    ⟨ae_of_all _ fun y => mul_nonneg (hf.nn y) (H.nn y),hf.integral H.toBB,he.symm.le⟩
  exact hi.transfer (ae_of_all _ fun y => by simp [interiorK,ht,mul_comm])

end Details

end Manuscript

#print axioms Manuscript.Details.interiorK_nn
#print axioms Manuscript.Details.interiorK_meas
#print axioms Manuscript.Details.interiorK_budget

