import checks.RayleighStability

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat StableHeat.Heat Details Projection

/-- Proposition 2.3 via the evolution in Gaussian L², with no use of
the prior sharp deficit bound or its preliminary power estimate. -/
theorem proposition23_by_energy : Proposition23 := by
  refine ⟨continuous_by_trial.congr (fun _ h => raw_lambda h),?_,?_⟩
  · intro a ha b hb h
    rw [raw_lambda ha,raw_lambda hb]
    exact strict_by_trial ha hb h
  intro a ha
  have hs := Details.Rigidity.actual ha
  refine ⟨pointV a,F a,positive_point ha,
    fun _ hL _ ht => point_scaling ha hL ht,actual_point_limit ha,
    (profile_def ha).mpr rfl,fun _ h => (profile_def ha).mp h,
    hs.pos,?_,profile_decrease ha,?_,explicit_profile_lower ha,
    fun d h => explicit_profile_upper ha ⟨by linarith [h.1],h.2⟩,?_,raw_simplicity ha,?_,?_⟩
  · rw [F_eq ha]
    exact Shooting.canonical_even ha
  · rw [F_eq ha]
    exact (Shooting.canonical a ha).C2
  · intro x
    have h := (hs.dd x).deriv
    unfold p at h
    rw [h]
    ring
  · rw [raw_rho ha,raw_rate ha]
    exact rates ha
  · rw [raw_rate ha]
    exact fun _ hd => point_gap ha hd

end Manuscript

#print axioms Manuscript.proposition23_by_energy
