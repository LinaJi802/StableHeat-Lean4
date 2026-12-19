import checks.SmallPowerMaximum

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T v x y : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {F : Poisson.Field Ω} {H : SPDE.Density Ω}
variable [IsProbabilityMeasure P] {I J K : ℝ → Ω → ℝ}

theorem split_fixed (hI : IntegralOn N₀ F T I) (hJ : IntegralOn N₀ (lowMark H F v) T J)
    (hK : IntegralOn N₀ (highMark H F v) T K) {s : ℝ} (hs : s ∈ Icc 0 T) :
    I s =ᵐ[P] (fun w => J s w + K s w) := by
  have h := (hJ.fixed s hs).toLocal.add (hK.fixed s hs).toLocal
  have he : (fun w p => segmentField (lowMark H F v) 0 s w p +
      segmentField (highMark H F v) 0 s w p) = segmentField F 0 s := by
    ext w p
    unfold segmentField
    split
    · exact (mark_split H F v w p).symm
    simp
  rw [he] at h
  exact (hI.fixed s hs).toLocal.unique h hs.1

theorem split_event (hI : IntegralOn N₀ F T I) (hJ : IntegralOn N₀ (lowMark H F v) T J)
    (hK : IntegralOn N₀ (highMark H F v) T K) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, v < peak I T w → v/2 < peak J T w ∨ v/2 < peak K T w := by
  have he := (ae_ball_iff (grid_count T)).mpr
    (fun t ht => split_fixed hI hJ hK (grid_times hT ht))
  filter_upwards [he,hI.cadlag,hJ.cadlag,hK.cadlag] with w hw h₀ h₁ h₂
  intro hv
  obtain ⟨s,hs,hs₀,hv',_⟩ := (peak_hit h₀ hT _).mp hv
  change v < |I s w| at hv'
  rw [hw s hs] at hv'
  by_cases hj : v/2 < |J s w|
  · exact Or.inl ((peak_hit h₁ hT _).mpr ⟨s,hs,hs₀,hj,mem_univ _⟩)
  refine Or.inr ((peak_hit h₂ hT _).mpr ⟨s,hs,hs₀,?_,mem_univ _⟩)
  change v/2 < |K s w|
  linarith [abs_add_le (J s w) (K s w)]

end Details

end Manuscript

#print axioms Manuscript.Details.split_fixed
#print axioms Manuscript.Details.split_event

