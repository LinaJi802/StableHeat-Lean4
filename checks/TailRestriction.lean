import checks.RandomRestart

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}

/-- Keep just the points strictly later than t, with their original time coordinates. -/
def tailMeasure (t : ℝ) (m : Measure Mark) := m.restrict (later t)

lemma tailMeasure_meas (t : ℝ) : Measurable (tailMeasure t) := by
  apply Measure.measurable_of_measurable_coe
  intro D hD
  simp only [tailMeasure,Measure.restrict_apply hD]
  exact Measure.measurable_coe (hD.inter (later_meas _))

lemma tailMeasure_twice (m : Measure Mark) (h : s ≤ t) :
    tailMeasure t (tailMeasure s m) = tailMeasure t m := by
  rw [tailMeasure,tailMeasure,tailMeasure,Measure.restrict_restrict (later_meas _),
    inter_eq_self_of_subset_left]
  exact fun p hp => (later_iff _ _).mpr (h.trans_lt ((later_iff _ _).mp hp))

lemma advance_recent (t : ℝ) (m : Measure Mark) :
    (recent t m).map (advance t) = tailMeasure t m := by
  rw [recent,Measure.map_map (advance_meas _) (rewind_meas _)]
  rw [show advance t ∘ rewind t = id from funext (advance_rewind t),Measure.map_id]
  rfl

lemma recent_positive (t : ℝ) (m : Measure Mark) :
    tailMeasure 0 (recent t m) = recent t m := by
  rw [← advance_recent,reset_twice _ _ le_rfl,add_zero,
    show advance 0 = id by ext <;> simp [advance],Measure.map_id]

def tailEvents : Set (Set (Measure Mark)) :=
  {E | ∃ s : ℝ, 0 < s ∧ ∃ D, MeasurableSet D ∧ tailMeasure s ⁻¹' D = E}

lemma tailEvents_pi : IsPiSystem tailEvents := by
  rintro _ ⟨s,hs,D,hD,rfl⟩ _ ⟨t,ht,F,hF,rfl⟩ _
  refine ⟨min s t,lt_min hs ht,_,((tailMeasure_meas s) hD).inter ((tailMeasure_meas t) hF),?_⟩
  ext m
  simp only [mem_inter_iff,mem_preimage,tailMeasure_twice m (min_le_left s t),
    tailMeasure_twice m (min_le_right s t)]

lemma tailEvents_le :
    MeasurableSpace.generateFrom tailEvents ≤ (inferInstance : MeasurableSpace (Measure Mark)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨s,_,D,hD,rfl⟩
  exact tailMeasure_meas s hD

end Details

end Manuscript

#print axioms Manuscript.Details.tailMeasure_meas
#print axioms Manuscript.Details.tailMeasure_twice
#print axioms Manuscript.Details.advance_recent
#print axioms Manuscript.Details.recent_positive
#print axioms Manuscript.Details.tailEvents_pi
#print axioms Manuscript.Details.tailEvents_le

