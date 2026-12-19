import StableHeat.Shift.Independent
import checks.LiveStop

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

/-- The point measure after a variable time is jointly measurable. -/
lemma random_recent {E : Type*} [MeasurableSpace E] {X : E → World} {σ : E → ℝ}
    (hX : Measurable X) (hσ : Measurable σ) :
    Measurable (fun x => recent (σ x) (N (X x))) := by
  apply Measure.measurable_of_measurable_coe
  intro D hD
  let G : Set (E × Mark) := {z | rewind (σ z.1) z.2 ∈ D ∧ σ z.1 < z.2.1}
  have hg : MeasurableSet G :=
    (((measurable_snd.fst.sub (hσ.comp measurable_fst)).prodMk measurable_snd.snd) hD).inter
      (measurableSet_lt (hσ.comp measurable_fst) measurable_snd.fst)
  have hh := mN (F := fun x p => G.indicator 1 (x,p)) hX
    ((measurable_one.indicator hg) : Measurable (G.indicator (1 : E × Mark → ℝ≥0∞)))
  convert hh using 1
  funext x
  rw [recent_apply _ hD]
  have hm := ((rewind_meas (σ x)) hD).inter (later_meas (σ x))
  rw [← lintegral_indicator_one hm]
  apply lintegral_congr
  intro p
  by_cases h : rewind (σ x) p ∈ D ∧ σ x < p.1
  · rw [indicator_of_mem (show p ∈ rewind (σ x) ⁻¹' D ∩ later (σ x) from ⟨h.1,(later_iff _ _).mpr h.2⟩),
      indicator_of_mem (show (x,p) ∈ G from h)]
    rfl
  rw [indicator_of_notMem (show p ∉ rewind (σ x) ⁻¹' D ∩ later (σ x) from
    fun hp => h ⟨hp.1,(later_iff _ _).mp hp.2⟩),indicator_of_notMem (show (x,p) ∉ G from h)]

lemma reset_twice (m : Measure Mark) (t : ℝ) (hr : 0 ≤ r) :
    recent r (recent t m) = recent (t+r) m := by
  ext D hD
  rw [recent_apply _ hD,recent_apply _ hD,
    recent_apply _ (((rewind_meas _) hD).inter (later_meas _))]
  congr 1
  ext p
  simp only [mem_inter_iff,mem_preimage,later_iff,rewind,sub_sub]
  constructor
  · rintro ⟨⟨hp,h⟩,_⟩
    exact ⟨hp,by linarith⟩
  · rintro ⟨hp,h⟩
    exact ⟨⟨hp,by linarith⟩,by linarith⟩

lemma reset_law (a) (ht : 0 ≤ t) :
    (base a).map (fun w => recent t (N w)) = (base a).map N := by
  have hm : Measurable (N : World → Measure Mark) :=
    Measure.measurable_of_measurable_coe _ fun _ h => mN_eval h
  rw [← Measure.map_congr (future_N a ht)]
  change (base a).map (N ∘ future a t) = _
  rw [← Measure.map_map hm (mfuture _ _),(future_preserves a ht).map_eq]

end Details

end Manuscript

#print axioms Manuscript.Details.random_recent
#print axioms Manuscript.Details.reset_twice
#print axioms Manuscript.Details.reset_law

