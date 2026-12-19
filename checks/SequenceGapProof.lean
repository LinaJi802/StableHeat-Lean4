import checks.SequenceGapStatement
import checks.ConcreteGapProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Replacement
open StableHeat
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {a d s t T : ℝ} {μ : State} {X : Path Ω} {v : Density Ω} {N : Ω → Measure Mark}
  {R : HalfLine.Rain a P 𝓕} {φ : ℝ → ℝ} {I J : Process Ω}
variable [IsProbabilityMeasure P]

theorem every_sequence_fails : EverySequenceFails := by
  have hc := simultaneous_failure
  unfold SimultaneousFailure at hc
  dsimp only at hc
  obtain ⟨Ω,m,P,hP,𝓕,N,B,I,J,hn,hB,hI,hg,he⟩ := hc
  unfold EverySequenceFails
  dsimp only
  refine ⟨Ω,m,P,hP,𝓕,N,B,I,J,hn,hB,hI,?_⟩
  intro d hd h
  have hu : Tendsto d atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,.of_forall hd⟩
  refine ⟨he.comp hu,?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100000000))] with i hi
  obtain ⟨hb,hpos,_,hl,hh⟩ := hg (d i) ⟨hd i,le_of_lt hi⟩
  rw [hb]
  exact ⟨hpos,hl,hh⟩

theorem no_sequence : ¬ AlongSomeSequence := by
  intro h
  have hc := every_sequence_fails
  unfold EverySequenceFails at hc
  dsimp only at hc
  obtain ⟨Ω,m,P,hP,𝓕,N,B,I,J,hn,hB,hI,hg⟩ := hc
  obtain ⟨d,hd,_,ht,hb⟩ := h (3/2) (by constructor <;> norm_num) B hB atom
    (1/1000000) (by norm_num) profile profile_facts.1 profile_facts.2.1 hn I J hI
  obtain ⟨i,hp,hl,_⟩ := (hg d hd ht).2.exists
  linarith only [hp,hl,hb i]

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.every_sequence_fails
#print axioms Manuscript.Replacement.no_sequence

