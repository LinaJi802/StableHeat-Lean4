import checks.ConcreteProfile
import checks.FixedGapProof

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

theorem explicit_gap : ExplicitGap.{u,u'} := by
  refine ⟨profile_facts,Mesh.half_error,build (3/2),regularizes (by constructor <;> norm_num),?_⟩
  intro d hd Ω m P hP 𝓕 N hn
  rw [profile_eq]
  exact point_window hd hn

theorem simultaneous_failure : SimultaneousFailure := by
  unfold SimultaneousFailure
  intro a T
  let R := HalfLine.down (Counting.toRain (Cloud.noise a))
  have hn := noise R
  obtain ⟨hf,_,B,hB,hg⟩ := explicit_gap.{0,0}
  obtain ⟨hv,_,he⟩ := hB hn atom
  have hp (d : ℝ) (hd : 0 < d) :=
    ((hv d hd).2.2.2 T (by norm_num [T]) profile hf.1 hf.2.1).1
  choose! I J hI hJ using hp
  refine ⟨_,_,_,(inferInstance : IsProbabilityMeasure (Cloud.base a).completion),_,R.N,
    B,I,J,hn,hB,fun d hd => ⟨hI d hd,hJ d hd⟩,?_,
    he T (by norm_num [T]) profile hf.1 hf.2.1 I J hI⟩
  intro d hd
  obtain ⟨hi,hpos,hl,hu⟩ := (hg d hd hn).2 _ _ (hI d hd.1)
  rw [printed_point] at hpos hl hu
  exact ⟨printed_point d,hpos,hi,hl,hu⟩

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.explicit_gap
#print axioms Manuscript.Replacement.simultaneous_failure

