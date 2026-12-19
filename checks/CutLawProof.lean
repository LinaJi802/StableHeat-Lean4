import checks.CutLawStatement
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

open Cutoff

def build (a : ℝ) : Construction :=
  ⟨Counting.buildState a,Counting.buildDensity a,(Counting.measurable_build a).1,
    (Counting.measurable_build a).2⟩

theorem cutoff_iff {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {a d : ℝ} (R : HalfLine.Rain a P 𝓕)
    {μ : State} {X : Path Ω} {v : Density Ω} :
    Equation a d P 𝓕 R.N μ X v ↔ Statement.CutEquation R μ d X v := by
  constructor
  · rintro ⟨had,hc,hi,hn,hp,hr,he⟩
    refine ⟨⟨had,hc,hi,hn,hp,hr⟩,fun φ hf => ?_⟩
    obtain ⟨I,hc',hi',he'⟩ := he φ hf.1 hf.2
    exact ⟨I,hc',fun t => (integral_iff R).mp (hi' t),he'⟩
  rintro ⟨H,h⟩
  refine ⟨H.adapted,H.cadlag,H.initial,H.nonneg,H.predictable,H.represents,fun φ hf hk => ?_⟩
  obtain ⟨I,hc,hi,he⟩ := h φ ⟨hf,hk⟩
  exact ⟨I,hc,fun t => (integral_iff R).mpr (hi t),he⟩

set_option maxHeartbeats 650000 in
theorem proposition31 : Proposition31.{u,u'} := by
  refine ⟨existence,Statement.strip_eq,fun a ha => ⟨build a,?_⟩⟩
  intro Ω m P hP 𝓕 N hn μ
  constructor
  · intro d hd
    obtain ⟨he,ho,hr⟩ := (Statement.regularization (bundle hn) ha μ).1 d hd
    exact ⟨(cutoff_iff (bundle hn)).mpr he,ho,hr⟩
  intro Ω' m' Q hQ 𝓖 M Y v hm hy T
  have hw := (solution_iff (bundle hm) ha).mp hy
  exact ⟨(Statement.representsL1 hw.1 T).mono fun _ he => he.2,
    Statement.convergence_in_law (bundle hn) hw ha T⟩

end Manuscript

#print axioms Manuscript.build
#print axioms Manuscript.cutoff_iff
#print axioms Manuscript.proposition31

