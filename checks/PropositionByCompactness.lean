import checks.LawByCompactness

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat Cutoff

set_option maxHeartbeats 700000 in
/-- Proposition 3.1 via joint compactness, identification and right limits. -/
theorem proposition31_by_compactness : Proposition31.{u,u'} := by
  refine ⟨Mesh.existence_by_compactness,Statement.strip_eq,fun a ha => ⟨build a,?_⟩⟩
  intro Ω m P hP 𝓕 N hn μ
  constructor
  · intro d hd
    have he := Statement.cutoff_equation (bundle hn) ha hd μ
    exact ⟨(cutoff_iff (bundle hn)).mpr he,
      fun _ hη => Statement.cutoff_order (bundle hn) ha hd hη,fun T =>
        (Statement.representsL1 he.1 T).mono fun _ h => h.2⟩
  intro Ω' m' Q hQ 𝓖 M Y v hm hy T
  have hw := (solution_iff (bundle hm) ha).mp hy
  exact ⟨(Statement.representsL1 hw.1 T).mono fun _ he => he.2,
    Mesh.compact_cutoff (bundle hn) ha hw T⟩

end Manuscript

#print axioms Manuscript.proposition31_by_compactness

