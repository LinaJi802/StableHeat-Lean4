import checks.RecordedConvergence
import checks.RecordedCandidateBox

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat Cutoff

/-- Proposition 3.1 with explicit recursive updates. One may include an
    additional region of finite intensity, even for marks adding zero mass. -/
theorem proposition31_with_records
    (F : ℝ → Set Mark) (hf : ∀ a, MeasurableSet (F a))
    (hF : ∀ a ∈ Ioo (1:ℝ) 2, intensity a (F a) < ∞) : Proposition31.{u,u'} := by
  refine ⟨Mesh.existence_by_compactness,Statement.strip_eq,fun a ha => ⟨recordBuild a (hf a),?_⟩⟩
  intro Ω m P hP 𝓕 N hn μ
  constructor
  · intro d hd
    have he := record_equation (bundle hn) ha hd (hf a) (hF a ha) μ
    exact ⟨(cutoff_iff (bundle hn)).mpr he,
      fun _ hη => record_order (bundle hn) ha hd (hf a) (hF a ha) hη,fun T =>
        (Statement.representsL1 he.1 T).mono fun _ h => h.2⟩
  intro Ω' m' Q hQ 𝓖 M Y v hm hy T
  have hw := (solution_iff (bundle hm) ha).mp hy
  exact ⟨(Statement.representsL1 hw.1 T).mono fun _ he => he.2,
    record_convergence (bundle hn) ha (hf a) (hF a ha) hw T⟩

/-- At any prescribed selection scale, record the entire finite,
positive-intensity candidate band in addition to effective marks. -/
theorem proposition31_with_band (j : ℕ) : Proposition31.{u,u'} :=
  proposition31_with_records (recordedBand j) (recordedBand_meas j)
    (fun _ ha => (recordedBand_positive ha j).2)

theorem proposition31_by_counts : Proposition31.{u,u'} :=
  proposition31_with_band 2

end Manuscript

#print axioms Manuscript.proposition31_with_records
#print axioms Manuscript.proposition31_with_band
#print axioms Manuscript.proposition31_by_counts

