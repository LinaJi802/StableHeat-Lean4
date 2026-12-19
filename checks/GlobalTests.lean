import checks.GlueIntegrals

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
set_option synthInstance.maxSize 1024

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  [IsProbabilityMeasure P] {a T t C : ℝ} {N : Noise a P ℱ} {μ : SPDE.State}
  {u : SPDE.Density Ω} {φ : ℝ → ℝ} {F : Poisson.Field Ω}
  {I J : ℝ → Ω → ℝ} {Z : ℕ → ℝ → Ω → ℝ} {w : Ω} {i j n k : ℕ}

omit [IsProbabilityMeasure P] in
lemma as_process (h : ∀ n : ℕ, IntegralOn N (tested a φ u) n I) :
    Paper.IntegralProcess N u φ I := by
  refine ⟨(h 0).cadlag,fun t ht => ?_⟩
  exact (h ⌈t⌉₊).fixed t ⟨ht,Nat.le_ceil _⟩

theorem FullField.test_process (h : FullField N μ u) (hφ : SPDE.Test φ) :
    ∃ I, Paper.IntegralProcess N u φ I ∧ ∀ n : ℕ, fieldEquation N μ n u φ I := by
  choose Z hz using fun n => (h n).weak φ hφ
  have hi (n) := (hz n).1
  refine ⟨stitched Z,as_process (fun _ => stitched_on hi _),fun n => ⟨stitched_on hi _,?_⟩⟩
  filter_upwards [stitched_common hi,(hz n).2] with w hw he
  filter_upwards [he, ae_restrict_mem measurableSet_Ioc] with t ht htn
  exact ht.trans (congrArg (_ + ·) (hw n t (Ioc_subset_Icc_self htn)))

theorem FullField.total_test (h : FullField N μ u) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ J, Paper.IntegralProcess N u (fun _ => 1) J ∧
      ∀ T, IntegralOn N (tested a (fun _ => 1) u) T J := by
  choose Z hz using fun n => (h n).total_process ha (Nat.cast_nonneg _)
  exact ⟨stitched Z,as_process (fun _ => stitched_on hz _),stitched_on hz⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.as_process
#print axioms Manuscript.Mesh.FullField.test_process
#print axioms Manuscript.Mesh.FullField.total_test

