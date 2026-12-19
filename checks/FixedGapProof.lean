import checks.FixedWindowProof
import checks.FixedRegularization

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

theorem fixed_test : FixedTest.{u,u'} := by
  intro a ha
  refine ⟨build a,regularizes ha,?_⟩
  intro μ hμ
  filter_upwards [Mesh.eventually_short_window ha hμ] with T ht
  obtain ⟨n,hn⟩ := (Mesh.eventually_covers_both ht).exists
  have hf := Mesh.win_valid n
  refine ⟨Mesh.winTest n,hf.1,hf.2,fun x => (Mesh.win_bounds n x).1,Mesh.win_norm n,?_⟩
  filter_upwards [self_mem_nhdsWithin,Mesh.eventually_small_scale ht] with d hd hsmall
  exact fixed_window ht hd hsmall hn

lemma point_window (hd : d ∈ Ioc (0:ℝ) (1/100000000)) :
    FixedGap.{u} (build (3/2)) (3/2) d (1/1000000) Mesh.pointInitial (Mesh.winTest 1) := by
  have ha : (3:ℝ)/2 ∈ Ioo (1:ℝ) 2 := by constructor <;> norm_num
  have ht : (1:ℝ)/1000000 ∈ Ioc (0:ℝ) (1/1000000) := ⟨by norm_num,le_rfl⟩
  have hs := Mesh.point_short ha ht
  have hb := Mesh.half_power hd
  intro Ω m P hP 𝓕 N h
  exact fixed_window hs hd.1 (Mesh.small_scale hs hd.1
    (by rw [Mesh.mass_point_initial,mul_one]; exact hb)) (Mesh.point_covers ht) h

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.fixed_test
#print axioms Manuscript.Replacement.point_window

