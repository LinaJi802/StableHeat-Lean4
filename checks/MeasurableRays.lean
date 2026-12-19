import checks.DetermineState

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE
variable {μ ν : SPDE.State} {t s x y T : ℝ} {q : ℚ} {n : ℕ} {φ ψ : ℝ → ℝ}
  {f : ℝ → SPDE.State} {S : Set ℝ} {l : Filter ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {Y : Ω → SPDE.State}

lemma ray_univ (hm : ∀ q n, Measurable fun w => eval (Y w) (rayTest q n)) :
    Measurable (fun w => (Y w : Measure ℝ) univ) := by
  have hs (i : ℕ) : Measurable fun w => (Y w : Measure ℝ) (Iic (i:ℝ)) := by
    simpa using ray_read hm (i:ℚ)
  refine measurable_of_tendsto_metrizable hs (tendsto_pi_nhds.mpr fun w => ?_)
  have he := tendsto_measure_iUnion_atTop (μ := (Y w : Measure ℝ))
    (show Monotone (fun i : ℕ => Iic (i:ℝ)) from fun _ _ h => Iic_subset_Iic.mpr (Nat.cast_le.mpr h))
  rw [cover_rays] at he
  exact he

lemma measurable_rays (hm : ∀ q n, Measurable fun w => eval (Y w) (rayTest q n)) :
    Measurable Y := by
  have hy : Measurable (fun w => (Y w : Measure ℝ)) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    induction A,hA using MeasurableSpace.induction_on_inter gen_rays Real.isPiSystem_Iic_rat with
    | empty => simp
    | basic A ha =>
      obtain ⟨q,hq⟩ := mem_iUnion.mp ha
      rw [mem_singleton_iff.mp hq]
      exact ray_read hm q
    | compl A h ih =>
      simp_rw [measure_compl h (measure_ne_top _ _)]
      exact (ray_univ hm).sub ih
    | iUnion A hd h ih =>
      simp_rw [measure_iUnion hd h]
      exact Measurable.tsum ih
  exact hy.subtype_mk (h := fun w => (Y w).2)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.ray_univ
#print axioms Manuscript.Mesh.measurable_rays

