import checks.SpatialState

noncomputable section
namespace StableHeat.Spatial
open Set Real Filter Topology Function MeasureTheory ProbabilityTheory
open Poisson SPDE
open Cut (recenter recenter_mass recenter_eval recenter_lim recenter_ne)
open scoped ENNReal NNReal
variable {a s t r x y z b d ξ : ℝ} {μ ν : SPDE.State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {u v : SPDE.Density Ω} {X Y : SPDE.Path Ω}
  {D : Poisson.Field Ω} {f : Mark → ℝ} {φ : ℝ → ℝ} {M V : Ω → ℝ} {positive : Prop}

/-- A rational center suffices for the initial translation. -/
theorem positive_box (hμ : μ ≠ 0) :
    ∃ x : ℚ, 0 < (recenter x μ : Measure ℝ) (Icc (-(1:ℝ)/4) (1/4)) := by
  let D := Icc (-(1:ℝ)/4) (1/4)
  let S := fun x : ℚ => (fun y : ℝ => y - x) ⁻¹' D
  have hcov : (⋃ x, S x) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,hx,hy⟩ := exists_rat_btwn (show y-1/4 < y+1/4 by linarith)
    exact mem_iUnion.mpr ⟨x,show y-x ∈ D from ⟨by linarith only [hy],by linarith only [hx]⟩⟩
  by_contra! hh
  have hz : (μ : Measure ℝ) (⋃ x, S x) = 0 := by
    apply measure_iUnion_null
    intro x
    have h := hh x
    rw [recenter,FiniteMeasure.toMeasure_map,Measure.map_apply (by fun_prop) measurableSet_Icc] at h
    exact le_antisymm h bot_le
  rw [hcov,Measure.measure_univ_eq_zero] at hz
  exact hμ (FiniteMeasure.toMeasure_injective hz)

lemma positive_ne (h : 0 < (μ : Measure ℝ) (Icc (-(1:ℝ)/4) (1/4))) : μ ≠ 0 := by
  rintro rfl
  simp at h

end StableHeat.Spatial

#print axioms StableHeat.Spatial.positive_box
#print axioms StableHeat.Spatial.positive_ne

