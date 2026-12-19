import checks.ScaleFactors

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
namespace Zoom
variable (D : Zoom a)

open Counting

lemma cancel_units :
    ENNReal.ofReal D.h⁻¹ * (ENNReal.ofReal (√D.h)⁻¹ * ENNReal.ofReal (D.h * √D.h)) = 1 := by
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr D.root_pos.le),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr D.hh.le)]
  have he : D.h⁻¹ * ((√D.h)⁻¹ * (D.h * √D.h)) = 1 := by
    have h := D.hh
    have k := D.root_pos
    field_simp
  rw [he,ENNReal.ofReal_one]

lemma after_intensity : later D.S (intensity a) =
    (volume.restrict (Ioi D.S)).prod (volume.prod (nu a)) := by
  have he : after D.S = Ioi D.S ×ˢ (univ : Set (ℝ × ℝ)) := by
    ext x
    simp only [mem_prod,mem_univ,and_true]
    rfl
  rw [later,he,intensity,← Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi D.hS)]

lemma map_big : (intensity a).map D.big = later D.S (intensity a) := by
  rw [D.after_intensity,big,intensity,←Measure.map_prod_map _ _ D.cclock.measurable
    (D.cplace.measurable.prodMap D.cjump.measurable),
    ←Measure.map_prod_map _ _ D.cplace.measurable D.cjump.measurable,
    D.clock_volume,D.place_volume,D.jump_nu,Measure.prod_smul_right,Measure.prod_smul_left,
    Measure.prod_smul_left,Measure.prod_smul_right,Measure.prod_smul_right]
  simp only [smul_smul]
  rw [mul_comm (ENNReal.ofReal (D.h * √D.h)),D.cancel_units,one_smul]

lemma map_small : (later D.S (intensity a)).map D.small = intensity a := by
  rw [← D.map_big,Measure.map_map D.msmall D.mbig,
    show D.small ∘ D.big = id from funext D.small_big,Measure.map_id]

theorem preserves : MeasurePreserving D.small (later D.S (intensity a)) (intensity a) :=
  ⟨D.msmall,D.map_small⟩

theorem restores : MeasurePreserving D.big (intensity a) (later D.S (intensity a)) :=
  ⟨D.mbig,D.map_big⟩

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.after_intensity
#print axioms StableHeat.Restart.Zoom.map_big
#print axioms StableHeat.Restart.Zoom.map_small
#print axioms StableHeat.Restart.Zoom.preserves

