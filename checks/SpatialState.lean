import checks.SpatialMark
import Mathlib.Analysis.Calculus.Deriv.Shift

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

lemma continuous_recenter (x : ℝ) : Continuous (recenter x) :=
  continuous_iff_continuousAt.mpr fun _ => recenter_lim tendsto_id tendsto_const_nhds

lemma recenter_back (x : ℝ) (μ : SPDE.State) :
    recenter (-x) (recenter x μ) = μ := by
  apply FiniteMeasure.toMeasure_injective
  rw [recenter,recenter,FiniteMeasure.toMeasure_map,FiniteMeasure.toMeasure_map,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simpa only [comp_def,sub_neg_eq_add,sub_add_cancel] using! (Measure.map_id (μ := (μ : Measure ℝ)))

lemma recenter_density {h : ℝ → ℝ}
    (he : (μ : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (h y))) (x : ℝ) :
    (recenter x μ : Measure ℝ) =
      volume.withDensity (fun y => ENNReal.ofReal (h (y+x))) := by
  let S := MeasurableEquiv.subRight x
  have hp : MeasurePreserving S volume volume := measurePreserving_sub_right volume x
  rw [recenter,FiniteMeasure.toMeasure_map,he]
  change (volume.withDensity (fun y => ENNReal.ofReal (h y))).map S = _
  ext A hA
  rw [Measure.map_apply hp.measurable hA,withDensity_apply _ (hp.measurable hA),
    withDensity_apply _ hA,← (hp.restrict_preimage hA).map_eq,S.measurableEmbedding.lintegral_map]
  exact lintegral_congr fun y => by
    change ENNReal.ofReal (h y) = ENNReal.ofReal (h (y-x+x))
    rw [sub_add_cancel]

lemma shift_smooth (x : ℝ) (h : SPDE.Test φ) : SPDE.Test (fun y => φ (y-x)) :=
  ⟨h.1.comp (contDiff_id.sub contDiff_const),h.2.comp_homeomorph (Homeomorph.subRight x)⟩

lemma shift_lap (x : ℝ) (φ : ℝ → ℝ) : lap (fun y => φ (y-x)) = fun y => lap φ (y-x) := by
  have he : (deriv fun y => φ (y-x)) = fun y => deriv φ (y-x) :=
    funext fun y => deriv_comp_sub_const φ x y
  unfold lap
  rw [he]
  exact funext fun y => deriv_comp_sub_const (deriv φ) x y

end StableHeat.Spatial

#print axioms StableHeat.Spatial.continuous_recenter
#print axioms StableHeat.Spatial.recenter_back
#print axioms StableHeat.Spatial.recenter_density
#print axioms StableHeat.Spatial.shift_smooth
#print axioms StableHeat.Spatial.shift_lap

