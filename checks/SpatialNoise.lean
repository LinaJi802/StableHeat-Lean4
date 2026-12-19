import checks.SpatialMark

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

/-- Translation changes neither time nor the jump size. The entire
filtration, including its completion, is kept fixed. -/
def moveNoise (x : ℝ) (N : Noise a P ℱ) : Noise a P ℱ where
  N := shiftPoints x N.N
  usual := N.usual
  complete := N.complete
  support := by
    filter_upwards [N.support] with w hw
    refine (ae_map_iff (shift x).measurable.aemeasurable ?_).mpr hw
    exact (measurableSet_lt (measurable_const (a := (0:ℝ))) (measurable_fst (α := ℝ)
      (β := ℝ × ℝ))).inter (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd.snd)
  adapted := by
    intro s t f hs ht hf
    rw [raw_shift x _ hf.meas]
    exact N.adapted hs ht (shift_test hf x)
  finite := by
    intro s t f hs ht hf
    filter_upwards [N.finite hs ht (shift_test hf x)] with w hw
    exact (integrable_map_measure hf.meas.aestronglyMeasurable
      (shift x).measurable.aemeasurable).mpr hw
  mean := by
    intro s t f hs ht hf A hA
    rw [raw_shift x _ hf.meas,N.mean hs ht (shift_test hf x) A hA,
      ← integral_shift a x f]
    rfl
  law := by
    intro s t f hs ht hf A hA
    rw [raw_shift x _ hf.meas,N.law hs ht (shift_test hf x) A hA,
      ← integral_shift a x (fun p => exp (-f p)-1)]
    rfl

lemma step_back (x : ℝ) (N : Noise a P ℱ) (h : Slab a s t f) :
    (moveNoise x N).step (f ∘ shift (-x)) = N.step f := by
  change compensated a (shiftPoints x N.N) _ = _
  funext w
  rw [compensated,raw_shift x _ (shift_test h (-x)).meas]
  have he : (f ∘ shift (-x)) ∘ shift x = f := funext fun p => congrArg f (back x p)
  rw [he]
  exact congrArg (raw N.N f w - ·) (integral_shift a (-x) f)

lemma action_back (x a) (f : Mark → ℝ) :
    action (intensity a) (f ∘ shift (-x)) = action (intensity a) f :=
  integral_shift a (-x) (fun p => κ |f p|)

end StableHeat.Spatial

#print axioms StableHeat.Spatial.moveNoise
#print axioms StableHeat.Spatial.step_back
#print axioms StableHeat.Spatial.action_back

