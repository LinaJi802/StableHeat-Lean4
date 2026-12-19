import checks.MobileEnvelope

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {I : Type*} [MeasurableSpace I] {a C d : ℝ} {φ : ℝ → ℝ}
  {f g : I → ℝ → ℝ} {D r x b : I → ℝ}

namespace Sensors
variable (S : Sensors a D r x b f g)
include S

local notation "V" => fun i => infiniteTest a (r i) (x i)

local notation "I₁" => I × (ℝ × ℝ)

lemma hjump_meas {W : I → ℝ → ℝ} (hW : Measurable (Function.uncurry W)) :
    Measurable (fun q : I₁ => hJump a (b q.1) (D q.1) (V q.1) (W q.1)
      (f q.1) (g q.1) q.2) := by
  have he : Measurable (fun q : I₁ => (q.1,q.2.1)) := by fun_prop
  have hz : Measurable (fun q : I₁ => q.2.2) := measurable_snd.comp measurable_snd
  have hu : Measurable (fun q : I × ℝ => bg a (W q.1) (g q.1) q.2) := by
    have hg := S.low
    unfold bg base root
    unfold Function.uncurry at *
    fun_prop
  have hm := ((hu.sub S.base_read).comp he).mul hz
  have ho : Measurable (fun _ : I₁ => (1:ℝ)) := measurable_const
  exact (S.tilt_read.mul (hm.neg.exp.sub ho)).add hm

lemma hdrift_read {W : I → ℝ → ℝ} (hW : Measurable (Function.uncurry W)) :
    Measurable (fun i => hDrift a (b i) (D i) (r i) (V i) (W i) (f i) (g i)) := by
  have hi := ((S.hjump_meas hW).stronglyMeasurable.integral_prod_right' (ν := marks a)).measurable
  have hj := (background_read hW S.low S.time a).sub (background_read S.pole S.low S.time a)
  exact (hvalue_meas S.pole hW S.low).mul (hj.neg.add (S.time.mul hi))

end Sensors

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Sensors.hjump_meas
#print axioms StableHeat.Growth.Sampling.Sensors.hdrift_read

