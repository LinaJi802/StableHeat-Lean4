import checks.MovingMarks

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

lemma jump_mean {T : ℝ → ℝ → ℝ} (hT : Measurable (Function.uncurry T)) (C : ℝ) :
    Measurable (fun i => jumpMean a (b i) (D i) (r i) (x i) (f i) (g i) C T) := by
  have he : Measurable (fun q : I₁ => (q.1,q.2.1)) := by fun_prop
  have hp := (spatial_smooth S.alpha C).continuous.measurable
  have hm : Measurable (fun q : I₁ =>
      ratio a (D q.1) (r q.1) (x q.1) (f q.1) (g q.1) (spatial a C)) :=
    (S.ratio_read hp).comp measurable_fst
  have ho : Measurable (fun _ : I₁ => (1:ℝ)) := measurable_const
  have hj := (S.shift_read.mul (((S.site hp).comp he).sub hm)).div (ho.add S.shift_read)
  have h₁ := S.tilt_read.mul (hT.comp (hm.prodMk hj))
  exact S.time.mul (h₁.stronglyMeasurable.integral_prod_right' (ν := marks a)).measurable

lemma ratio_speed (C : ℝ) :
    Measurable (fun i => piDrift a (b i) (D i) (r i) (x i)
      (f i) (g i) (spatial a C)) := by
  have hf := (profile_data S.alpha).meas
  have hu : Measurable (move a (StableHeat.F a)) := by
    rw [funext (profile_move S.alpha)]
    exact (hf.pow_const _).mul hf
  have hg : Measurable (move a (carrier a (spatial a C))) := by
    rw [carrier_spatial S.alpha]
    exact (bell_move_bb a C).meas
  have hm := (spatial_smooth S.alpha C).continuous.measurable
  have hj := (S.ratio_jump_read hm).stronglyMeasurable.integral_prod_right' (ν := marks a)
  exact ((S.heat_read hg).sub ((S.ratio_read hm).mul (S.heat_read hu))).add
    (S.time.mul hj.measurable)

lemma log_speed (C : ℝ) :
    Measurable (fun i => logPiDrift a (b i) (D i) (r i) (x i)
      (f i) (g i) (spatial a C)) := by
  have hm := (spatial_smooth S.alpha C).continuous.measurable
  exact ((S.ratio_speed C).div (S.ratio_read hm)).sub
    (S.jump_mean (T := correction) (by unfold Function.uncurry correction logShift; fun_prop) C)

end Sensors

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Sensors.jump_mean
#print axioms StableHeat.Growth.Sampling.Sensors.ratio_speed
#print axioms StableHeat.Growth.Sampling.Sensors.log_speed

