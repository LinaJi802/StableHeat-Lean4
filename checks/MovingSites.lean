import checks.LogCorrection

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {I : Type*} [MeasurableSpace I] {a C d : ℝ} {φ : ℝ → ℝ}
  {f g : I → ℝ → ℝ} {D r x b : I → ℝ}

structure Sensors (a : ℝ) (D r x b : I → ℝ) (f g : I → ℝ → ℝ) : Prop where
  alpha : a ∈ Ioo (1:ℝ) 2
  high : Measurable (Function.uncurry f)
  low : Measurable (Function.uncurry g)
  gap : Measurable D
  time : Measurable r
  point : Measurable x
  coefficient : Measurable b

namespace Sensors
variable (S : Sensors a D r x b f g)
include S

local notation "V" => fun i => infiniteTest a (r i) (x i)

lemma pole : Measurable (Function.uncurry V) :=
  profile_meas S.alpha (S.time.comp measurable_fst)
    (S.point.comp measurable_fst) measurable_snd

lemma site (hp : Measurable φ) :
    Measurable (fun q : I × ℝ => centered (r q.1) (x q.1) φ q.2) := by
  have hx := S.point
  have hr := S.time
  unfold centered coord
  fun_prop

lemma scaled (hp : Measurable φ) :
    Measurable (fun q : I × ℝ => zoom a (r q.1) (x q.1) φ q.2) :=
  ((S.time.comp measurable_fst).pow_const (-p a)).mul (S.site hp)

lemma base_read :
    Measurable (fun q : I × ℝ => bg a (V q.1) (g q.1) q.2) := by
  have hV := S.pole
  have hg := S.low
  unfold bg base root
  unfold Function.uncurry at *
  fun_prop

lemma offset_read :
    Measurable (fun q : I × ℝ => dx a (V q.1) (f q.1) (g q.1) q.2) := by
  have hV := S.pole
  have hf := S.high
  have hg := S.low
  unfold dx offset root
  unfold Function.uncurry at *
  fun_prop

lemma ratio_read (hp : Measurable φ) :
    Measurable (fun i => ratio a (D i) (r i) (x i) (f i) (g i) φ) :=
  (((((S.high.sub S.low).mul S.pole).mul (S.site hp)).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable).div S.gap

lemma heat_read (hp : Measurable (move a φ)) :
    Measurable (fun i => heatPart a (D i) (r i) (x i) (f i) (g i) φ) :=
  ((((S.high.sub S.low).mul (S.scaled hp)).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable).div S.gap

end Sensors

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Sensors.ratio_read
#print axioms StableHeat.Growth.Sampling.Sensors.heat_read
#print axioms StableHeat.Growth.Sampling.Sensors.offset_read

