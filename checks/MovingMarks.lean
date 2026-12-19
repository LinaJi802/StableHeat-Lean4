import checks.MovingSites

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

lemma tilt_read :
    Measurable (fun q : I₁ =>
      field a (V q.1) (f q.1) (g q.1) (tilt (b q.1) (D q.1)) q.2) := by
  have he : Measurable (fun q : I₁ => (q.1,q.2.1)) := by fun_prop
  have hz : Measurable (fun q : I₁ => q.2.2) := measurable_snd.comp measurable_snd
  have hh : Measurable (fun _ : I₁ => (1:ℝ)) := measurable_const
  have hd : Measurable (fun q : I₁ => D q.1) := S.gap.comp measurable_fst
  have hu := (hh.sub (((S.offset_read.comp he).mul hz).neg.exp)).div (hd.exp.sub hh)
  exact (((S.base_read.comp he).mul hz).neg.exp).mul
    (hh.add ((S.coefficient.comp measurable_fst).mul hu))

lemma y_read (hp : Measurable φ) (hm : Measurable (move a φ)) :
    Measurable (fun i => yDrift a (b i) (D i) (r i) (x i) (f i) (g i) φ) := by
  have h₁ := ((S.low.mul (S.scaled hm)).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable
  have h₂ : Measurable (fun q : I × ℝ => bg a (zoom a (r q.1) (x q.1) φ) (g q.1) q.2) := by
    have hg := S.low
    have hf := S.scaled hp
    unfold bg base root
    unfold Function.uncurry at hg
    fun_prop
  have he : Measurable (fun q : I₁ => (q.1,q.2.1)) := by fun_prop
  have h₃ := (S.tilt_read.sub (measurable_const (a := (1:ℝ)))).mul
    ((h₂.comp he).mul (measurable_snd.comp measurable_snd))
  exact h₁.add (S.time.mul (h₃.stronglyMeasurable.integral_prod_right' (ν := marks a)).measurable)

lemma shift_read :
    Measurable (fun q : I₁ => dx a (V q.1) (f q.1) (g q.1) q.2.1 / D q.1 * q.2.2) := by
  have he : Measurable (fun q : I₁ => (q.1,q.2.1)) := by fun_prop
  exact ((S.offset_read.comp he).div (S.gap.comp measurable_fst)).mul
    (measurable_snd.comp measurable_snd)

lemma ratio_jump_read (hp : Measurable φ) :
    Measurable (fun q : I₁ => ratioJump a (b q.1) (D q.1) (V q.1) (f q.1) (g q.1)
      (centered (r q.1) (x q.1) φ) q.2) := by
  have he : Measurable (fun q : I₁ => (q.1,q.2.1)) := by fun_prop
  have hh : Measurable (fun _ : I₁ => (1:ℝ)) := measurable_const
  exact ((((S.site hp).comp he).sub ((S.ratio_read hp).comp measurable_fst)).mul S.shift_read).mul
    ((S.tilt_read.div (hh.add S.shift_read)).sub hh)

end Sensors

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Sensors.tilt_read
#print axioms StableHeat.Growth.Sampling.Sensors.y_read
#print axioms StableHeat.Growth.Sampling.Sensors.ratio_jump_read

