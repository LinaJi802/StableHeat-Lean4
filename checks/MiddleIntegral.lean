import checks.IntegralRankOne

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {U V : SpaceTime} {ι : Type*} {L' : Filter ι} {X Y τ : ι → ℝ}

def middleDensity (a ε h l r : ℝ) := ((ε/r)^θ a + (h/r)^θ a + r/l)/r
def middlePrimitive (a ε h l r : ℝ) := -((ε/r)^θ a)/θ a + -((h/r)^θ a)/θ a + r/l

lemma decay_primitive (hh : 0 < h) (hd : 0 < d) (hr : 0 < r) :
    HasDerivAt (fun x => -((h/x)^d)/d) ((h/r)^d/r) r := by
  have hp := div_pos hh hr
  have hh' := ((hasDerivAt_const r h).div (hasDerivAt_id' r) hr.ne').rpow_const
    (p := d) (.inl hp.ne')
  apply (hh'.neg.div_const d).congr_deriv
  simp only [Pi.div_apply,rpow_sub hp,rpow_one]
  field_simp
  ring

lemma middle_derivative (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (hh : 0 < h)
    (l) (hr : 0 < r) :
    HasDerivAt (middlePrimitive a ε h l) (middleDensity a ε h l r) r := by
  have hd := (theta_range ha).1
  apply (((decay_primitive he hd hr).add (decay_primitive hh hd hr)).add
    ((hasDerivAt_id' r).div_const l)).congr_deriv
  rw [middleDensity,add_div,add_div,div_right_comm r l r,div_self hr.ne']

lemma middle_integrable (ha : a ∈ Ioo (1:ℝ) 2) (ε h l) (hs : 0 < s) (ht : s ≤ t) :
    IntervalIntegrable (middleDensity a ε h l) volume s t := by
  apply ContinuousOn.intervalIntegrable_of_Icc ht
  intro r hr
  have hp := (hs.trans_le hr.1).ne'
  have hd := (theta_range ha).1
  have hw (x : ℝ) := (continuousAt_const (y := x) |>.div (continuousAt_id' r) hp).rpow_const
    (p := θ a) (.inr hd.le)
  exact (((hw ε).add (hw h)).add ((continuousAt_id' r).div_const l)).div
    (continuousAt_id' r) hp |>.continuousWithinAt

end StableHeat.Mix

#print axioms StableHeat.Mix.decay_primitive
#print axioms StableHeat.Mix.middle_derivative
#print axioms StableHeat.Mix.middle_integrable

