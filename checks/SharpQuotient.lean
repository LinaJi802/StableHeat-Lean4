import checks.JointScales

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE
variable {a c h b C η ε x y J : ℝ} {f : ℝ → ℝ}

def envelopeConst (a C J : ℝ) := geom J * (C+1)^γ a

theorem joint_initial (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) (hC : 4*(c+1) ≤ C)
    (hh : 0 < h) (hb : h^γ a ≤ b) (hη : η ∈ Ioc (0:ℝ) h)
    (he : 0 < ε) (hj : |x-y| ≤ J*√h) (hf : Data f) (z : ℝ) :
    let t := radiusTime a C b
    let H := t+η
    let v := t+c*h
    let Z := quotient a ε f (heatTest (c*h) x)
    Z t z ≤ K v (x-z) ∧ K v (x-z) ≤ curved J h v y z ∧
    curved J h v y z ≤ geom J * H^(-(1/2:ℝ)) * exp (-(3*(z-y)^2)/(10*H)) ∧
    Z t z ≤ (envelopeConst a C J*b) * H^(-p a) * exp (-((z-y)^2)/((10/3)*H)) := by
  obtain ⟨hl,hl',_,hm,hn,ho,_,hi,_⟩ := scale_time ha hc hC hh hb hη
  let t := radiusTime a C b
  let H := t+η
  let v := t+c*h
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hl
  have hH : 0 < H := ht.trans_le hl'
  have hv : 0 < v := lt_of_lt_of_le (by positivity) ho
  have h₁ := quotient_heat ha hf (mul_pos hc hh) he ht.le x z
  have h₂ := curve_bound hv hh hj z
  have h₃ := curve_decay hv hH hm hn ho J y z
  refine ⟨h₁,h₂,h₃,(h₁.trans (h₂.trans h₃)).trans ?_⟩
  rw [show -(3*(z-y)^2)/(10*H) = -((z-y)^2)/((10/3)*H) by field_simp, power_half a hH]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi
    (rpow_pos_of_pos hH _).le) (geom_pos J).le).trans_eq
  unfold envelopeConst
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.joint_initial

