import checks.KilledDifference
import checks.ComparisonAtCenter

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Smoothing
variable {a c C : ℝ}

/-- Line 930, first step. The source amplitude may be larger than b⁻¹. -/
theorem joint_propagate (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c)
    (hC : 4*(c+1) ≤ C) (J : ℝ) :
    ∃ B > 0, ∀ h > 0, ∀ b ≥ h^γ a, ∀ η ∈ Ioc (0:ℝ) h,
    ∀ ε > 0, ∀ x y, |x-y| ≤ J*√h → ∀ f : ℝ → ℝ, Data f →
    (∀ z, b⁻¹*heatTest η y z ≤ f z) →
    let t := radiusTime a C b
    let H := t+η
    let Z := quotient a ε f (heatTest (c*h) x)
    ∀ s ≥ t, ∀ z, |Z s z| ≤ B*b*H^(ρ a (Lambda a))*(s+η)^(-Lambda a-1/2) := by
  obtain ⟨M,hM,hm⟩ := transported_at ha (show (0:ℝ) < 1 by norm_num)
    (show (10/3:ℝ) ∈ Ioo 0 4 by norm_num)
  have hE : 0 < envelopeConst a C J :=
    mul_pos (geom_pos J) (rpow_pos_of_pos (by linarith) _)
  refine ⟨M*envelopeConst a C J,by positivity,?_⟩
  intro h hh b hb η hη ε he x y hj f hf hi t H Z s hs z
  have hb' := (rpow_pos_of_pos hh _).trans_le hb
  obtain ⟨hl,_,_,_,_,_,_,_,hL⟩ := scale_time ha hc hC hh hb hη
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hn,hbnd,e,hr⟩ := quotient_killed ha hf (heatTest_data (mul_pos hc hh) x)
    he (inv_pos.mpr hb').le hη.1 y hi ht
  have hu : UpperOnStrips t Z := by
    intro T hT
    obtain ⟨B,_,hB⟩ := hbnd T hT
    exact ⟨B,fun r h' w => (le_abs_self _).trans (hB r h' w)⟩
  rw [mul_assoc M]
  exact hm t ht η hη.1.le H rfl _ hL _ y Z e (fun r _ => hn r) hu hr
    (fun w => (Details.joint_initial ha hc hC hh hb hη he hj hf w).2.2.2) s hs z

end Details

end Manuscript

#print axioms Manuscript.Details.joint_propagate

