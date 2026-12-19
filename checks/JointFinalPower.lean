import checks.JointLinearWidth

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE
variable {a c C τ : ℝ}

lemma power_width (ha : a ∈ Ioo (1:ℝ) 2) {b H : ℝ}
    (hC : 0 < C) (hb : 0 < b) (hH : 0 < H)
    (hi : H^γ a ≤ (C+1)^γ a*b) :
    b * H^(ρ a (Lambda a)) ≤ (C+1)^(ρ a (Lambda a)) * b^(1+q a (Lambda a)) := by
  have he := rpow_le_rpow (rpow_nonneg hH.le _) hi (rates ha).2.2.1.le
  rw [mul_rpow (rpow_nonneg (by positivity) _) hb.le,← rpow_mul hH.le,
    ← rpow_mul (by positivity), gamma_q ha] at he
  rw [rpow_add hb,rpow_one]
  exact (mul_le_mul_of_nonneg_left he hb.le).trans_eq (by ring)

theorem late_joint (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c)
    (hC : 4*(c+1) ≤ C) (J : ℝ) (hτ : 0 < τ) :
    ∃ B > 0, ∃ D > 0, ∀ h > 0, ∀ b ≥ h^γ a, ∀ η ∈ Ioc (0:ℝ) h,
    ∀ ε > 0, ∀ x y, |x-y| ≤ J*√h → ∀ f : ℝ → ℝ, Data f →
    (∀ z, b⁻¹*heatTest η y z ≤ f z) →
    let t := radiusTime a C b
    let H := t+η
    let Z := quotient a ε f (heatTest (c*h) x)
    ∀ s ≥ τ, t ≤ s →
    sSup (range fun z => |Z s z|) ≤ B*b*H^(ρ a (Lambda a)) ∧
    B*b*H^(ρ a (Lambda a)) ≤ D*b^(1+q a (Lambda a)) := by
  obtain ⟨M,hM,hm⟩ := joint_propagate ha hc hC J
  have hc' : 0 < C := by linarith
  let B := M*τ^(-Lambda a-1/2)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,B*(C+1)^(ρ a (Lambda a)),by positivity,?_⟩
  intro h hh b hb η hη ε he x y hj f hf hi t H Z s hs ht
  have hb' := (rpow_pos_of_pos hh _).trans_le hb
  obtain ⟨hl,hl',_,_,_,_,_,hw,_⟩ := scale_time ha hc hC hh hb hη
  have hH : 0 < H := lt_of_lt_of_le (by positivity) (hl.trans hl')
  constructor
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨z,rfl⟩
    have hs' := hs.trans (le_add_of_nonneg_right hη.1.le)
    have hΛ := (gamma_pos ha).trans (Lambda_bounds ha).1
    refine (hm h hh b hb η hη ε he x y hj f hf hi s ht z).trans ?_
    apply (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hτ hs' (by linarith : -Lambda a-1/2 ≤ 0))
      (show 0 ≤ M*b*H^ρ a (Lambda a) by positivity)).trans_eq
    unfold B
    ring
  rw [mul_assoc B, mul_assoc B]
  exact mul_le_mul_of_nonneg_left (power_width ha hc' hb' hH hw) hB.le

end Details

end Manuscript

#print axioms Manuscript.Details.power_width
#print axioms Manuscript.Details.late_joint

