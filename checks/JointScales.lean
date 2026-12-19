import checks.GaussianThreeTenths

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE
variable {a c h b C η : ℝ}

def radiusTime (a C b : ℝ) := C * b^(2*(a-1)/(3-a))

lemma radius_power (ha : a ∈ Ioo (1:ℝ) 2) {b : ℝ} (hb : 0 < b) :
    (b^(2*(a-1)/(3-a))) ^ γ a = b := by
  rw [← rpow_mul hb.le,show 2*(a-1)/(3-a) * γ a = 1 by
        rw [div_mul_eq_mul_div,div_eq_iff (show 3-a ≠ 0 by linarith [ha.2])]
        linarith [gamma_mul ha.1],rpow_one]

theorem scale_time (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) (hC : 4*(c+1) ≤ C)
    (hh : 0 < h) (hb : h^γ a ≤ b) (hη : η ∈ Ioc (0:ℝ) h) :
    let t := radiusTime a C b
    let H := t+η
    let v := t+c*h
    4*(c+1)*h ≤ t ∧ t ≤ H ∧ H ≤ 5*t/4 ∧ 4*H/5 ≤ v ∧ v ≤ 5*H/4 ∧ 4*h ≤ v ∧
    b ≤ H^γ a ∧ H^γ a ≤ (C+1)^γ a*b ∧ 1 ≤ b⁻¹*H^γ a := by
  let r := b^(2*(a-1)/(3-a))
  have hg := gamma_pos ha
  have hb' := (rpow_pos_of_pos hh _).trans_le hb
  have hr : 0 < r := rpow_pos_of_pos hb' _
  have hgb : r ^ γ a = b := radius_power ha hb'
  have hhr : h ≤ r := by
    by_contra! hl
    exact (not_lt_of_ge hb) (hgb ▸ (rpow_lt_rpow hr.le hl hg) : b < h ^ γ a)
  have ht : 4*(c+1)*h ≤ C*r := mul_le_mul hC hhr hh.le (by linarith)
  have hi := hη.1
  have hi' := hη.2
  have he := mul_pos hc hh
  have ht' : 4*h ≤ C*r := by linarith
  have hr' : r ≤ C*r := le_mul_of_one_le_left hr.le (by linarith)
  have hlo : b ≤ (C*r+η)^γ a := hgb.ge.trans (rpow_le_rpow hr.le (by linarith) hg.le)
  have hhi : (C*r+η)^γ a ≤ (C+1)^γ a*b := by
    rw [← hgb,← mul_rpow (show 0 ≤ C+1 by linarith) hr.le]
    exact rpow_le_rpow (by linarith) (by linarith) hg.le
  change 4*(c+1)*h ≤ C*r ∧ C*r ≤ C*r+η ∧ C*r+η ≤ 5*(C*r)/4 ∧
    4*(C*r+η)/5 ≤ C*r+c*h ∧ C*r+c*h ≤ 5*(C*r+η)/4 ∧ 4*h ≤ C*r+c*h ∧
    b ≤ (C*r+η)^γ a ∧ (C*r+η)^γ a ≤ (C+1)^γ a*b ∧ 1 ≤ b⁻¹*(C*r+η)^γ a
  refine ⟨ht,by linarith,by linarith,by linarith,by linarith,by linarith,hlo,hhi,?_⟩
  rwa [inv_mul_eq_div,one_le_div hb']

end Details

end Manuscript

#print axioms Manuscript.Details.radius_power
#print axioms Manuscript.Details.scale_time

