import checks.SplitCost

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

lemma scale_cost (ha : a ∈ Ioo (1:ℝ) 2) (hk : 0 < k) (hx : 0 ≤ x) :
    (∫ l, cost k (x*l) ∂nu a) = x^a * (cAlpha a * splitPower a k) := by
  rcases hx.eq_or_lt with h|hp
  · subst x
    simp [cost,zero_rpow (show a ≠ 0 from (zero_lt_one.trans ha.1).ne')]
  rw [← split_cost ha hk]
  have hi := cost_budget ha hk hp.le
  have hj : Integrable (cost k) (nu a) := by simpa using (cost_budget ha hk zero_le_one).int
  have hn : 0 ≤ᵐ[nu a] cost k :=
    (Levy.ae_pos a).mono fun _ hl => cost_nn hk.le hl.le
  rw [integral_eq_lintegral_of_nonneg_ae hi.nn hi.int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hn hj.aestronglyMeasurable,
    Both.substitution hp (by unfold cost; fun_prop),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (rpow_nonneg hp.le _)]
  simp only [mul_div_cancel₀ _ hp.ne']

def costConstant (a : ℝ) := cAlpha a * (1/(2-a)+1/(a-1))

lemma constant_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < costConstant a := by
  have h₁ := Levy.c_pos ha
  have h₂ : 0 < 2-a := sub_pos.mpr ha.2
  have h₃ : 0 < a-1 := sub_pos.mpr ha.1
  unfold costConstant
  positivity

theorem levy_cost_exact (ha : a ∈ Ioo (1:ℝ) 2) (hk : 0 < k) (hx : 0 ≤ x) :
    (∫ l, cost k (x*l) ∂nu a) = costConstant a * x^a * k^(1-a) := by
  rw [scale_cost ha hk hx,split_powers ha hk,costConstant]
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.scale_cost
#print axioms Manuscript.Details.constant_pos
#print axioms Manuscript.Details.levy_cost_exact

