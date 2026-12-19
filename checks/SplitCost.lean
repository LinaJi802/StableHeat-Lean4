import checks.RayIntegral
import StableHeat.Jump.Cost
import StableHeat.Both.Mark

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

def splitPower (a k : ℝ) :=
  (1/k)*(∫ t in Ioc (0:ℝ) k, t^(1-a)) + ∫ t in Ioi k, t^(-a)

lemma split_powers (ha : a ∈ Ioo (1:ℝ) 2) (hk : 0 < k) :
    splitPower a k = k^(1-a) * (1/(2-a)+1/(a-1)) := by
  rw [splitPower,Levy.power_Ioc (by linarith [ha.2]) hk.le,
    integral_Ioi_rpow_of_lt (by linarith [ha.1]) hk,show -a+1 = 1-a by ring,
    show 1-a+1 = 2-a by ring,show 2-a = 1-a+1 by ring,rpow_add_one hk.ne']
  have hu : 1-a = -(a-1) := by ring
  rw [hu,neg_div_neg_eq]
  have h₁ : 0 < a-1 := by linarith [ha.1]
  have h₂ : 0 < -(a-1)+1 := by linarith [ha.2]
  field_simp

lemma split_cost (ha : a ∈ Ioo (1:ℝ) 2) (hk : 0 < k) :
    (∫ l, cost k l ∂nu a) = cAlpha a * splitPower a k := by
  have hi : Integrable (cost k) (nu a) := by
    simpa using (cost_budget ha hk zero_le_one).int
  have he : (∫ l, cost k l ∂nu a) = ∫ l in Ioi 0, cost k l ∂nu a := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero (by
      filter_upwards [Levy.ae_pos a] with l hl
      exact fun h => (h hl).elim)]
  have hm : Disjoint (Ioc (0:ℝ) k) (Ioi k) :=
    Set.disjoint_left.mpr (fun _ h g => not_lt_of_ge h.2 g)
  rw [he,← Ioc_union_Ioi_eq_Ioi hk.le,setIntegral_union hm measurableSet_Ioi
    hi.integrableOn hi.integrableOn]
  have e₁ : (∫ l in Ioc 0 k, cost k l ∂nu a) =
      (∫ l in Ioc 0 k, l^2 ∂nu a) / k := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioc fun l hl => ?_
    exact min_eq_left ((div_le_iff₀ hk).mpr (by nlinarith [hl.1,hl.2]))
  have e₂ : (∫ l in Ioi k, cost k l ∂nu a) = ∫ l in Ioi k, l ∂nu a := by
    refine setIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
    exact min_eq_right ((le_div_iff₀ hk).mpr (by nlinarith [show k < l from hl]))
  rw [e₁,e₂,Levy.small ha hk,Levy.large ha hk,split_powers ha hk,
    show 2-a = 1-a+1 by ring,rpow_add_one hk.ne']
  have h₁ : 0 < a-1 := by linarith [ha.1]
  have h₂ : 0 < 1-a+1 := by linarith [ha.2]
  field_simp

end Details

end Manuscript

#print axioms Manuscript.Details.split_powers
#print axioms Manuscript.Details.split_cost

