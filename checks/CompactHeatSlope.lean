import checks.KernelSlopeGaussian

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}

lemma K_compact (ha : 0 < a) (ht : t ∈ Icc a b) (x : ℝ) :
    K t x ≤ (√b/√a) * K b x := by
  have hb := (ha.trans_le ht.1).trans_le ht.2
  have he : exp (-(x^2)/(2*t)) ≤ exp (-(x^2)/(2*b)) := by
    rw [neg_div,neg_div]
    exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg x)
      (by linarith [ht.1]) (by linarith [ht.2])))
  unfold K
  rw [← mul_assoc,show √b/√a*(Form.Z/√b) = Form.Z/√a by
    have := sqrt_pos.mpr hb; have := sqrt_pos.mpr ha; field_simp]
  exact mul_le_mul (div_le_div_of_nonneg_left Form.Z_pos.le (sqrt_pos.mpr ha)
    (sqrt_le_sqrt ht.1)) he (exp_pos _).le (div_nonneg Form.Z_pos.le (sqrt_nonneg _))

def gaussianCap (a b x : ℝ) := 4/a * (√(2*b)/√(2*a) * K (2*b) x)

theorem compact_gaussian (ha : 0 < a) (hab : a ≤ b) (y : ℝ) :
    Integrable (fun x => gaussianCap a b (x-y)) ∧
      ∀ t ∈ Icc a b, ∀ x, ‖deriv (fun r => K r (x-y)) t‖ ≤ gaussianCap a b (x-y) := by
  have hb : 0 < 2*b := by linarith
  refine ⟨((K_integrable hb y).const_mul _).const_mul _,?_⟩
  intro t ht x
  have hp := ha.trans_le ht.1
  rw [(kernel_slope hp _).deriv]
  apply (slope_gaussian hp _).trans
  exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) ha ht.1)
    (K_compact (by positivity : 0 < 2*a) ⟨by linarith [ht.1],by linarith [ht.2]⟩ _)
    (K_pos (by positivity) _).le (by positivity)

end Details

end Manuscript

#print axioms Manuscript.Details.K_compact
#print axioms Manuscript.Details.compact_gaussian

