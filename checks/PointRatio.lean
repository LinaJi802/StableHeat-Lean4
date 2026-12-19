import checks.PointBarrier

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)
open StableHeat.Mix (resetTime SpatialDerivative SmoothStart linearSource)

lemma ratio_bound {p x y B C : ℝ} (hp : 0 < p) (hx : 0 ≤ x)
    (hB : 0 ≤ B) (hb : x ≤ B * √p) (hc : |y| ≤ C * √p) :
    |x/p*y| ≤ B*C := by
  rw [abs_mul,abs_of_nonneg (div_nonneg hx hp.le),div_mul_eq_mul_div,div_le_iff₀ hp]
  apply (mul_le_mul hb hc (abs_nonneg _) (mul_nonneg hB (sqrt_nonneg _))).trans_eq
  rw [mul_mul_mul_comm B, mul_self_sqrt hp.le]

lemma Evolution.contact (U : Evolution a L f u) (S : Setup a L) (hf : Initial f)
    (hk : SpatialDerivative (base a L) k) :
    Controlled (fun t x => u t x / base a L t x * k t x) := by
  refine ⟨(U.meas.div S.field.meas).mul hk.bound.meas,fun T hT => ?_⟩
  obtain ⟨B,hB,hb⟩ := U.below_root S hf hT
  obtain ⟨C,hC,hc⟩ := S.deriv_bound hT
  refine ⟨B*C,mul_nonneg hB hC,fun t ht x => ?_⟩
  exact ratio_bound (S.positive t x) (U.nn t x) hB (hb t ht x)
    (by rw [← (hk.dx t x).deriv];exact hc t ht x)

lemma reset_field (hu : SPDE.Field u) (s) : SPDE.Field (resetTime s u) := by
  obtain ⟨C,hC,hb⟩ := hu.bound
  exact ⟨hu.meas.comp ((measurable_fst.max measurable_const |>.add measurable_const).prodMk
    measurable_snd),fun _ => hu.space _,fun x => (hu.time x).comp
      (show Continuous (fun r : ℝ => max r 0+s) by fun_prop),
    C,hC,fun _ => hb _⟩

lemma reset_control (hu : Controlled u) (hs : 0 < s) : Controlled (resetTime s u) := by
  refine ⟨hu.meas.comp ((measurable_fst.max measurable_const |>.add measurable_const).prodMk
    measurable_snd),fun T hT => ?_⟩
  obtain ⟨C,hC,hb⟩ := hu.bound (T+s) (add_pos hT hs)
  exact ⟨C,hC,fun t ht => hb _ (add_le_add_left (max_le ht hT.le) _)⟩

lemma reset_derivative (hk : SpatialDerivative u k) (hs : 0 < s) :
    SpatialDerivative (resetTime s u) (resetTime s k) :=
  ⟨fun _ => hk.dx _,reset_control hk.bound hs,fun x =>
    (hk.time x).comp (show Continuous (fun r : ℝ => max r 0+s) by fun_prop)⟩

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.ratio_bound
#print axioms Manuscript.LinearEstimate.Evolution.contact
#print axioms Manuscript.LinearEstimate.reset_field
#print axioms Manuscript.LinearEstimate.reset_control
#print axioms Manuscript.LinearEstimate.reset_derivative

