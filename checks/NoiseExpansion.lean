import checks.OrnsteinCoordinate
import checks.GaussianPairing

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
open Heat
variable {x t : ℝ}

@[simp] lemma shrink_zero : shrink 0 = 1 := by simp [shrink]
@[simp] lemma spread_zero : spread 0 = 0 := by simp [spread]

lemma shrink_cont : Continuous shrink := by unfold shrink; fun_prop
lemma spread_cont : Continuous spread := by unfold spread; have := shrink_cont; fun_prop

def curvature (φ : ℝ → ℝ) (t x : ℝ) :=
  ∫ r in Ioc (0:ℝ) 1, 1/2 * P (spread t * r) (lap φ) (shrink t * x)

lemma curvature_zero (φ : ℝ → ℝ) (x : ℝ) :
    curvature φ 0 x = 1/2 * lap φ x := by
  simp [curvature,P_zero,Measure.real]

lemma curvature_cont (hp : Smooth φ) (x : ℝ) :
    Continuous (fun t => curvature φ t x) := by
  obtain ⟨B,hb⟩ := hp.lap_bb.bound
  refine continuous_of_dominated (F := fun t r => 1/2 * P (spread t * r) (lap φ) (shrink t * x))
    (bound := fun _ => 1/2*B) (fun t =>
      (continuous_const.mul ((P_time hp.lap_bb hp.lap_cont _).comp
        (continuous_const.mul continuous_id'))).aestronglyMeasurable)
    (fun t => ae_of_all _ fun r => ?_) (integrable_const _) (ae_of_all _ fun r => ?_)
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact mul_le_mul_of_nonneg_left (P_bound hb _ _) (by norm_num)
  apply continuous_const.mul
  refine continuous_of_dominated (F := fun t y => lap φ (shrink t * x + √(spread t*r)*y))
    (bound := fun _ => B) (fun t => (hp.lap_bb.integral _ _).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun y => ?_) (integrable_const _) (ae_of_all _ fun y => ?_)
  · rw [Real.norm_eq_abs]; exact hb _
  exact hp.lap_cont.comp ((shrink_cont.mul continuous_const).add
    ((spread_cont.mul continuous_const).sqrt.mul continuous_const))

lemma ou_expansion (hp : Smooth φ) (ht : 0 ≤ t) (x : ℝ) :
    ou t φ x = φ (shrink t * x) + spread t * curvature φ t x := by
  let g (r : ℝ) := 1/2 * P r (lap φ) (shrink t * x)
  have e := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1) g (spread t)
  rw [mul_zero,mul_one,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (spread_nn ht),smul_eq_mul] at e
  unfold g at e
  rw [hp.heat_increment (spread_nn ht)] at e
  rw [curvature,e,add_sub_cancel,ou]

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.curvature_zero
#print axioms Manuscript.Sobolev.curvature_cont
#print axioms Manuscript.Sobolev.ou_expansion

