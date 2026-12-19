import checks.LinearSourceDerivative

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE (Field lap Test mollify smoothen Lap eta eta_one eta_limit eta_test)
variable {U V : SpaceTime}

namespace SmoothStart
variable (h : SmoothStart v F g) (hd : SpatialDerivative F G)
include h hd

lemma second (ht : 0 < t) (x) :
    HasDerivAt (spatialSlope g F t) (gradient t g x - gradJ G t x) x := by
  have he := (control h.forcing).grad_follow hd.bound hd.dx
  unfold spatialSlope
  rw [he]
  exact ((heat_gradient h.start.slope ht).1 x).sub (hd.bound.J_gradient _ _)

lemma laplace (ht : 0 < t) : lap (v t) = fun x => gradient t g x - gradJ G t x := by
  rw [lap,show deriv (v t) = spatialSlope g F t from funext fun x => (h.dx.dx t x).deriv]
  exact funext fun x => (h.second hd ht x).deriv

lemma lap_space (ht : 0 < t) : Continuous (lap (v t)) := by
  rw [h.laplace hd ht]
  exact (heat_gradient h.start.slope ht).2.sub (hd.bound.grad_space t)

lemma lap_time (ht : 0 < t) (x) : ContinuousAt (fun r => lap (v r) x) t := by
  have hc := gradient_time h.start.slope h.start.cont ht x
  refine (hc.sub (hd.bound.grad_time hd.time x).continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with r hr
  exact congrFun (h.laplace hd hr) x

lemma lap_bound (hs : 0 < s) (hst : s ≤ T) :
    ∃ B ≥ 0, ∀ t ∈ Icc s T, ∀ x, |lap (v t) x| ≤ B := by
  obtain ⟨B,hb⟩ := h.start.slope.bound
  have hB := (abs_nonneg _).trans (hb 0)
  obtain ⟨C,hC,hc⟩ := hd.bound.gradJ_bound (hs.trans_le hst)
  refine ⟨weightBound B s+C,add_nonneg (weight_nonneg hB s) hC,fun t ht x => ?_⟩
  rw [h.laplace hd (hs.trans_le ht.1)]
  refine (abs_sub _ _).trans (add_le_add ((gradient_bound hb t x).trans ?_) (hc t ht.2 x))
  have he := one_div_le_one_div_of_le (sqrt_pos_of_pos hs) (sqrt_le_sqrt ht.1)
  simp only [one_div] at he
  exact mul_le_mul_of_nonneg_right he (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hB)

end SmoothStart

end StableHeat.Mix

#print axioms StableHeat.Mix.SmoothStart.second
#print axioms StableHeat.Mix.SmoothStart.laplace
#print axioms StableHeat.Mix.SmoothStart.lap_time
#print axioms StableHeat.Mix.SmoothStart.lap_bound

