import checks.GeneralAbsorption

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Smoothing

variable {a t : ℝ} {f g : ℝ → ℝ}

/-- The spatial derivative is continuous jointly in time and space.
At positive times the second spatial derivative has a uniform local bound. -/
lemma joint_gradient (h : RegularStart f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (functionV a f z.1) z.2) (t,x) := by
  have e : (fun z : ℝ × ℝ => deriv (functionV a f z.1) z.2) =
      fun z => slopeV a f g z.1 z.2 := funext fun z => (h.first ha z.1 z.2).deriv
  rw [e]
  obtain ⟨B,_,hb⟩ := h.lap_bound ha (half_pos ht) (show t/2 ≤ t+1 by linarith)
  let v := slopeV a f g
  have hc : Tendsto (fun z : ℝ × ℝ => v z.1 x) (𝓝 (t,x)) (𝓝 (v t x)) :=
    ((h.slope_time ha x).continuousAt.tendsto).comp continuousAt_fst.tendsto
  have hv : Tendsto (fun z : ℝ × ℝ => B * |z.2-x|) (𝓝 (t,x)) (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero] using!
      (continuousAt_snd (p := (t,x))).tendsto.sub_const x |>.abs.const_mul B
  have hd : Tendsto (fun z : ℝ × ℝ => v z.1 z.2 - v z.1 x) (𝓝 (t,x)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hv
    filter_upwards [continuousAt_fst.eventually (Icc_mem_nhds (half_lt_self ht)
      (show t < t+1 by linarith))] with z hz
    have hp := (half_pos ht).trans_le hz.1
    have hw := hb z.1 hz
    rw [h.laplace ha hp] at hw
    rw [← Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (h.second ha hp y).hasDerivWithinAt)
      (fun y _ => by rw [Real.norm_eq_abs];exact hw y) (mem_univ x) (mem_univ z.2)
  simpa only [sub_add_cancel,zero_add] using! hd.add hc

theorem gradient_mild {Q u : SpaceTime} (ha : a ∈ Ioo (1:ℝ) 2)
    (hQ : Free Q) (hu : Mild a Q u) (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (u z.1) z.2) (t,x) := by
  have hs := half_pos ht
  have hl := half_lt_self ht
  have hd : Data (u (t/2)) := ⟨hu.within.bb hQ hs,hu.nn _ hs⟩
  obtain ⟨w,hw⟩ := regular_start hd ha (half_pos hs)
  have hp : 0 < t-t/2-t/2/2 := by linarith
  have hh := joint_gradient hw ha hp x
  have hm : ContinuousAt (fun z : ℝ × ℝ => (z.1-t/2-t/2/2,z.2)) (t,x) := by fun_prop
  refine (hh.comp (f := fun z : ℝ × ℝ => (z.1-t/2-t/2/2,z.2)) (x := (t,x))
    hm).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually
    (lt_mem_nhds (show t/2/2+t/2 < t by linarith))] with z hz
  change t/2/2+t/2 < z.1 at hz
  simp only [comp_apply]
  rw [restart_mild ha hQ hu hs (show t/2 < z.1 by linarith),
    restart hd ha (half_pos hs) (show t/2/2 < z.1-t/2 by linarith)]

end Details

end Manuscript

#print axioms Manuscript.Details.joint_gradient
#print axioms Manuscript.Details.gradient_mild

