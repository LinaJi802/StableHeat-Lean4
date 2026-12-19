import checks.BracketComponents
import checks.BackgroundSquare
import checks.FullGaussianWall
import checks.BackwardClock

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


open Smoothing

lemma slope_positive (ha : a ∈ Ioo (1:ℝ) 2) (H : RegularStart f g)
    (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (functionV a f z.1) z.2) (t,x) := by
  obtain ⟨B,_,hb⟩ := H.lap_bound ha (half_pos ht) (show t/2 ≤ t+1 by linarith)
  let U (t : ℝ) := deriv (functionV a f t)
  have he : U = slopeV a f g := by
    funext r y
    exact (H.first ha r y).deriv
  have hc : Tendsto (fun z : ℝ × ℝ => U z.1 x) (𝓝 (t,x)) (𝓝 (U t x)) := by
    rw [he]
    exact (H.slope_time ha x).continuousAt.tendsto.comp continuousAt_fst.tendsto
  have hv : Tendsto (fun z : ℝ × ℝ => B * |z.2-x|) (𝓝 (t,x)) (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero] using!
      (continuousAt_snd (p := (t,x))).tendsto.sub_const x |>.abs.const_mul B
  have hd : Tendsto (fun z : ℝ × ℝ => U z.1 z.2 - U z.1 x) (𝓝 (t,x)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hv
    filter_upwards [continuousAt_fst.eventually
      (Icc_mem_nhds (half_lt_self ht) (show t < t+1 by linarith))] with z hz
    rw [← Real.norm_eq_abs]
    have hh (y) : HasDerivAt (U z.1) (lap (functionV a f z.1) y) y :=
      ((absorption H.data ha).2.dxx z.1 ((half_pos ht).trans_le hz.1) y).hasDerivAt
    exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hh y).hasDerivWithinAt)
      (fun y _ => by rw [Real.norm_eq_abs]; exact hb _ hz y) (mem_univ x) (mem_univ z.2)
  simpa only [sub_add_cancel,zero_add] using! hd.add hc

theorem joint_slope (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (ht : 0 < t) (x) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (functionV a f z.1) z.2) (t,x) := by
  have hs := half_pos ht
  have hl := half_lt_self ht
  obtain ⟨g,hg⟩ := regular_start hf ha hs
  have hh := slope_positive ha hg (sub_pos.mpr hl) x
  have hm : ContinuousAt (fun z : ℝ × ℝ => (z.1-t/2,z.2)) (t,x) := by fun_prop
  refine (hh.comp (f := fun z : ℝ × ℝ => (z.1-t/2,z.2)) (x := (t,x)) hm).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hl)] with z hz
  simp only [Function.comp_apply,restart hf ha hs hz]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.slope_positive
#print axioms StableHeat.Growth.Sampling.joint_slope

