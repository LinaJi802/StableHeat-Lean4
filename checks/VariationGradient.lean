import checks.LaplaceStrength
import checks.HeatCurve

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE (Field lap Test mollify smoothen Lap eta eta_one eta_limit eta_test)
variable {U V : SpaceTime}

lemma SmoothStart.gradient (h : SmoothStart v F g) (hd : SpatialDerivative F G)
    (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (v z.1) z.2) (t,x) := by
  have e : (fun z : ℝ × ℝ => deriv (v z.1) z.2) =
      fun z => spatialSlope g F z.1 z.2 := funext fun z => (h.dx.dx z.1 z.2).deriv
  rw [e]
  obtain ⟨B,_,hb⟩ := h.lap_bound hd (half_pos ht) (show t/2 ≤ t+1 by linarith)
  let D := spatialSlope g F
  have hc : Tendsto (fun z : ℝ × ℝ => D z.1 x) (𝓝 (t,x)) (𝓝 (D t x)) :=
    ((h.dx.time x).continuousAt.tendsto).comp continuousAt_fst.tendsto
  have hv : Tendsto (fun z : ℝ × ℝ => B * |z.2-x|) (𝓝 (t,x)) (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero] using!
      (continuousAt_snd (p := (t,x))).tendsto.sub_const x |>.abs.const_mul B
  have hd : Tendsto (fun z : ℝ × ℝ => D z.1 z.2 - D z.1 x) (𝓝 (t,x)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hv
    filter_upwards [continuousAt_fst.eventually (Icc_mem_nhds (half_lt_self ht)
      (show t < t+1 by linarith))] with z hz
    have hp := (half_pos ht).trans_le hz.1
    have hw := hb z.1 hz
    rw [h.laplace hd hp] at hw
    rw [← Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (h.second hd hp y).hasDerivWithinAt)
      (fun y _ => by rw [Real.norm_eq_abs];exact hw y) (mem_univ x) (mem_univ z.2)
  simpa only [sub_add_cancel,zero_add] using! hd.add hc

lemma Input.B_gradient (H : Input a L f) (hL : 0 < L)
    (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (B a L f z.1) z.2) (t,x) := by
  have hs := half_pos ht
  have he := half_lt_self ht
  obtain ⟨g,hg⟩ := H.smoothStart hL hs
  obtain ⟨G,hG⟩ := H.source_gradient hL hs
  have h := hg.gradient hG (sub_pos.mpr he) x
  refine (h.comp (f := fun z : ℝ × ℝ => (z.1-t/2,z.2)) (x := (t,x))
    (by fun_prop)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds he)] with z hz
  simp only [Function.comp_apply,reset_exact hz]

end StableHeat.Mix

#print axioms StableHeat.Mix.SmoothStart.gradient
#print axioms StableHeat.Mix.Input.B_gradient

