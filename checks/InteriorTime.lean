import checks.InteriorDerivative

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

lemma moll_lap {η : ℝ → ℝ} (he : Test η) (ht : 0 < t) :
    Lap (smoothen η v) t = mollify η (lap (v t)) := by
  have hg := h.dx.bound.bb t
  have hb : BB (fun x => gradient t g x - gradJ G t x) := by
    rw [← h.laplace hd ht]
    obtain ⟨B,_,hB⟩ := h.lap_bound hd ht le_rfl
    exact ⟨(h.lap_space hd ht).measurable,B,hB _ ⟨le_rfl,le_rfl⟩⟩
  rw [h.laplace hd ht,Lap,smoothen,lap,moll_follow he (h.field.bb t) hg (h.dx.dx t),
    moll_follow he hg hb (h.second hd ht)]

lemma increment (hs : 0 < s) (hst : s ≤ t) (x) :
    (∫ r in Ioc s t, 1/2 * lap (v r) x - F r x) =
      v t x - v s x := by
  let V := v
  let A := F
  let L := fun (n : ℕ) (r : ℝ) =>
    1/2 * Lap (smoothen (eta n) V) r x - smoothen (eta n) A r x
  have hv := h.field
  have hu := h.forcing
  obtain ⟨B,_,hb⟩ := h.lap_bound hd hs hst
  obtain ⟨C,_,hc⟩ := hu.bound
  have hh : Tendsto (fun n => ∫ r in Ioc s t, L n r) atTop
      (𝓝 (∫ r in Ioc s t, 1/2*lap (V r) x - A r x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)/2*B+C)
      (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · have hi : Field (Lap (smoothen (eta n) V)) := by
        rw [hv.smooth_lap (eta_test _)]
        exact hv.smooth (eta_test _).lap_test
      exact ((continuous_const.mul (hi.time x)).sub
        ((hu.smooth (eta_test n)).time x)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      unfold L
      rw [Real.norm_eq_abs,show Lap (smoothen (eta n) V) r = _
        from h.moll_lap hd (eta_test n) (hs.trans hr.1)]
      have h₁ := (eta_test n).bound_mollify (hb r (Ioc_subset_Icc_self hr)) x
      have h₂ := (eta_test n).bound_mollify (hc r) x
      rw [eta_one,one_mul] at h₁ h₂
      refine (abs_sub _ _).trans (add_le_add ?_ h₂)
      rw [abs_mul,abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
      exact mul_le_mul_of_nonneg_left h₁ (by norm_num)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hp := hs.trans hr.1
    refine (((eta_limit (h.lap_space hd hp) x).const_mul ((1:ℝ)/2)).sub
      (eta_limit (hu.space r) x)).congr' ?_
    filter_upwards with n
    unfold L
    rw [show Lap (smoothen (eta n) V) r = _ from h.moll_lap hd (eta_test n) hp]
    rfl
  have he := (eta_limit (hv.space t) x).sub (eta_limit (hv.space s) x)
  exact tendsto_nhds_unique hh (he.congr' (.of_forall fun n =>
    (smooth_increment h.duhamel hv hu (eta_test n) hs.le hst x).symm))

theorem positive_time (ht : 0 < t) (x) :
    HasDerivAt (fun r => v r x)
      (1/2 * lap (v t) x - F t x) t := by
  let s := t/2
  have hs : 0 < s := half_pos ht
  have hl : s < t := half_lt_self ht
  let A := fun r => 1/2 * lap (v r) x - F r x
  have hc (r) (hr : 0 < r) : ContinuousAt A r :=
    (continuousAt_const.mul (h.lap_time hd hr x)).sub
      ((h.forcing).time x).continuousAt
  have hi : ContinuousOn A (Icc s (t+1)) :=
    fun r hr => (hc _ (hs.trans_le hr.1)).continuousWithinAt
  have h₁ := intervalIntegral.integral_hasDerivAt_right
    ((hi.mono (Icc_subset_Icc_right (show t ≤ t+1 by linarith))).intervalIntegrable_of_Icc hl.le)
    ⟨_,Icc_mem_nhds hl (by linarith : t < t+1),hi.aestronglyMeasurable measurableSet_Icc⟩ (hc t ht)
  refine (h₁.add_const (v s x)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hl] with r hr
  rw [intervalIntegral.integral_of_le hr.le]
  exact (sub_add_cancel _ _).symm.trans (congrArg (· + v s x) (h.increment hd hs hr.le x).symm)

end SmoothStart

end StableHeat.Mix

#print axioms StableHeat.Mix.SmoothStart.moll_lap
#print axioms StableHeat.Mix.SmoothStart.increment
#print axioms StableHeat.Mix.SmoothStart.positive_time

