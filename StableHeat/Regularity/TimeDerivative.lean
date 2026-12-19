import StableHeat.Regularity.Spatial

/-! The time derivative of the mild solution. We remove a spatial
mollifier on strictly positive time intervals. No regularity at time
zero of the second derivative is assumed. -/
noncomputable section
namespace StableHeat.Smoothing
open Real Set Filter MeasureTheory Topology Heat
open Form (m)
variable {a b T s t r x C B : ℝ} {f g : ℝ → ℝ} {u F G : SpaceTime}


open SPDE (Field power lap Test mollify smoothen Lap eta eta_one eta_limit eta_test)

lemma moll_int {η : ℝ → ℝ} (he : Test η) (hf : BB f) (x) :
    Integrable (fun y => η y * f (x-y)) := by
  obtain ⟨B,hb⟩ := hf.bound
  refine (he.integrable.abs.mul_const B).mono'
    (he.meas.mul (hf.meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

lemma moll_follow {η : ℝ → ℝ} (he : Test η) (hf : BB f) (hg : BB g)
    (hd : ∀ x, HasDerivAt f (g x) x) :
    deriv (mollify η f) = mollify η g := by
  obtain ⟨B,hb⟩ := hg.bound
  funext x
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z y => η y * f (z-y)) (F' := fun z y => η y * g (z-y))
    univ_mem (.of_forall fun z => (moll_int he hf z).aestronglyMeasurable)
    (moll_int he hf x) (moll_int he hg x).aestronglyMeasurable ?_
    (he.integrable.abs.mul_const B) ?_).2.deriv
  · filter_upwards with y
    intro z _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  filter_upwards with y
  intro z _
  refine HasDerivAt.const_mul _ ?_
  simpa only [Function.comp_def,mul_one] using!
    (hd (z-y)).comp z ((hasDerivAt_id' z).sub_const y)

lemma smooth_increment {η : ℝ → ℝ} (d : SPDE.Duhamel u F) (hu : Field u) (hF : Field F)
    (he : Test η) (hs : 0 ≤ s) (hst : s ≤ t) (x) :
    (∫ r in Ioc s t, 1/2 * Lap (smoothen η u) r x - smoothen η F r x) =
      smoothen η u t x - smoothen η u s x := by
  have hl : Field (Lap (smoothen η u)) := by
    rw [hu.smooth_lap he]
    exact hu.smooth he.lap_test
  have hc := (continuous_const (y := (1:ℝ)/2)).mul (hl.time x)
  have hd := hc.sub ((hF.smooth he).time x)
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hd.intervalIntegrable 0 s) (hd.intervalIntegrable s t)
  simp only [Pi.sub_apply,Pi.mul_apply,intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_of_le hst,intervalIntegral.integral_of_le (hs.trans hst)] at h
  rw [d.mollified hu hF he hs x,d.mollified hu hF he (hs.trans hst) x] at h
  linarith only [h]

namespace RegularStart
variable (h : RegularStart f g) (ha : a ∈ Ioo (1:ℝ) 2)
include h ha

lemma moll_lap {η : ℝ → ℝ} (he : Test η) (ht : 0 < t) :
    Lap (smoothen η (functionV a f)) t = mollify η (lap (functionV a f t)) := by
  have hg := (h.slope_control ha).bb t
  have hd : BB (curvature a f g t) := by
    rw [← h.laplace ha ht]
    obtain ⟨B,_,hb⟩ := h.lap_bound ha ht le_rfl
    exact ⟨(h.lap_space ha ht).measurable,B,hb _ ⟨le_rfl,le_rfl⟩⟩
  rw [h.laplace ha ht,Lap,smoothen,lap,moll_follow he (h.data.sol ha t).toBB hg (h.first ha t),
    moll_follow he hg hd (h.second ha ht)]

lemma increment (hs : 0 < s) (hst : s ≤ t) (x) :
    (∫ r in Ioc s t, 1/2 * lap (functionV a f r) x - functionV a f r x ^ a) =
      functionV a f t x - functionV a f s x := by
  let V := functionV a f
  let A := force a f
  let L := fun (n : ℕ) (r : ℝ) =>
    1/2 * Lap (smoothen (eta n) V) r x - smoothen (eta n) A r x
  have hv := h.sol_field ha
  have hu := h.force_field ha
  obtain ⟨B,_,hb⟩ := h.lap_bound ha hs hst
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
        from h.moll_lap ha (eta_test n) (hs.trans hr.1)]
      have h₁ := (eta_test n).bound_mollify (hb r (Ioc_subset_Icc_self hr)) x
      have h₂ := (eta_test n).bound_mollify (hc r) x
      rw [eta_one,one_mul] at h₁ h₂
      refine (abs_sub _ _).trans (add_le_add ?_ h₂)
      rw [abs_mul,abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
      exact mul_le_mul_of_nonneg_left h₁ (by norm_num)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hp := hs.trans hr.1
    refine (((eta_limit (h.lap_space ha hp) x).const_mul ((1:ℝ)/2)).sub
      (eta_limit (hu.space r) x)).congr' ?_
    filter_upwards with n
    unfold L
    rw [show Lap (smoothen (eta n) V) r = _ from h.moll_lap ha (eta_test n) hp]
    rfl
  have he := (eta_limit (hv.space t) x).sub (eta_limit (hv.space s) x)
  exact tendsto_nhds_unique hh (he.congr' (.of_forall fun n =>
    (smooth_increment (SPDE.duhamel_function h.data ha) hv hu (eta_test n) hs.le hst x).symm))

theorem positive_time (ht : 0 < t) (x) :
    HasDerivAt (fun r => functionV a f r x)
      (1/2 * lap (functionV a f t) x - functionV a f t x ^ a) t := by
  let s := t/2
  have hs : 0 < s := half_pos ht
  have hl : s < t := half_lt_self ht
  let A := fun r => 1/2 * lap (functionV a f r) x - functionV a f r x ^ a
  have hc (r) (hr : 0 < r) : ContinuousAt A r :=
    (continuousAt_const.mul (h.lap_time ha hr x)).sub
      ((h.force_field ha).time x).continuousAt
  have hi : ContinuousOn A (Icc s (t+1)) :=
    fun r hr => (hc _ (hs.trans_le hr.1)).continuousWithinAt
  have h₁ := intervalIntegral.integral_hasDerivAt_right
    ((hi.mono (Icc_subset_Icc_right (show t ≤ t+1 by linarith))).intervalIntegrable_of_Icc hl.le)
    ⟨_,Icc_mem_nhds hl (by linarith : t < t+1),hi.aestronglyMeasurable measurableSet_Icc⟩ (hc t ht)
  refine (h₁.add_const (functionV a f s x)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hl] with r hr
  rw [intervalIntegral.integral_of_le hr.le]
  exact (sub_add_cancel _ _).symm.trans (congrArg (· + functionV a f s x) (h.increment ha hs hr.le x).symm)

end RegularStart
end StableHeat.Smoothing
