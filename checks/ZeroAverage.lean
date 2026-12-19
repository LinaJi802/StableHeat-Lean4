import checks.PositiveAverage

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : SPDE.State} {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X : SPDE.Path Ω} {u : SPDE.Density Ω}

theorem weighted_limit (H : SPDE.Solution N μ X u)
    (hd : DensityPoint P X u s y) (hb : 0 < b) (hr : 0 < r) (x) :
    Integrable (fun w => exp (-(u s w y/b))*M r x (X s w)) P ∧
    Tendsto (fun η => ∫ w, exp (-(M η y (X s w)/b))*M r x (X s w) ∂P)
      (𝓝[>] 0) (𝓝 (∫ w, exp (-(u s w y/b))*M r x (X s w) ∂P)) := by
  have hi : Integrable (fun w => M r x (X s w)) P :=
    H.eval_integrable hd.1.le (heatTest_data hr x)
  have he (Y : Ω → ℝ) (hn : ∀ w, 0 ≤ Y w) (w) :
      ‖exp (-(Y w/b))*M r x (X s w)‖ ≤ M r x (X s w) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le (M_nn hr _ _))]
    exact mul_le_of_le_one_left (M_nn hr _ _) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (div_nonneg (hn _) hb.le)))
  refine ⟨hi.mono' (((H.predictable.sample s y).div_const b).neg.exp.aestronglyMeasurable.mul
    hi.aestronglyMeasurable) (ae_of_all _ (he _ (fun w => H.nonneg s w y))),?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun w => M r x (X s w))
    ?_ ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have hh : Integrable (fun w => M η y (X s w)) P :=
      H.eval_integrable hd.1.le (heatTest_data hη y)
    exact (Real.continuous_exp.comp_aestronglyMeasurable
      (hh.div_const b).aestronglyMeasurable.neg).mul hi.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact ae_of_all _ (he _ (fun w => M_nn hη y (X s w)))
  filter_upwards [hd.2] with w hw
  exact ((all_times hw).div_const b).neg.rexp.mul_const _

theorem zero_average (H : SPDE.Solution N μ X u) (hd : DensityPoint P X u s y)
    (hc : 0 < c) (hh : 0 < h) (hb : 0 < b)
    (he : ∀ η ∈ Ioc (0:ℝ) h, JointBound P X a c C s h b x (fun w => M η y (X s w))) :
    JointBound P X a c C s h b x (fun w => u s w y) := by
  obtain ⟨hi,ht⟩ := weighted_limit H hd hb (mul_pos hc hh) x
  refine ⟨hi,le_of_tendsto ht ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hh)] with η hη ht
  exact (he _ ⟨hη,ht.le⟩).2

end Details

end Manuscript

#print axioms Manuscript.Details.weighted_limit
#print axioms Manuscript.Details.zero_average

