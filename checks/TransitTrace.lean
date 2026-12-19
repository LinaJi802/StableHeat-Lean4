import checks.TransitTest

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

lemma past_filter (hs : s ∈ Ioc (0:ℝ) T) : 𝓝[<] s ≤ 𝓝[Icc 0 T] s := by
  refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (le_mem_nhds hs.1)]
    with t ht ht'
  exact ⟨ht',(le_of_lt ht).trans hs.2⟩

omit m in
lemma right_state {w : Ω} (hw : IsCadlag (fun r => X (max r 0) w))
    (hs : s ∈ Icc (0:ℝ) T) :
    Tendsto (fun r => X r w) (𝓝[Icc s T] s) (𝓝 (X s w)) := by
  have hi := (continuousWithinAt_Ioi_iff_Ici.mp (hw.isRightContinuous s)).tendsto
  rw [max_eq_left hs.1] at hi
  refine (hi.mono_left (nhdsWithin_mono _ Icc_subset_Ici_self)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact congrArg (fun t => X t w) (max_eq_left (hs.1.trans hr.1))

lemma Transit.trace (hf : Transit T f d) (H : Segment N μ X ξ T)
    (ha : a ∈ Ioo (1:ℝ) 2) :
    Trace P ℱ T (currentExp X f) (previousExp X f) := by
  refine ⟨⟨1,ae_of_all _ fun w s hs => ?_⟩,fun s hs =>
    (transform_meas (hf.data hs).meas (hf.data hs).nn).comp (H.adapted s hs.1),
    earlier_exp H ha hf.meas,?_,?_⟩
  · rw [← Real.norm_eq_abs]
    exact transform_bound (hf.data hs).nn _
  · filter_upwards [H.cadlag] with w hw s hs
    exact hf.vary hs (nhdsWithin_mono _ (Icc_subset_Icc_left hs.1)) (right_state hw hs)
  · filter_upwards [H.cadlag] with w hw s hs
    rw [previousExp,pre_eq hw hs.1]
    exact hf.vary (Ioc_subset_Icc_self hs) (past_filter hs) (prior_limit hw hs.1)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.right_state
#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.trace

