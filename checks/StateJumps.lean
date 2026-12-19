import checks.CountableJumpsLemma
import StableHeat.Joint.Skeleton

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}

theorem state_jumps {Z : ℝ → State} (hz : IsCadlag Z) :
    {s | ¬ ContinuousAt Z s}.Countable := by
  let F := fun (n : ℕ) (q : ℚ) => M (mesh n) q ∘ Z
  have hc : (⋃ n : ℕ, ⋃ q : ℚ, {s | ¬ ContinuousAt (F n q) s}).Countable :=
    countable_iUnion fun n => countable_iUnion fun q => countable_right_jumps
      (hz.continuous_comp (Joint.M_cont (mesh_pos n) q)).isRightContinuous
  refine hc.mono ?_
  intro s hs
  by_contra hu
  have h₀ : leftLim Z s = Z s := by
    refine Joint.identify fun n q => ?_
    have hh : ContinuousAt (F n q) s := not_not.mp fun hn =>
      hu (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨q,hn⟩⟩)
    exact tendsto_nhds_unique (((Joint.M_cont (mesh_pos n) q).tendsto _).comp
      (hz.tendsto_nhdsLT_leftLim s)) (hh.continuousWithinAt (s := Iio s))
  refine hs (continuousAt_iff_continuous_left'_right'.mpr ⟨?_,hz.isRightContinuous s⟩)
  unfold ContinuousWithinAt
  rw [← h₀]
  exact hz.tendsto_nhdsLT_leftLim s

omit [IsProbabilityMeasure P] in
theorem left_values (hx : Solution N μ X u) :
    ∀ᵐ w ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      leftLim (fun t => X t w) s = X s w := by
  filter_upwards [hx.cadlag] with w hw
  have hc : ∀ᵐ s ∂volume, ContinuousAt (fun t => X (max t 0) w) s :=
    ae_iff.mpr ((state_jumps hw).measure_zero volume)
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hc] with s hs hs'
  have h' : ContinuousAt (fun t => X t w) s := by
    refine hs'.congr ?_
    filter_upwards [le_mem_nhds (show 0 < s from hs)] with r hr
    rw [max_eq_left hr]
  exact h'.continuousWithinAt.leftLim_eq

end Details

end Manuscript

#print axioms Manuscript.Details.state_jumps
#print axioms Manuscript.Details.left_values

