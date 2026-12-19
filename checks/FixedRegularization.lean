import checks.FixedScaleStatement
import checks.CorrectedEstimate
import checks.PropositionByCompactness

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Replacement
open StableHeat
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {a d s t T : ℝ} {μ : State} {X : Path Ω} {v : Density Ω} {N : Ω → Measure Mark}
  {R : HalfLine.Rain a P 𝓕} {φ : ℝ → ℝ} {I J : Process Ω}
variable [IsProbabilityMeasure P]

open Cutoff

set_option maxHeartbeats 700000 in
theorem regularizes (ha : a ∈ Ioo (1:ℝ) 2) : Regularizes.{u,u'} a (build a) := by
  intro Ω m P hP 𝓕 N hn μ
  refine ⟨?_,?_,?_⟩
  · intro d hd
    have he := Statement.cutoff_equation (bundle hn) ha hd μ
    exact ⟨(cutoff_iff (bundle hn)).mpr he,
      fun _ hη => Statement.cutoff_order (bundle hn) ha hd hη,fun T =>
        (Statement.representsL1 he.1 T).mono fun _ h => h.2,upper (bundle hn) ha hd μ⟩
  · intro Ω' m' Q hQ 𝓖 M Y v hm hy T
    have hw := (solution_iff (bundle hm) ha).mp hy
    exact ⟨(Statement.representsL1 hw.1 T).mono fun _ he => he.2,
      Mesh.compact_cutoff (bundle hn) ha hw T⟩
  intro T hT φ hs hk I J hi
  have he : Tendsto (fun d => 4 * printed a d T μ φ) (𝓝[>] 0) (𝓝 0) := by
    have hp := sub_pos.mpr ha.2
    have hc : Continuous (fun d => 4 * printed a d T μ φ) := by
      unfold printed
      exact continuous_const.mul (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hp.le))
    have hh := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa only [printed,zero_rpow hp.ne',mul_zero] using hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · exact .of_forall fun _ => integral_nonneg fun _ => sq_nonneg _
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact ((upper (bundle hn) ha hd μ T hT φ hs hk).2 _ _ (hi d hd)).2

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.regularizes

