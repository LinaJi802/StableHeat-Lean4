import checks.ContinuousExtension

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime} {U : GaussianSpace}
open scoped BoundedContinuousFunction
variable {F G : ℝ →ᵇ ℝ}

namespace FinalFlow
variable (H : FinalFlow Q s T V D)
include H

theorem smoothed_ae (U : GaussianSpace) :
    ⇑(H.smoothed U) =ᵐ[m] fun z => weight z * H.evolution U z := by
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp (dense_inclusion U)
  choose F hF using hw
  have hk (i : ℕ) : ⇑(H.smoothed (w i)) =ᵐ[m] fun z => weight z * H.evolution (w i) z := by
    rw [← hF i,H.smoothed_tests,H.on_tests]
    filter_upwards [H.outcome_ae (F i)] with z hz
    rw [H.endTest_eq,hz]
  obtain ⟨n,hn,h⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((H.evolution.continuous.tendsto _).comp ht)).exists_seq_tendsto_ae
  filter_upwards [h,ae_all_iff.mpr hk] with z hz he
  have ha := (continuous_eval_const (F := ℝ →ᵇ ℝ) z).tendsto (H.smoothed U)
  apply tendsto_nhds_unique ((ha.comp (H.smoothed.continuous.tendsto _)).comp
    (ht.comp hn.tendsto_atTop))
  exact (hz.const_mul (weight z)).congr' (.of_forall fun i => (he (n i)).symm)

def representative (U : GaussianSpace) (z : ℝ) := H.smoothed U z / weight z

theorem representative_cont (U : GaussianSpace) : Continuous (H.representative U) :=
  (H.smoothed U).continuous.div (by unfold weight; fun_prop) fun _ => (exp_pos _).ne'

theorem representative_ae (U : GaussianSpace) :
    H.representative U =ᵐ[m] ⇑(H.evolution U) := by
  filter_upwards [H.smoothed_ae U] with z hz
  rw [representative,hz,mul_div_cancel_left₀ _ (show weight z ≠ 0 from (exp_pos _).ne')]

end FinalFlow

end StableHeat.Gap

#print axioms StableHeat.Gap.FinalFlow.smoothed_ae
#print axioms StableHeat.Gap.FinalFlow.representative_cont
#print axioms StableHeat.Gap.FinalFlow.representative_ae

