import checks.GaugedEndpoint

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime} {U : GaussianSpace}
open scoped BoundedContinuousFunction
variable {F G : ℝ →ᵇ ℝ}

structure FinalFlow (Q : Frame a) (s T : ℝ) (V : SpaceTime) (D : ℝ) : Prop
    extends DominatedFlow Q s T V D where
  long : s ≤ T/exp 1
  prefixCost : Cost s (T/exp 1) V (Mix.potential a) D

def smoothingC (a D : ℝ) := exp (Lambda a)*mehlerC * exp D

lemma smoothingC_nn (a D) : 0 ≤ smoothingC a D := by unfold smoothingC mehlerC; positivity

lemma final_flow (M : Model a) (he : 0 < ε) (hs : ε ≤ s) (ht : s ≤ T/exp 1)
    (hg : Data g) : FinalFlow M.toFrame s T (rateAt a (pulse a ε) g) M.fee := by
  have hp := (div_pos_iff_of_pos_right (exp_pos _)).mp ((he.trans_le hs).trans_le ht)
  exact ⟨model_flow M he hs (ht.trans (last_unit hp rfl).2.1.le) hg,ht,
    (model_flow M he hs ht hg).cost⟩

theorem FinalFlow.smoothing (H : FinalFlow Q s T V D)
    (h : Killed s T V u) (hb : Covered a s (u s))
    (hi : ⇑U =ᵐ[m] gauged a u s) (z) :
    exp (-(z^2)/2) * |gauged a u T z| ≤ smoothingC a D * ‖U‖ := by
  have ht := (last_unit H.positive rfl).2.1.le
  have Hp : Regime s (T/exp 1) V := ⟨H.hs,H.long,H.rate.restrict le_rfl ht,H.meas⟩
  obtain ⟨hf,he⟩ := regime_norm Q Hp (h.restrict le_rfl ht) H.prefixCost hb
  have hn := compare_norm hf.coeFn_toLp hi (exp_pos _).le he
  rw [smoothingC,mul_assoc]
  apply (final_unit_estimate H.positive rfl (h.restrict H.long le_rfl)
    (H.rate.restrict H.long le_rfl) hf z).trans
  exact mul_le_mul_of_nonneg_left hn (by unfold mehlerC; positivity)

end StableHeat.Gap

#print axioms StableHeat.Gap.final_flow
#print axioms StableHeat.Gap.FinalFlow.smoothing

