import checks.NoExplosionBound

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
variable {n k : ℕ}


lemma liveStop_mono (a d μ) : Monotone (liveStop a d μ) := by
  intro i j h w
  exact Function.hittingAfter_set_antitone _ _ (Ici_subset_Ici.mpr (by exact_mod_cast h))

lemma jumps_leave (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hT : 0 ≤ T) :
    ∀ᵐ w ∂base a, ∀ᶠ n in atTop, ↑T < liveStop a d μ n w := by
  let A := {w | ¬ ∀ᶠ n in atTop, ↑T < liveStop a d μ n w}
  have hl : (base a).real A ≤ 0 := by
    refine ge_of_tendsto (no_explosion_limit ha hd μ hT) (Eventually.of_forall fun n =>
      measureReal_mono (fun w hw => ?_))
    exact le_of_not_gt fun h => hw (eventually_atTop.2
      ⟨n,fun m hm => h.trans_le (liveStop_mono _ _ _ hm w)⟩)
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top (base a) A)).mp
    (le_antisymm hl measureReal_nonneg))

theorem jumps_localize (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) :
    IsLocalizingSequence (HalfLine.shorten (flow a))
      (fun n => nnStop (liveStop a d μ n)) (base a) where
  isStoppingTime := fun n => nnStop_stopping (liveStop_stopping a d μ n)
  mono := ae_of_all _ fun w i j h => nnStop_mono (liveStop_mono _ _ _ h) w
  tendsto_top := by
    filter_upwards [ae_all_iff.mpr (fun m : ℕ =>
      jumps_leave ha hd μ (Nat.cast_nonneg m))] with w hw
    refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr => (hr.not_ge le_top).elim⟩
    lift r to ℝ≥0 using hr.ne
    obtain ⟨m,hm⟩ := exists_nat_gt (r:ℝ)
    filter_upwards [hw m] with n hn
    exact lt_of_not_ge fun h => hn.not_ge
      (((nnStop_le _ _ _).mp h).trans (WithTop.coe_le_coe.mpr hm.le))

theorem mass_by_fatou (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hT : 0 ≤ T) :
    Budget (base a) (fun w => mass (state a d μ T w)) (mass μ) := by
  refine Growth.Sampling.fatou_cap (fun n => preMass_budget ha hd μ n ⟨T,hT⟩)
    (Cut.mass_meas.comp (mstate a d μ measurable_const measurable_id')).aemeasurable
    (ae_of_all _ fun _ => mass_nn _) ?_
  filter_upwards [jumps_leave ha hd μ hT,wipe_ae a T] with w hw he
  filter_upwards [hw] with n hn
  change _ ≤ stoppedPreMass a d μ n w T
  rw [stoppedPreMass, ite_eq_left hn.le,he]

end Details

end Manuscript

#print axioms Manuscript.Details.liveStop_mono
#print axioms Manuscript.Details.jumps_leave
#print axioms Manuscript.Details.jumps_localize
#print axioms Manuscript.Details.mass_by_fatou

