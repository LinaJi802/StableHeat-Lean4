import StableHeat.Order

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

variable {a x T b : ℝ} {w u W U : ℝ → ℝ}

theorem profile_flux (P : StableHeat.Profile a) (x : ℝ) :
    HasDerivAt (fun t => deriv P.F t + t * P.F t)
      (2 * P.F x * (P.F x^(a-1) - 1/(a-1) + 1/2)) x := by
  have he : deriv P.F = P.D := funext fun y => (P.dF y).deriv
  rw [he]
  refine (P.dflux x).congr_deriv ?_
  unfold StableHeat.Profile.w γ p
  ring

structure TrialPair (a T : ℝ) (w u : ℝ → ℝ) : Prop where
  zero : u 0 = 0
  dw : ∀ x ∈ Icc 0 T, HasDerivWithinAt w ((a-1)*(u x-x)*w x) (Icc 0 T) x
  du : ∀ x ∈ Icc 0 T, HasDerivWithinAt u (1-2/(a-1)+2*w x+(x-u x)*u x) (Icc 0 T) x

lemma shot_pair (S : Shot a b) : TrialPair a 10 S.w S.u := ⟨S.init_u,S.dw,S.du⟩

lemma true_pair (P : StableHeat.Profile a) (T : ℝ) : TrialPair a T P.w P.U :=
  ⟨P.U_zero,fun x _ => (P.dw x).hasDerivWithinAt,fun x _ => (P.dU x).hasDerivWithinAt⟩

lemma pair_pos (h : TrialPair a T w u) (hw : 0 < w 0) (hx : x ∈ Icc 0 T) :
    0 < w x := by
  have hu : ContinuousOn u (Icc 0 T) := fun t ht => (h.du t ht).continuousWithinAt
  have he := cooperative (hx.1.trans hx.2) (f := w) (g := fun _ => 0)
    (A := fun t => (a-1)*(u t-t)) (B := fun _ => 0) (C := fun _ => 0) (D := fun _ => 0)
    (fun t ht => by simpa only [zero_mul,add_zero] using h.dw t ht)
    (fun t _ => by simp; exact hasDerivWithinAt_const _ _ _)
    hw.le le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (by fun_prop) continuousOn_const continuousOn_const continuousOn_const
  exact (he x hx).2.2 hw

end Details

end Manuscript

#print axioms Manuscript.Details.profile_flux
#print axioms Manuscript.Details.shot_pair
#print axioms Manuscript.Details.true_pair
#print axioms Manuscript.Details.pair_pos

