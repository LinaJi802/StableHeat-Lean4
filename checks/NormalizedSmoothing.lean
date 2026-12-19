import checks.MaximumCorrection

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)
open StableHeat.Mix (resetTime SpatialDerivative SmoothStart linearSource)

lemma Width.enlarge (hw : Width d D u) (h : D ≤ C) : Width d C u :=
  ⟨hw.range,hw.nonneg.trans h,fun x => (hw.initial x).trans
    (mul_le_mul_of_nonneg_right h (exp_pos _).le)⟩

def Perturbed.free (U : Perturbed a L u) (S : Setup a L) : Subheat 1 u where
  heat := U.heat
  nn := U.nn
  bounded := U.bounded
  sub t ht x := (U.sub t ht x).trans (neg_nonpos.mpr
    (mul_nonneg (Linear.kill_nn S.ha S.hL.le (zero_lt_one.trans ht) _) (U.nn t ht.le _)))

theorem Subheat.final_smoothing (U : Subheat 1 u) (hw : Width d D u)
    (hs : 1 ≤ s) (a x) :
    u (exp 1*s) x * s^(Lambda a+1/2) * √(exp 1-1) ≤
      √(normSq (Details.conjugate (rescaled a u s))) * s^ρ a (Lambda a) := by
  have hp := zero_lt_one.trans_le hs
  have he := Real.one_lt_exp_iff.mpr zero_lt_one
  have hh := sqrt_pos_of_pos (sub_pos.mpr he)
  have h := U.smooth_energy hw hs (lt_mul_of_one_lt_left hp he) x
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (rpow_nonneg hp.le _)) hh.le).trans_eq ?_
  rw [norm_dilation hp,show exp 1 * s - s = (exp 1-1)*s by ring,
    Real.sqrt_mul (sub_nonneg.mpr he.le),sqrt_eq_rpow s,rpow_add hp,
    show ρ a (Lambda a) = Lambda a-γ a by unfold γ ρ;ring,rpow_sub hp]
  have hk := rpow_pos_of_pos hp (1/2:ℝ)
  have hg := rpow_pos_of_pos hp (γ a)
  field_simp

theorem Subheat.close_late (U : Subheat 1 u) (hw : Width d D u)
    (h : ∀ l ≥ 0, √(normSq (Details.conjugate (rescaled a u (exp l)))) ≤
        tailFactor d * D * exp (-ρ a (Lambda a)*l)) (ht : exp 1 ≤ t) (x) :
    u t x * t^(Lambda a+1/2) ≤ unitFactor a d * D := by
  have hs : 1 ≤ t / exp 1 := (one_le_div (exp_pos _)).mpr ht
  have hp := zero_lt_one.trans_le hs
  have he := h _ (log_nonneg hs)
  rw [mul_comm (-ρ _ _),exp_mul,exp_log hp,rpow_neg hp.le,← div_eq_mul_inv,
    le_div_iff₀ (rpow_pos_of_pos hp _)] at he
  have hh := sqrt_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one))
  have hf := (U.final_smoothing hw hs a x).trans he
  rw [mul_div_cancel₀ _ (exp_pos _).ne',← le_div_iff₀ hh,← div_mul_eq_mul_div] at hf
  unfold unitFactor
  rw [mul_right_comm _ _ D]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (hf.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.nonneg))
    (rpow_nonneg (exp_pos _).le _))
  rw [mul_assoc,← mul_rpow hp.le (exp_pos _).le,div_mul_cancel₀ _ (exp_pos _).ne']

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.Width.enlarge
#print axioms Manuscript.LinearEstimate.Perturbed.free
#print axioms Manuscript.LinearEstimate.Subheat.final_smoothing
#print axioms Manuscript.LinearEstimate.Subheat.close_late

