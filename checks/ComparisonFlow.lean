import checks.KillingClassical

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

def flow (u : SpaceTime) (t : ℝ) := u (t-1)

namespace Evolution
variable (U : Evolution a L f u) (S : Setup a L) (hf : Initial f)
include U S hf

def heat : ClassicalHeat 1 (flow u) where
  X t := deriv (u (t-1))
  XX t := deriv (deriv (u (t-1)))
  T t x := 1/2 * SPDE.lap (u (t-1)) x - source a L u (t-1) x
  cont := ((U.cont S hf.data hf.cont).comp
    (show Continuous (fun z : ℝ × ℝ => (z.1-1,z.2)) by fun_prop)).continuousOn
  dx t ht x := ((U.classical S hf).dx _ (sub_pos.mpr ht) x).hasDerivAt
  dxx t ht x := ((U.classical S hf).dxx _ (sub_pos.mpr ht) x).hasDerivAt
  dt t ht x := by
    simpa only [comp_def,mul_one,sub_eq_add_neg] using!
      ((U.classical S hf).dt _ (sub_pos.mpr ht) x).comp t ((hasDerivAt_id' t).sub_const 1)

lemma equation (ht : 1 < t) (x) :
    (U.heat S hf).residual t x = -(Linear.kill a L t x*flow u t x) := by
  have he := coeff_eq (sub_nonneg.mpr ht.le) a L x
  rw [sub_add_cancel] at he
  rw [← he]
  change 1/2 * SPDE.lap (u (t-1)) x - coeff a L (t-1) x * u (t-1) x -
    1/2 * SPDE.lap (u (t-1)) x = _
  unfold flow
  ring

def subsolution : Perturbed a L (flow u) where
  heat := U.heat S hf
  nn _ _ := U.nn _
  bounded _ _ := by
    obtain ⟨B,hb⟩ := hf.data.bound
    exact ⟨B,fun t _ x => (le_abs_self _).trans (U.abs_le hb (t-1) x)⟩
  sub _ ht x := (U.equation S hf ht x).le

theorem compare (V : Perturbed a L v) (hi : ∀ x, v 1 x ≤ f x) (ht : 1 ≤ t) (x) :
    v t x ≤ flow u t x := by
  refine V.heat.compare (U.heat S hf) V.bounded (fun _ _ => U.nn _) (fun z => ?_)
    (fun r hr => Linear.kill_nn S.ha S.hL.le (zero_lt_one.trans hr))
    V.sub (fun _ hr y => (U.equation S hf hr y).ge) ht x
  simpa only [flow,sub_self,U.initial] using hi z

end Evolution

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.flow
#print axioms Manuscript.LinearEstimate.Evolution.heat
#print axioms Manuscript.LinearEstimate.Evolution.equation
#print axioms Manuscript.LinearEstimate.Evolution.subsolution
#print axioms Manuscript.LinearEstimate.Evolution.compare

