import checks.EnergySlope
import checks.GaussianInitial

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

lemma flat (D : ℝ) : Amplitude (fun _ => D) (fun _ => 0) :=
  ⟨fun t _ => hasDerivAt_const t D,fun _ _ => continuousAt_const⟩

def envelope (D d : ℝ) : ClassicalHeat 1 (fun t x => D*Linear.E d (x/√t)) :=
  ClassicalHeat.profile (flat D) (Linear.dE d) (Linear.ddE d)

lemma envelope_residual (ht : 0 < t) (hD : 0 ≤ D) (hd : d ∈ Icc (0:ℝ) (1/2)) (x) :
    0 ≤ (envelope D d).residual t x := by
  rw [envelope,ClassicalHeat.profile_residual]
  have he : 0 ≤ d-2*d^2 := by nlinarith [hd.1,hd.2]
  have h' : 0 ≤ (d-2*d^2)*(x/√t)^2 + d :=
    add_nonneg (mul_nonneg he (sq_nonneg _)) hd.1
  refine le_trans (b := D/t * (((d-2*d^2)*(x/√t)^2+d) * Linear.E d (x/√t))) ?_ ?_
  · exact mul_nonneg (div_nonneg hD ht.le) (mul_nonneg h' (exp_pos _).le)
  exact le_of_eq (by ring)

structure Width (d D : ℝ) (u : SpaceTime) : Prop where
  range : d ∈ Ioc (1/4:ℝ) (1/2)
  nonneg : 0 ≤ D
  initial : ∀ x, u 1 x ≤ D*Linear.E d x

theorem Subheat.gaussian (U : Subheat 1 u) (h : Width d D u) (ht : 1 ≤ t) (x) :
    u t x ≤ D*Linear.E d (x/√t) := by
  have hd : d ∈ Icc (0:ℝ) (1/2) := ⟨by linarith [h.range.1],h.range.2⟩
  refine U.heat.compare (envelope D d) U.bounded
    (fun r _ z => mul_nonneg h.nonneg (exp_pos _).le)
    (fun y => by simpa using h.initial y) (K₀:=fun _ _ => 0) (fun _ _ _ => le_rfl)
    (by simpa using U.sub) (fun r hr z => ?_) ht x
  rw [zero_mul,neg_zero]
  exact envelope_residual (zero_lt_one.trans hr) h.nonneg hd z

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.flat
#print axioms Manuscript.LinearEstimate.envelope
#print axioms Manuscript.LinearEstimate.envelope_residual
#print axioms Manuscript.LinearEstimate.Width
#print axioms Manuscript.LinearEstimate.Subheat.gaussian

