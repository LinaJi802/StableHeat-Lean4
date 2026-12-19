import checks.StoppedRatio

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! First moment on the event where χ is positive. The only
stochastic identity here is centering with Aᵤ at each cutoff.
The upper bound is deduced from the computed drift and Fatou. -/

namespace Windows
variable {Ω : Type*} (Q : Windows Ω)
def charged (a b L M : ℝ) (w : Ω) (u : ℝ) :=
  account a b L M (Q.T w) u (Q.Y w) (Q.logPi w) (Q.J w)
def kept (a b L M : ℝ) (w : Ω) (u : ℝ) :=
  retained a b L M (Q.T w) u (Q.Y w) (Q.logPi w) (Q.J w) (Q.terminal w u)
def localMoment (m : Ω → ℝ → ℝ) (C L M u : ℝ) (n : ℕ) (w : Ω) :=
  testedReduction C L M (Q.T w) u (Q.Y w) (Q.logPi w) (Q.J w) (m w) (Q.stop n w)
def slows (m : Ω → ℝ → ℝ) (l C : ℝ) (w : Ω) :=
  ∀ᵐ v ∂volume.restrict (Ioc (l/2) (Q.T w)),
    m w v ≤ C * (1 + Q.J w v) * exp (Q.logPi w v)
def exhausts (w : Ω) :=
  0 ≤ Q.T w ∧ ∀ᶠ n : ℕ in atTop, Q.stop n w = Q.T w
end Windows

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q Q' : Windows Ω} {m : Ω → ℝ → ℝ} {u M : ℝ}

structure MomentInput (P : Measure Ω) (Q : Windows Ω) (m : Ω → ℝ → ℝ)
    (l C L M : ℝ) : Prop where
  drift : ∀ᵐ u ∂days l L, ∀ᵐ w ∂P, gate L (Q.T w) M (Q.Y w) (Q.logPi w) u →
    ∀ n, IntegrableOn (reducedDrift C (u-L) (Q.J w) (Q.logPi w) (m w))
      (Ioc (u-L) (min u (Q.stop n w)))
  balance : ∀ᵐ u ∂days l L, ∀ n, Centered P (Q.localMoment m C L M u n)

lemma charged_at [IsProbabilityMeasure P] (hu : l/2+L ≤ u) (hL : 0 ≤ L)
    (hc : 0 ≤ C) (hb : 1 < b)
    (hg : ∀ᵐ w ∂P, Q.exhausts w ∧ Q.slows m l C w)
    (he : ∀ n, Centered P (Q.localMoment m C L M u n))
    (hi : AEMeasurable (fun w => Q.charged a b L M w u) P) :
    Budget P (fun w => Q.charged a b L M w u) (exp (M+C*price a b)) := by
  have hb₀ : Budget P (fun _ => exp (M+C*price a b)) (exp (M+C*price a b)) := by
    simpa only [probReal_univ,one_mul] using (Budget.constant P (exp_pos (M+C*price a b)).le)
  refine stopped_fatou hb₀ (fun n => (he n).scale (exp (C*price a b))) hi
    (ae_of_all _ fun _ => account_nn _ _ _ _ _ _ _ _ _) ?_ ?_
  · filter_upwards [hg] with w hw n
    rw [add_comm M,exp_add,← mul_add]
    exact mul_nonneg (exp_pos _).le
      (reduced_nonnegative hu hw.2 (cut_range hw.1.1 n).2 _ _)
  filter_upwards [hg] with w hw
  filter_upwards [hw.1.2] with n hn
  rw [add_comm M,exp_add,← mul_add,Windows.localMoment,hn]
  exact account_upper hu hw.2 hL hc hb _ _ _

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.MomentInput
#print axioms StableHeat.Growth.Sampling.charged_at

