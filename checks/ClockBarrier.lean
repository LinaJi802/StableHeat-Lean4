import checks.ClockExit

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


/-- Lower bound from the stopped drift and the two good lower tails alone.
No assumption on the upper ceiling is needed. -/
theorem LogSample.boundary_lower (S : LogSample) (hl : 0 ≤ l) (hc : 0 ≤ C)
    (ht : l/2 ≤ S.stop l)
    (hd : RatesOn l (S.stop l) C S.P)
    (hi : IntegrableOn S.cost (Ioc (l/2) (S.stop l)))
    (hh : S.total l = 9*S.stop l)
    (h₁ : -l/10 ≤ log (S.G (l/2))) (h₂ : -l/10 ≤ S.mg l) :
    log (S.G (S.stop l)) ≥ -l/5-S.stop l + 7/18*(9*S.stop l) ∧
    -l/5-S.stop l + 7/18*(9*S.stop l) ≥ 21/10*S.stop l := by
  have hd' := (hd.total hc hl (by linarith : 0 ≤ S.stop l) hi hh.le).2.1
  rw [mg,max_eq_right ht] at h₂
  unfold total cost at hh
  exact ⟨by linarith only [hd',h₁,h₂,hh],by linarith only [ht]⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.LogSample.boundary_lower

