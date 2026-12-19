import checks.DeviationNorm

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {U V : SpaceTime} {ι : Type*} {L' : Filter ι} {X Y τ : ι → ℝ}

theorem log_cost (hf : Continuous f)
    (h : ∀ r ∈ Icc s t, ∀ y, V r y - U r y ≤ f (log r)/r) :
    Cost s t U V (∫ l in log s..log t, f l) := by
  refine ⟨fun r => ∫ l in log s..log r, f l,fun r => f (log r)/r,
    ⟨?_,?_⟩,by simp,h⟩
  · intro r hr
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable (log s) (log r)) hf.stronglyMeasurable.stronglyMeasurableAtFilter
      hf.continuousAt
    rw [div_eq_mul_inv]
    exact hd.comp r (hasDerivAt_log hr.ne')
  · intro r hr
    exact (hf.continuousAt.comp (continuousAt_log hr.ne')).div
      (continuousAt_id' r) hr.ne'

lemma deviation_le_norm (M : Model a) (he : 0 < ε) (hg : Data g)
    (hc : AtInfinity g) (l z) : logDefect a ε g l z ≤ maxDeviation a ε g l :=
  le_ciSup (tail_bounded (continuous_deviation M he hg)
    (deviation_escape M.ha he hg hc l)) z

lemma rate_abs_diff (M : Model a) (he : 0 < ε) (hg : Data g) (hc : AtInfinity g)
    (ht : 0 < t) (x) :
    |rateAt a (pulse a ε) g t x - potential a t x| ≤ maxDeviation a ε g (log t)/t := by
  have hh := deviation_le_norm M he hg hc (log t) (x/√t)
  rw [logDefect,Wg,exp_log ht,mul_div_cancel₀ _ (sqrt_pos_of_pos ht).ne'] at hh
  rw [le_div_iff₀ ht,← abs_of_pos ht,← abs_mul,abs_of_pos ht,potential,sub_mul,
    div_mul_cancel₀ _ ht.ne',mul_comm _ t]
  exact hh

end StableHeat.Mix

#print axioms StableHeat.Mix.log_cost
#print axioms StableHeat.Mix.deviation_le_norm
#print axioms StableHeat.Mix.rate_abs_diff

