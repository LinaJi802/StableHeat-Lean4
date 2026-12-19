import checks.ExactLogCost

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {U V : SpaceTime} {ι : Type*} {L' : Filter ι} {X Y τ : ι → ℝ}

theorem deviation_costs (M : Model a) (he : 0 < ε) (hg : Data g) (hc : AtInfinity g)
    (hs : 0 < s) (ht : s ≤ t) :
    let I := totalDeviation a ε g s t
    0 ≤ I ∧ Cost s t (rateAt a (pulse a ε) g) (potential a) I ∧
      Cost s t (potential a) (rateAt a (pulse a ε) g) I := by
  have hh := continuous_deviation_norm M he hg hc
  refine ⟨intervalIntegral.integral_nonneg (log_le_log hs ht) (fun l _ =>
    (abs_nonneg _).trans (deviation_le_norm M he hg hc l 0)),log_cost hh ?_,log_cost hh ?_⟩
  · intro r hr y
    rw [← neg_sub]
    exact (neg_le_abs _).trans (rate_abs_diff M he hg hc (hs.trans_le hr.1) y)
  · intro r hr y
    exact (le_abs_self _).trans (rate_abs_diff M he hg hc (hs.trans_le hr.1) y)

theorem deviation_change_of_time (hs : 0 < s) (ht : s ≤ t) (a ε g) :
    totalDeviation a ε g s t = ∫ r in s..t, maxDeviation a ε g (log r)/r := by
  simp only [totalDeviation,div_eq_mul_inv]
  have ha (x) (hx : x ∈ Ioo (min s t) (max s t)) : 0 < x :=
    hs.trans (by simpa only [min_eq_left ht] using hx.1)
  exact (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := log) (f' := fun x => x⁻¹) (g := maxDeviation a ε g)
    (by
      rw [uIcc_of_le ht]
      exact fun r hr => (continuousAt_log (hs.trans_le hr.1).ne').continuousWithinAt)
    (fun x hx => hasDerivAt_log (ha x hx).ne') fun x hx => (inv_pos.mpr (ha x hx)).le).symm

end StableHeat.Mix

#print axioms StableHeat.Mix.deviation_costs
#print axioms StableHeat.Mix.deviation_change_of_time

