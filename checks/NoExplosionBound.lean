import checks.ExpectedStoppedMass

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Levy Cut Cloud
variable {a d v u x y z r t b s T R C : ℝ} {μ η : SPDE.State} {n k : ℕ}
  {ω : World} {p : Mark}

theorem stopped_count_bound (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (n : ℕ) (hT : 0 ≤ T) :
    (n:ℝ) * (base a).real {ω | liveStop a d μ n ω ≤ T} ≤
      cAlpha a / a * d^(-a) * expectedStopped a d T μ n ∧
    cAlpha a / a * d^(-a) * expectedStopped a d T μ n ≤
      cAlpha a / a * d^(-a) * T * mass μ := by
  have h := stopped_probability ha hd μ T n
  rw [gated_identity ha hd,← exposed_eq ha hd] at h
  have ht : exposed a d T μ n ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) (exposed_cap ha hd μ T n)
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) h
  obtain ⟨he,hb⟩ := exposed_real ha hd μ n hT
  have hc : cAlpha a/a * d^(-a) = Cut.count a d := div_mul_eq_mul_div _ _ _
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (count_pos ha hd).le,he] at hu
  rw [hc]
  exact ⟨hu,(mul_le_mul_of_nonneg_left hb (count_pos ha hd).le).trans_eq (by ring)⟩

lemma no_explosion_limit (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hT : 0 ≤ T) :
    Tendsto (fun n : ℕ => (base a).real {ω | liveStop a d μ n ω ≤ T}) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (f := fun n : ℕ => (base a).real {ω | liveStop a d μ n ω ≤ T})
    (g := fun n => (cAlpha a/a*d^(-a)*T*mass μ)/(n:ℝ))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨hu,hb⟩ := stopped_count_bound ha hd μ n hT
    exact (le_div_iff₀' (by exact_mod_cast hn : (0:ℝ) < n)).mpr (hu.trans hb)
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

end Details

end Manuscript

#print axioms Manuscript.Details.stopped_count_bound
#print axioms Manuscript.Details.no_explosion_limit

