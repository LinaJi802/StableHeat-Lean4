import checks.OrnsteinDominatingFunction

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
open Heat
variable {x t : ℝ}

lemma error_meas (hp : Smooth φ) (t : ℝ) :
    Measurable (fun x => (differenceQuotient φ t x - Details.generator φ x)^2) := by
  have h₀ : Measurable (ou t φ) :=
    (P_meas hp.bb.meas _).comp (measurable_const.mul measurable_id')
  have h₁ := hp.bb.meas
  have h₂ := hp.diff'.continuous.measurable
  have h₃ := hp.lap_cont.measurable
  change Measurable (fun x => ((ou t φ x - φ x) / t -
    (lap φ x / 2 - x * deriv φ x / 2)) ^ 2)
  fun_prop

theorem ou_generator_l2 (hp : Smooth φ) :
    (∀ t > 0, Integrable (fun x => ((ou t φ x - φ x)/t - Details.generator φ x)^2) m) ∧
    Tendsto (fun t => ∫ x, ((ou t φ x - φ x)/t - Details.generator φ x)^2 ∂m)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨F,hF,hb⟩ := error_envelope hp
  have h (t : ℝ) (ht : 0 < t) : ∀ᵐ x ∂m,
      ‖(differenceQuotient φ t x - Details.generator φ x)^2‖ ≤ F x :=
    ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hb t ht x
  refine ⟨fun t ht => hF.mono' (error_meas hp t).aestronglyMeasurable (h t ht),?_⟩
  have he : (∫ _ : ℝ, (0:ℝ) ∂m) = 0 := integral_zero _ _
  nth_rw 3 [← he]
  refine tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0:ℝ)) F
    (.of_forall fun t => (error_meas hp t).aestronglyMeasurable)
    (by filter_upwards [show Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ) from self_mem_nhdsWithin] with t ht; exact h t ht)
    hF (ae_of_all _ fun x => ?_)
  simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using
    ((ou_generator hp x).sub_const (Details.generator φ x)).pow 2

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.error_meas
#print axioms Manuscript.Sobolev.ou_generator_l2

