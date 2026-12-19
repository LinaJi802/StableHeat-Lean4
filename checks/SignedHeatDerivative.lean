import checks.HeatOnSigned
import checks.SmoothedSlopeL1

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}

lemma signed_eq_jordan (ν : SignedMeasure ℝ) (ht : 0 < t) (x) :
    signedHeat t x ν = jordanHeat ν t x := by
  have he : signed (posState ν) - signed (negState ν) = ν :=
    ν.toSignedMeasure_toJordanDecomposition
  exact (congrArg (signedHeat t x) he.symm).trans (signed_pair (posState ν) (negState ν) ht x).2

lemma signed_slope (ν : SignedMeasure ℝ) (ht : 0 < t) (x) :
    HasDerivAt (fun r => signedHeat r x ν)
      (deriv (fun r => M r x (posState ν)) t - deriv (fun r => M r x (negState ν)) t) t := by
  have hd (μ : State) := (M_slope ht x μ).2.differentiableAt.hasDerivAt
  refine ((hd (posState ν)).sub (hd (negState ν))).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr
  exact signed_eq_jordan ν hr x

/-- The heat derivative acts from signed measures with the TV norm
to Lebesgue L¹, with an explicit constant. -/
theorem signed_slope_L1 (ν : SignedMeasure ℝ) (ht : 0 < t) :
    Integrable (fun x => deriv (fun r => signedHeat r x ν) t) ∧
    (∫ x, ‖deriv (fun r => signedHeat r x ν) t‖) ≤ 4/t * ν.totalVariation.real univ := by
  obtain ⟨hp,hm⟩ := slope_L1 ht (posState ν)
  obtain ⟨hn,hk⟩ := slope_L1 ht (negState ν)
  simp_rw [(signed_slope ν ht _).deriv]
  refine ⟨hp.sub hn,(integral_mono (hp.sub hn).norm (hp.norm.add hn.norm)
    (fun _ => norm_sub_le _ _)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hp.norm hn.norm,← total_mass_tv, mul_add]
  exact add_le_add hm hk

lemma signed_compact (ν : SignedMeasure ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ G : ℝ → ℝ, Integrable G ∧
      ∀ t ∈ Icc a b, ∀ x, ‖deriv (fun r => signedHeat r x ν) t‖ ≤ G x := by
  obtain ⟨p,hp,hm⟩ := slope_compact ha hab (posState ν)
  obtain ⟨n,hn,hk⟩ := slope_compact ha hab (negState ν)
  refine ⟨fun x => p x + n x,hp.add hn,fun u hu x => ?_⟩
  rw [(signed_slope ν (ha.trans_le hu.1) x).deriv]
  exact (norm_sub_le _ _).trans (add_le_add (hm u hu x) (hk u hu x))

end Details

end Manuscript

#print axioms Manuscript.Details.signed_eq_jordan
#print axioms Manuscript.Details.signed_slope
#print axioms Manuscript.Details.signed_slope_L1
#print axioms Manuscript.Details.signed_compact

