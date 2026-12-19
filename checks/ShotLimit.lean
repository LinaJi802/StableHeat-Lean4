import checks.ShotCost
import StableHeat.Atoms.Sides

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Cut Cloud Heat Levy
variable {a d T t s r b x y h : ℝ} {μ η : SPDE.State} {ω : World} {p : Mark}

open Poisson

lemma shot_before (a d μ t x s ω) :
    shot a d μ t x s ω = Slab.before s (shot a d μ t x t ω) := by
  ext p
  by_cases h : p.1 < t
  · simp only [Slab.before,shot,reward,mem_Ioc]
    split_ifs <;> first | rfl | grind
  simp [Slab.before,shot,reward,interiorK,h]

lemma shot_strict (a d μ t x ω) :
    beforeStrict t (shot a d μ t x t ω) = shot a d μ t x t ω := by
  ext p
  by_cases h : p.1 < t <;> simp [beforeStrict,shot,reward,interiorK,h]

lemma shot_limit (a d μ t x) {ν : Measure Mark}
    (hi : Integrable (shot a d μ t x t ω) ν) :
    Tendsto (fun s => ∫ p, shot a d μ t x s ω p ∂ν) (𝓝[<] t)
      (𝓝 (∫ p, shot a d μ t x t ω p ∂ν)) := by
  have h := before_left hi t
  rw [shot_strict] at h
  exact h.congr' (.of_forall fun _ => by rw [← shot_before])

theorem compensated_shot_limit (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : SPDE.State)
    (ht : 0 < t) (x) :
    ∀ᵐ ω ∂base a, Tendsto (fun s => centered a (shot a d μ t x s) ω)
      (𝓝[<] t) (𝓝 (centered a (shot a d μ t x t) ω)) := by
  have h := shot_aware ha hd μ ht x
  filter_upwards [h.compensation.1,h.int.prod_right_ae] with ω hu hv
  exact (shot_limit _ _ _ _ _ hu).sub (shot_limit _ _ _ _ _ hv)

end Details

end Manuscript

#print axioms Manuscript.Details.shot_before
#print axioms Manuscript.Details.shot_strict
#print axioms Manuscript.Details.shot_limit
#print axioms Manuscript.Details.compensated_shot_limit

