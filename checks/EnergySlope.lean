import checks.GradientLoss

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

def potentialPart (a : ℝ) (u : SpaceTime) (t) := toll (StableHeat.W a) (state u t)

def slopeBound (a : ℝ) (u : SpaceTime) (s t : ℝ) :=
  2/s * (potentialPart a u t + StableHeat.W a 0 * (energy u s-energy u t)
    - Lambda a * energy u t - potentialPart a u s)

namespace Subheat
variable (U : Subheat s u)
include U

lemma estimate_step (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s)
    (hm : MemLp (state u s) 2 m) (ht : s < t) :
    (freeEnergy u s t - energy u s)/(t-s) ≤
      slopeBound a u s t + 2/s * potentialPart a u s := by
  obtain ⟨hf,h₁,h₂⟩ := U.sandwiched hs ht hm
  have h₃ := toll_change ha hf (U.free_mem hs ht hm) (U.compare_step hs ht)
  have h₅ := mul_le_mul_of_nonneg_left (sub_le_sub_right h₂ (energy u t))
    (Sobolev.potential_pos ha 0).le
  have h₆ := mul_le_mul_of_nonneg_left h₁ ((gamma_pos ha).trans (Lambda_bounds ha).1).le
  rw [← neg_sub,neg_div]
  refine (neg_le_neg (U.gradient_loss ha hs hm ht)).trans ?_
  rw [slopeBound,← mul_add,← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold potentialPart
  change toll (StableHeat.W a) (step u s t) - toll (StableHeat.W a) (state u t) ≤
    StableHeat.W a 0 * (freeEnergy u s t - energy u t) at h₃
  linarith only [h₃,h₅,h₆]

end Subheat

theorem Killed.energy_slope (U : Killed a s u) (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s)
    (hm : MemLp (state u s) 2 m) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] s, (energy u t-energy u s)/(t-s) ≤ slopeBound a u s t + ε := by
  filter_upwards [self_mem_nhdsWithin,U.sink_slope ha hs hm hε] with t ht h
  have h' := U.estimate_step ha hs hm ht
  unfold potentialPart at h'
  rw [sub_div] at h h' ⊢
  linarith only [h,h']

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.potentialPart
#print axioms Manuscript.LinearEstimate.slopeBound
#print axioms Manuscript.LinearEstimate.Subheat.estimate_step
#print axioms Manuscript.LinearEstimate.Killed.energy_slope

