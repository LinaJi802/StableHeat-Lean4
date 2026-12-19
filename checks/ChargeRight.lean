import checks.HaltedCharge

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
variable {n k : ℕ}


lemma charge_short (a d μ s w) (ht : t ≤ T) :
    charge a d μ s t w = Slab.before t (charge a d μ s T w) := by
  funext p
  by_cases h : p.1 ≤ t
  · simp [charge,reward,Slab.before,h,h.trans ht]
  · simp [charge,reward,Slab.before,h]

lemma charge_right {ν : Measure Mark} (hi : Integrable (charge a d μ s T ω) ν) (ht : t < T) :
    Tendsto (fun u => ∫ p, charge a d μ s u ω p ∂ν) (𝓝[>] t)
      (𝓝 (∫ p, charge a d μ s t ω p ∂ν)) := by
  rw [charge_short a d μ s ω ht.le]
  refine (before_right hi t).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with u hu
  rw [charge_short a d μ s ω (le_of_lt hu)]

lemma charge_fixed (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ w ∂base a, mass (state a d μ t w) - mass (state a d μ s w) =
      centered a (charge a d μ s t) w := by
  filter_upwards [Cut.weak ha hd μ hs hst smooth_global_one] with w hw
  simpa [eval_one,drift,lap,charge,show ∀ ν : State, SPDE.eval ν (fun _ => 0) = 0 by
    simp [SPDE.eval]] using hw

lemma charge_rational (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hs : 0 ≤ s) :
    ∀ᵐ w ∂base a, ∀ t ∈ Joint.rat, s ≤ t → mass (state a d μ t w) - mass (state a d μ s w) =
      centered a (charge a d μ s t) w := by
  refine (ae_ball_iff (countable_range _)).mpr ?_
  intro t _
  by_cases h : s ≤ t
  · exact (charge_fixed ha hd μ hs h).mono fun _ hw _ => hw
  · exact ae_of_all _ fun _ ht => (h ht).elim

end Details

end Manuscript

#print axioms Manuscript.Details.charge_short
#print axioms Manuscript.Details.charge_right
#print axioms Manuscript.Details.charge_fixed
#print axioms Manuscript.Details.charge_rational

