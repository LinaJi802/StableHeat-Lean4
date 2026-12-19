import checks.ChargeAllTimes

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


/-- With an inclusive upper endpoint the compensated increment holds even
when the stopping time hits an atom. The stopping time can equal infinity. -/
theorem held_increment (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (τ : World → WithTop ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (fun w => held a d μ τ t w - held a d μ τ s w) =ᵐ[base a]
      centered a (through τ (charge a d μ s t)) := by
  filter_upwards [charge_times ha hd μ hs hst] with w hw
  rcases le_total (↑s : WithTop ℝ) (τ w) with h|h
  · have hl : s ≤ (capAt τ t w).untopD 0 := by
      rw [← WithTop.coe_le_coe (α := ℝ),← (coe_time_le (capAt_le τ t w)).1]
      exact le_min h (WithTop.coe_le_coe.mpr hst)
    rw [held_before h a d μ,centered,sumN,price,charge_cap]
    exact hw _ ⟨hl,(coe_time_le (capAt_le τ t w)).2⟩
  · have hz : through τ (charge a d μ s t) w = fun _ => 0 := by
      funext p
      by_cases hp : ↑p.1 ≤ τ w
      · have hu := WithTop.coe_le_coe.mp (hp.trans h)
        simp [through,charge,reward,hp,not_lt.mpr hu]
      · exact ite_eq_right hp
    rw [held_after h hst a d μ,sub_self,centered,sumN,price,hz,integral_zero,integral_zero,sub_zero]

lemma held_integrable_direct (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hτ : IsStoppingTime (flow a) τ) (h₀ : ∀ w, ↑(0:ℝ) ≤ τ w) (ht : 0 ≤ t) :
    Integrable (held a d μ τ t) (base a) := by
  have hi := (through_aware hτ (charge_aware ha hd μ le_rfl ht)).centered_int
  refine (hi.add (integrable_const (mass μ))).congr ?_
  filter_upwards [held_increment ha hd μ τ le_rfl ht] with w hw
  rw [Pi.add_apply,← hw,held_before (h₀ w) a d μ, state_zero,sub_add_cancel]

end Details

end Manuscript

#print axioms Manuscript.Details.held_increment
#print axioms Manuscript.Details.held_integrable_direct

