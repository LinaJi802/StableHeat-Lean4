import checks.UniformProfileDecay

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}
open Mix
variable {L η d ε R : ℝ}
variable {C M : ℝ} {U V F₀ G₀ : SpaceTime}
open Shooting
variable {b l r : ℝ}

theorem local_gaussian_derivatives (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : d ∈ Ioo (0:ℝ) (1/2)) :
    ∃ C > 0, ∀ᶠ b in 𝓝 a, ∀ x : ℝ,
      |StableHeat.F b x| ≤ C * exp (-d*x^2) ∧
      |deriv (StableHeat.F b) x| ≤ |x| * (C * exp (-d*x^2)) ∧
      |deriv (deriv (StableHeat.F b)) x| ≤ (2*(p a+1)+x^2) * (C * exp (-d*x^2)) := by
  obtain ⟨C,hC,h⟩ := locally_uniform_gaussian ha hd
  refine ⟨C,hC,?_⟩
  filter_upwards [h,Shooting.near ha (lt_add_one (p a))] with b hb hp
  intro x
  have hu := hb.2 x
  rw [F_eq hb.1] at hu ⊢
  let P := canonical b hb.1
  obtain ⟨h₁,h₂⟩ := point_profile_slopes P (canonical_even hb.1) x
  rw [abs_of_pos (P.pos _)]
  refine ⟨hu,h₁.trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _)),h₂.trans ?_⟩
  exact mul_le_mul (by linarith only [hp.2]) hu (P.pos x).le
    (by nlinarith [one_lt_p ha])

lemma power_recovery (ha : a ∈ Ioo (1:ℝ) 2) (x : ℝ) :
    StableHeat.F a x = (StableHeat.W a x / a) ^ (p a) := by
  rw [F_eq ha,W_eq ha,StableHeat.Profile.W,
    mul_div_cancel_left₀ _ (zero_lt_one.trans ha.1).ne',StableHeat.Profile.w,
    ← rpow_mul ((canonical a ha).pos _).le,mul_comm (a-1),p_mul ha.1,rpow_one]

lemma physical_potential (ha : a ∈ Ioo (1:ℝ) 2) (x : ℝ) :
    StableHeat.W a x = potential a |x| := by
  rw [W_eq ha,potential_eq ha,StableHeat.Profile.W,StableHeat.Profile.W,
    StableHeat.Profile.w,StableHeat.Profile.w,(canonical a ha).even_abs (canonical_even ha)]

end Details

end Manuscript

#print axioms Manuscript.Details.local_gaussian_derivatives
#print axioms Manuscript.Details.power_recovery
#print axioms Manuscript.Details.physical_potential

