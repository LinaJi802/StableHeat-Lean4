import checks.LimitingAmplitude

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

lemma actual_point_limit (ha : a ∈ Ioo (1:ℝ) 2) (x) :
    Tendsto (fun L : ℝ => pointV a L 1 x) atTop (𝓝 (StableHeat.F a x)) := by
  rw [F_eq ha]
  exact (canonical a ha).point_limit (canonical_even ha) x

theorem explicit_profile_lower (ha : a ∈ Ioo (1:ℝ) 2) (x : ℝ) :
    γ a ^ p a * exp (-(x^2)/2) ≤ StableHeat.F a x := by
  have e : (γ a ^ p a * Form.Z⁻¹) * K 1 x = γ a ^ p a * exp (-(x^2)/2) := by
    rw [K,sqrt_one,div_one,mul_one]
    have := Form.Z_pos
    field_simp
  rw [← e]
  refine le_of_tendsto_of_tendsto ((amplitude_limit ha).mul_const _) (actual_point_limit ha x) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  exact lower_after_smoothing ha hL zero_lt_one x

theorem explicit_point_upper (ha : a ∈ Ioo (1:ℝ) 2) (hd : d ∈ Ioo (0:ℝ) (1/2)) :
    ∃ C > 0, ∀ L ≥ 0, ∀ t > 0, ∀ x, pointV a L t x ≤ upperTrial a d C t x := by
  obtain ⟨C,hC,h⟩ := point_supersolution ha hd
  obtain ⟨hr,hs⟩ := h C le_rfl
  refine ⟨C,hC,fun L hL t ht x => ?_⟩
  have hi : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo (0:ℝ) t ∧ ∀ y, L*K s y ≤ upperTrial a d C s y := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht),
      hs L hL] with s h₁ h₂ h₃
    exact ⟨⟨h₁,h₂⟩,h₃⟩
  obtain ⟨s,hs',he⟩ := hi.exists
  have hu := point_mild ha hL
  exact barrier_le ha (hu.trajectory ha (Free.of_point hL)) (upper_trajectory hd.1 _ _) hu.nn
    (fun _ h y => (upper_pos h hC _ _ y).le) (fun _ _ _ => by simp [reaction]) hr
    hs'.1 hs'.2.le (fun y => (hu.within.le _ hs'.1 y).trans (he y)) x

theorem explicit_profile_upper (ha : a ∈ Ioo (1:ℝ) 2) (hd : d ∈ Ioo (0:ℝ) (1/2)) :
    ∃ C > 0, ∀ x : ℝ, StableHeat.F a x ≤ C * exp (-d*x^2) := by
  obtain ⟨C,hC,h⟩ := explicit_point_upper ha hd
  refine ⟨C,hC,fun x => le_of_tendsto (actual_point_limit ha x) ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
  simpa only [upperTrial_formula zero_lt_one,one_rpow,mul_one,div_one] using h L hL 1 zero_lt_one x

end Details

end Manuscript

#print axioms Manuscript.Details.actual_point_limit
#print axioms Manuscript.Details.explicit_profile_lower
#print axioms Manuscript.Details.explicit_point_upper
#print axioms Manuscript.Details.explicit_profile_upper

