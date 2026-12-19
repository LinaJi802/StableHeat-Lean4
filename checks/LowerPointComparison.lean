import checks.TrialTrajectories
import StableHeat.Heat.Deficit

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

lemma lower_start (ha : a ∈ Ioo (1:ℝ) 2) (hM : 0 < M) (hL : M < L) (ht : 0 < t) :
    ∃ s ∈ Ioo (0:ℝ) t, ∀ x, lowerTrial a M s x ≤ pointV a L s x := by
  have hp := (hM.trans hL).le
  obtain ⟨c,H⟩ := exists_cap ha (Free.of_point hp)
  have he : Tendsto (fun s => E c s * M) (𝓝[>] 0) (𝓝 M) := by
    simpa only [E_zero,one_mul] using!
      (((E_cont c).continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto.mul_const M)
  have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo (0:ℝ) t ∧ E c s * M < L := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht),
      he.eventually (gt_mem_nhds hL)] with s h₁ h₂ h₃
    exact ⟨⟨h₁,h₂⟩,h₃⟩
  obtain ⟨s,hs,hh⟩ := hs.exists
  refine ⟨s,hs,fun x => ?_⟩
  apply le_of_mul_le_mul_left _ (E_pos c s)
  refine le_trans ?_ (H.lower (point_mild ha hp) hs.1 x)
  rw [lowerTrial,point,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (lower_le ha hM hs.1) (E_pos c s).le).trans hh.le)
    (K_pos hs.1 x).le

lemma lower_comparison_lt (ha : a ∈ Ioo (1:ℝ) 2) (hM : 0 < M) (hL : M < L)
    (ht : 0 < t) (x : ℝ) : lowerTrial a M t x ≤ pointV a L t x := by
  obtain ⟨s,hs,h⟩ := lower_start ha hM hL ht
  have hp := (hM.trans hL).le
  have hu := point_mild ha hp
  exact barrier_le ha (lower_trajectory ha hM) (hu.trajectory ha (Free.of_point hp))
    (fun _ hr y => mul_nonneg (lower_positive ha hM hr).le (K_pos hr y).le) hu.nn
    (fun _ hr y => (point_subsolution ha hM hr y).2.1)
    (fun _ _ _ => by simp [reaction]) hs.1 hs.2.le h x

theorem lower_comparison (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 < L)
    (ht : 0 < t) (x : ℝ) : lowerTrial a L t x ≤ pointV a L t x := by
  have hc : ContinuousAt (fun M => lowerTrial a M t x) L := by
    have hb : ContinuousAt (fun M => lowerBracket a M t) L := by
      unfold lowerBracket
      fun_prop (disch := positivity)
    exact (hb.rpow_const (.inl (bracket_positive ha hL ht).ne')).mul continuousAt_const
  apply le_of_tendsto (hc.continuousWithinAt (s := Iio L)).tendsto
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hL)]
    with M hM hM'
  exact lower_comparison_lt ha hM' hM ht x

theorem lower_regularized (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 < L) (hη : 0 < η)
    (ht : 0 < t) (x : ℝ) :
    lowerTrial a L (t+η) x ≤ functionV a (point L η) t x :=
  (lower_comparison ha hL (add_pos ht hη) x).trans (point_vs_heat ha hL.le hη ht x)

end Details

end Manuscript

#print axioms Manuscript.Details.lower_start
#print axioms Manuscript.Details.lower_comparison_lt
#print axioms Manuscript.Details.lower_comparison
#print axioms Manuscript.Details.lower_regularized

