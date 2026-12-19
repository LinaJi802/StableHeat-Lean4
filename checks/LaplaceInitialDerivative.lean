import checks.LaplaceInitialBound
import Mathlib.Analysis.Calculus.FDeriv.Extend

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}
open Smoothing
open SPDE (lap)
variable {j : ℝ → ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hf : RegularStart f g)
  (hj : BB j) (hd : ∀ x, HasDerivAt g (j x) x)
include ha hf hj hd

lemma absorption_speed_continuous (hc : Continuous j) (x : ℝ) :
    Continuous (fun t => 1/2 * lap (functionV a f t) x - functionV a f t x ^ a) :=
  (continuous_const.mul (laplace_initial_time ha hf hj hd hc x)).sub ((hf.force_field ha).time x)

/-- Right derivative at zero included. -/
theorem absorption_time (hc : Continuous j) (ht : 0 ≤ t) (x) :
    HasDerivWithinAt (fun r => functionV a f r x)
      (1/2 * lap (functionV a f t) x - functionV a f t x ^ a) (Ici 0) t := by
  rcases ht.eq_or_lt with h|h
  · subst t
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun r hr => (hf.positive_time ha hr x).differentiableAt.differentiableWithinAt)
      ((hf.sol_field ha).time x).continuousWithinAt self_mem_nhdsWithin ?_
    refine (((absorption_speed_continuous ha hf hj hd hc x).tendsto 0).mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hf.positive_time ha hr x).deriv.symm
  exact (hf.positive_time ha h x).hasDerivWithinAt

theorem absorption_time_bound (hT : 0 < T) :
    ∃ B ≥ 0, ∀ t ∈ Icc (0:ℝ) T, ∀ x, |1/2 * lap (functionV a f t) x -
      functionV a f t x ^ a| ≤ B := by
  obtain ⟨D,hD,hd'⟩ := laplace_initial_bound ha hf hj hd hT
  obtain ⟨C,hC,hc⟩ := (hf.force_field ha).bound
  refine ⟨1/2 * D + C,by positivity,fun t ht x => (abs_sub _ _).trans ?_⟩
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hd' t ht.2 x) (by norm_num)) (hc t x)

end Details

end Manuscript

#print axioms Manuscript.Details.absorption_speed_continuous
#print axioms Manuscript.Details.absorption_time
#print axioms Manuscript.Details.absorption_time_bound

