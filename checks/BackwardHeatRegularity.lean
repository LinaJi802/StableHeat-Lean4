import checks.LaplaceInitialDerivative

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

theorem backward_derivative (hc : Continuous j) (ht : t ∈ Icc (0:ℝ) T) (x) :
    HasDerivWithinAt (fun r => functionV a f (T-r) x)
      (functionV a f (T-t) x ^ a - 1/2 * lap (functionV a f (T-t)) x)
      (Icc (0:ℝ) T) t := by
  have hd' : HasDerivWithinAt (fun r => T - r) (-1) (Icc (0:ℝ) T) t :=
    ((hasDerivAt_id' t).const_sub T).hasDerivWithinAt
  have hh := (absorption_time ha hf hj hd hc (sub_nonneg.mpr ht.2) x).scomp t hd'
    (fun _ h => sub_nonneg.mpr h.2)
  simpa only [Function.comp_def,smul_eq_mul,neg_one_mul,neg_sub] using hh

lemma bounded_reverse (hT : 0 < T) :
    ∃ B ≥ 0, ∀ t ∈ Icc (0:ℝ) T, ∀ x,
      |functionV a f (T-t) x| + |deriv (functionV a f (T-t)) x| +
      |lap (functionV a f (T-t)) x| +
      |functionV a f (T-t) x ^ a - 1/2 * lap (functionV a f (T-t)) x| ≤ B := by
  obtain ⟨A,hA,h₁⟩ := (hf.sol_field ha).bound
  obtain ⟨D,hD,h₂⟩ := (hf.slope_control ha).bound T hT
  obtain ⟨B,hB,h₃⟩ := laplace_initial_bound ha hf hj hd hT
  obtain ⟨C,hC,h₄⟩ := absorption_time_bound ha hf hj hd hT
  refine ⟨A+D+B+C,by positivity,fun t ht x => ?_⟩
  have he : T-t ∈ Icc (0:ℝ) T := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [(hf.first ha (T-t) x).deriv,abs_sub_comm (functionV a f (T-t) x ^ a)]
  exact add_le_add (add_le_add (add_le_add (h₁ _ _) (h₂ _ he.2 _)) (h₃ _ he.2 _)) (h₄ _ he _)

end Details

end Manuscript

#print axioms Manuscript.Details.backward_derivative
#print axioms Manuscript.Details.bounded_reverse

