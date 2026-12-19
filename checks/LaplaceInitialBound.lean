import checks.TimeDerivative
import checks.AbsorptionLipschitz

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

/-- Move one space derivative onto the initial slope. This removes the
singularity in the estimate at the terminal time of the backward test. -/
lemma laplace_full (t x) :
    lap (functionV a f t) x =
      Heat.P t j x - gradJ (slopeForce a f g) t x := by
  rcases lt_or_ge 0 t with ht|ht
  · rw [hf.laplace ha ht,curvature,gradient_follow hf.slope hj hd ht]
  rw [functionV_nonpos ht,P_nonpos ht,lap,show deriv f = g from funext
    fun y => (hf.dx y).deriv,(hd x).deriv]
  simp [gradJ,Ioc_eq_empty_of_le ht]

theorem laplace_initial_bound (hT : 0 < T) :
    ∃ B ≥ 0, ∀ t ≤ T, ∀ x, |lap (functionV a f t) x| ≤ B := by
  obtain ⟨B,hb⟩ := hj.bound
  obtain ⟨C,hC,hc⟩ := (hf.slopeForce_control ha).gradJ_bound hT
  refine ⟨B+C,add_nonneg ((abs_nonneg _).trans (hb 0)) hC,fun t ht x => ?_⟩
  rw [laplace_full ha hf hj hd]
  exact (abs_sub _ _).trans (add_le_add (P_bound hb _ _) (hc t ht x))

lemma laplace_initial_time (hc : Continuous j) (x : ℝ) :
    Continuous (fun t => lap (functionV a f t) x) := by
  simp_rw [laplace_full ha hf hj hd]
  exact (P_time hj hc x).sub ((hf.slopeForce_control ha).grad_time (hf.slopeForce_time ha) x)

end Details

end Manuscript

#print axioms Manuscript.Details.laplace_full
#print axioms Manuscript.Details.laplace_initial_bound
#print axioms Manuscript.Details.laplace_initial_time

