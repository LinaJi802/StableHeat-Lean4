import checks.BackwardHeatRegularity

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
open scoped ContDiff

/-- Lines 471–478. All the derivative bounds for the actual reversed
log-Laplace test, uniformly up to and including both endpoints. -/
theorem backward_test_bounds (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f)
    (hs : ContDiff ℝ ∞ f) (h₁ : BB (deriv f)) (h₂ : BB (lap f)) (hT : 0 < T) :
    let v := SPDE.reverse T (functionV a f)
    Nonempty (SPDE.Backward a T v) ∧
    ∃ B ≥ 0, ∀ t ∈ Icc (0:ℝ) T, ∀ x,
      HasDerivAt (v t) (deriv (v t) x) x ∧
      HasDerivAt (deriv (v t)) (lap (v t) x) x ∧
      HasDerivWithinAt (fun r => v r x) (v t x ^ a - 1/2 * lap (v t) x) (Icc 0 T) t ∧
      |v t x| + |deriv (v t) x| + |lap (v t) x| + |v t x ^ a - 1/2 * lap (v t) x| ≤ B := by
  have h := contDiff_infty_iff_deriv.mp hs
  have k := contDiff_infty_iff_deriv.mp h.2
  have H : RegularStart f (deriv f) :=
    ⟨hf,h₁,fun x => (h.1 x).hasDerivAt,h.2.continuous⟩
  have hd : ∀ x, HasDerivAt (deriv f) (lap f x) x := fun x => (k.1 x).hasDerivAt
  obtain ⟨B,hB,hb⟩ := bounded_reverse ha H h₂ hd hT
  dsimp only
  refine ⟨⟨(SPDE.duhamel_function hf ha).to_backward (H.sol_field ha)
    (zero_lt_one.trans ha.1).le (fun r => (hf.sol ha r).nn) T⟩,B,hB,fun t ht x => ?_⟩
  refine ⟨(H.first ha _ _).differentiableAt.hasDerivAt,?_,
    backward_derivative ha H h₂ hd k.2.continuous ht x,hb t ht x⟩
  change HasDerivAt (deriv (functionV a f (T-t))) (lap (functionV a f (T-t)) x) x
  rcases (sub_nonneg.mpr ht.2).eq_or_lt with he|he
  · rw [← he,functionV_zero]
    exact hd x
  rw [H.laplace ha he,show deriv (functionV a f (T-t)) = slopeV a f (deriv f) (T-t) from
    funext fun y => (H.first ha _ y).deriv]
  exact H.second ha he x

end Details

end Manuscript

#print axioms Manuscript.Details.backward_test_bounds

