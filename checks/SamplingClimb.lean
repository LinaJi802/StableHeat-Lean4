import checks.LastCrossing

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
open Growth
variable {b L R m₀ : ℝ} {A : Set Ω} {H : Twin N μ η X Y u v}
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j k : ℕ} {δ C c β ε : ℝ} {w : Ω}
variable [IsProbabilityMeasure P]

local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y

lemma control_intervals {Q : Measure Ω} {D : ℝ} (hd : 0 < δ)
    (h₁ : PrefixBound (surprises Q ℱ X Y b J) J δ (reserve b δ) w)
    (h₂ : ∀ n ≤ J, ((exceptional X Y a ξ J n R w).card : ℝ) ≤ δ*n+D)
    (hk : k ≤ J) (hi : i ≤ k) :
    adjustment Q ℱ X Y a ξ b R J w k - adjustment Q ℱ X Y a ξ b R J w i ≤
      6*δ*k+(reserve b δ+5*D) := by
  have he : partialSum (surprises Q ℱ X Y b J) k w - partialSum (surprises Q ℱ X Y b J) i w ≤
      δ*k+reserve b δ := by
    rcases hi.eq_or_lt with h|h
    · rw [h,sub_self]
      exact add_nonneg (mul_nonneg hd.le (Nat.cast_nonneg _)) (reserve_nn b hd)
    exact (le_abs_self _).trans (h₁ k hk i h)
  unfold adjustment
  linarith only [he,h₂ k hk,Nat.cast_nonneg (α := ℝ) (exceptional X Y a ξ J i R w).card]

def floorMass (b d δ D c : ℝ) := exp (min (log c) (log d-5)-(reserve b δ+5*D))

theorem climb (q₀ : Share H m₀) (hg : IntervalRule a R 4 b d)
    (hd : 0 < δ) (hδ : 6*δ ≤ 4-p a*log 2) (hβ : 6*δ ≤ (β-p a)*log 2)
    (hc : 0 < c) (hx : Pin μ η m₀ ξ) (hi : c*grid J^p a ≤ m₀)
    {D : ℝ} (hb : Likely Q₀ (2/50) (fun w => ∀ n ≤ J,
      ((exceptional X Y a ξ J n R w).card : ℝ) ≤ δ*n+D)) :
    Likely Q₀ (3/50) (AtGrid Mₜ J β (floorMass b d δ D c)) := by
  let _ := q₀.prob
  have hw := q₀.random_bound hg.bound hd J
  have hn : ∀ᵐ w ∂Q₀, ∀ i ≤ J, 0 < Mₜ (epoch J i) w :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun hii => q₀.pos (epoch_mem hii)
  refine ((hw.and hb).weaken (by norm_num : (1:ℝ)/50+2/50 ≤ 3/50)).lift ?_
  filter_upwards [hn,valid_on_path q₀ hx hg J,Share.ae q₀.cap0] with w hpos hv h₀ hh
  have hs : c*grid J^p a ≤ branchMass X Y J w J := by simpa [branchMass,h₀]
  exact grid_height hg.small hc hδ hβ hpos hs hv
    (fun _ hk _ hii => control_intervals hd hh.1 hh.2 hk hii)

end StableHeat.Restart

#print axioms StableHeat.Restart.control_intervals
#print axioms StableHeat.Restart.climb

