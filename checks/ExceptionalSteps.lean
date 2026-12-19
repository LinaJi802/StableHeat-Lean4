import checks.ScaledMean
import StableHeat.Climb.Grid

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

def flagged (X Y : Path Ω) (a ξ R : ℝ) (J i : ℕ) (w : Ω) : ℝ :=
  if R < max (scaleBackground Y a ξ J (i+1) w) (radiusRatio X Y ξ J (i+1) w) then 1 else 0

/-- Five is the difference between the lower bounds 4 and -1. -/
def adjustment (Q : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω) (a ξ b R : ℝ)
    (J : ℕ) (w : Ω) (k : ℕ) :=
  partialSum (surprises Q ℱ X Y b J) k w + 5*((exceptional X Y a ξ J k R w).card:ℝ)

omit m in
lemma flagged_count (X Y : Path Ω) (a ξ R : ℝ) (J k) (w) :
    (∑ i ∈ Finset.range k, flagged X Y a ξ R J i w) =
      ((exceptional X Y a ξ J k R w).card : ℝ) := by
  unfold flagged
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma adjustment_step (Q : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω) (a ξ b R : ℝ)
    (J : ℕ) (w : Ω) (i) :
    adjustment Q ℱ X Y a ξ b R J w (i+1) - adjustment Q ℱ X Y a ξ b R J w i =
      surprises Q ℱ X Y b J i w + 5 * flagged X Y a ξ R J i w := by
  simp only [adjustment,←flagged_count,partialSum,Finset.sum_range_succ]
  ring

lemma adjusted_step {x y m n e : ℝ} (hl : -1 ≤ e)
    (hg : m ≤ d → x ≤ R → y ≤ R → 4 ≤ e) :
    let Δ := e - capped b m n + 5 * (if R < max x y then (1:ℝ) else 0);
    -1 ≤ log (n/m) + Δ ∧ (m ≤ d → 4 ≤ log (n/m) + Δ) := by
  have h : capped b m n ≤ log (n/m) := min_le_right _ _
  dsimp only
  split_ifs with hx
  · constructor
    · linarith
    intro
    linarith
  have hy := max_le_iff.mp (not_lt.mp hx)
  constructor
  · linarith
  intro hm
  linarith [hg hm hy.1 hy.2]

end StableHeat.Restart

#print axioms StableHeat.Restart.flagged_count
#print axioms StableHeat.Restart.adjustment_step
#print axioms StableHeat.Restart.adjusted_step

