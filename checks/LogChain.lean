import checks.CrossingCost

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
variable [IsProbabilityMeasure P] {Q : Measure Ω} {K D d₀ x y : ℝ}
variable {M G U E : ℕ → ℝ}

local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y

def gammaAt (a : ℝ) (M : ℕ → ℝ) (i : ℕ) := height a (M i) i
def gainAt (b : ℝ) (M : ℕ → ℝ) (j : ℕ) := capped b (M (j+1)) (M j)

def crossingCost (C D c d : ℝ) := max 0 (C+5*(D+1)-min (log c) (log d))

/-- The three inequalities from the summation in Step 3, with the same index k. -/
theorem log_chain (h : FirstAbove (gammaAt a M) d J i k)
    (hm : ∀ i ≤ J, 0 < M i) (hc : log c ≤ gammaAt a M J)
    (hb : StepBounds E U (gammaAt a M) d J)
    (hu : (∑ j ∈ Finset.range k, U j) ≤ δ*k+D)
    (he : -C - δ*k ≤ ∑ j ∈ Finset.Ico i k, (gainAt b M j - E j))
    (hd : 6*δ ≤ 4-p a*log 2) :
    let B := crossingCost C D c d
    let S := gammaAt a M k + (∑ j ∈ Finset.Ico i k, gainAt b M j) -
      p a*((k:ℝ)-i)*log 2
    S ≤ gammaAt a M i ∧
    -B+(4-p a*log 2)*((k:ℝ)-i)-6*δ*k ≤ S ∧
    -B-6*δ*i ≤ -B+(4-p a*log 2)*((k:ℝ)-i)-6*δ*k := by
  refine ⟨sum_height h.1.le h.2.1 hm a b,?_,?_⟩
  · rw [Finset.sum_sub_distrib] at he
    have ht := h.gain hb hu
    have hf : C+5*(D+1)-min (log c) (log d) ≤ crossingCost C D c d := le_max_right _ _
    linarith only [he,h.base hc,ht,hf]
  have hi : (i:ℝ) ≤ k := Nat.cast_le.mpr h.1.le
  linarith only [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hi)]

end StableHeat.Restart

#print axioms StableHeat.Restart.gammaAt
#print axioms StableHeat.Restart.gainAt
#print axioms StableHeat.Restart.crossingCost
#print axioms StableHeat.Restart.log_chain

