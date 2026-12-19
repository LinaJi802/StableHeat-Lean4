import checks.SumDropTails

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

def RewardBounds (Q : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω)
    (b δ : ℝ) (J : ℕ) (w : Ω) :=
  ∀ k ≤ J, ∀ i < k,
    -commonCost b δ - δ*k ≤ ∑ j ∈ Finset.Ico i k, differenceAt Q ℱ X Y b J j w

def FallBounds (X Y : Path Ω) (b δ : ℝ) (J : ℕ) (w : Ω) :=
  ∀ i < J, fallAt X Y J i w ≤ commonCost b δ + δ*(i+1)

theorem rewards_all (q : Share H m₀) (hb : 0 < b) (hd : 0 < δ) (J) :
    Likely Q₀ (1/50) (RewardBounds Q₀ ℱ X Y b δ J) := by
  let _ := q.prob
  refine (q.random_bound hb hd J).mono fun w hw k hk i hi => ?_
  have ht := (le_abs_self _).trans (hw k hk i hi)
  unfold partialSum at ht
  rw [Finset.sum_Ico_eq_sub _ hi.le]
  simp only [diff_sign,Finset.sum_neg_distrib,commonCost]
  linarith only [ht,le_max_left (reserve b δ) (-log (discountStep (δ/log 2)))]

theorem both_bounds (q : Share H m₀) (hb : 0 < b) (hd : 0 < δ) (J) :
    Likely Q₀ (2/50) (fun w =>
      RewardBounds Q₀ ℱ X Y b δ J w ∧ FallBounds X Y b δ J w) := by
  let _ := q.prob
  exact ((rewards_all q hb hd J).and (drops_all q b hd J)).weaken (by norm_num)

end StableHeat.Restart

#print axioms StableHeat.Restart.RewardBounds
#print axioms StableHeat.Restart.FallBounds
#print axioms StableHeat.Restart.rewards_all
#print axioms StableHeat.Restart.both_bounds

