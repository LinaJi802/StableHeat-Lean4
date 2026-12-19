import checks.StopRestart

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

/-- Array index i corresponds to the manuscript's j = i+1. -/
def prize (X Y : Path Ω) (b : ℝ) (J i) :=
  gainStep X Y b (epoch J (i+1)) (epoch J i)

def prediction (Q : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω) (b : ℝ) (J i) :=
  Q[prize X Y b J i | ℱ (epoch J (i+1))]

def differenceAt (Q : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω) (b : ℝ)
    (J i) (w : Ω) :=
  prize X Y b J i w - prediction Q ℱ X Y b J i w

lemma rewards (Q : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω) (K : ℝ) (J i) :
    prize X Y (K+1) J i =
      (fun w => min (K+1) (log (capital X Y (epoch J i) w / capital X Y (epoch J (i+1)) w))) ∧
    prediction Q ℱ X Y (K+1) J i = Q[prize X Y (K+1) J i | ℱ (epoch J (i+1))] :=
  ⟨rfl,rfl⟩

lemma diff_sign (Q : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω) (b : ℝ) (J i w) :
    differenceAt Q ℱ X Y b J i w = -surprises Q ℱ X Y b J i w :=
  (neg_sub _ _).symm

lemma floor_at (q : Share H m₀) (hb : 0 < b) (hi : i < J) :
    ∀ᵐ w ∂Q₀, -1 ≤ prediction Q₀ ℱ X Y b J i w :=
  q.mean_floor (epoch_nn hi) (epoch_anti J (Nat.le_succ i)) (epoch_mem hi.le).2 hb.le

lemma prize_moment (q : Share H m₀) (hb : 0 < b) (hi : i < J) :
    MemLp (prize X Y b J i) 2 Q₀ ∧
      (∫ w, prize X Y b J i w ^ 2 ∂Q₀) ≤ b^2+4 :=
  q.step_moment (epoch_nn hi) (epoch_anti J (Nat.le_succ i)) (epoch_mem hi.le).2 hb.le

end StableHeat.Restart

#print axioms StableHeat.Restart.rewards
#print axioms StableHeat.Restart.diff_sign
#print axioms StableHeat.Restart.floor_at
#print axioms StableHeat.Restart.prize_moment

