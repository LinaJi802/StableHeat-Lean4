import checks.AllHeights
import checks.EpochByRatio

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


/-- Each dyadic interval, in rescaled coordinates. -/
def onStep (ha : a ∈ Ioo (1:ℝ) 2) (ξ : ℝ) (hi : i < J) : Zoom a :=
  ⟨epoch J (i+1),grid (i+1),ξ,ha,epoch_nn hi,grid_pos _⟩

omit m [IsProbabilityMeasure P] in
lemma step_units (ha : a ∈ Ioo (1:ℝ) 2) (ξ : ℝ) (hi : i < J) (w : Ω)
    (X Y : Path Ω) :
    let D := onStep ha ξ hi
    D.clock 0 = epoch J (i+1) ∧ D.clock 1 = epoch J i ∧
    capital (D.path X) (D.path Y) 0 w =
      capital X Y (epoch J (i+1)) w / grid (i+1)^p a := by
  let D := onStep ha ξ hi
  refine ⟨D.clock_zero,D.clock_one.trans (epoch_step J i),?_⟩
  rw [D.capital_eq,D.clock_zero,D.weight_eq,one_div,inv_mul_eq_div]
  rfl

theorem epoch_height (q : Share H m₀) (hi : i < J) (ξ : ℝ) :
    let D := onStep H.ha ξ hi
    ∀ᵐ w ∂Q₀, capital (D.path X) (D.path Y) 0 w =
      exp (gammaAt a (branchMass X Y J w) (i+1)) := by
  filter_upwards [q.pos (epoch_mem hi)] with w hw
  rw [(step_units H.ha ξ hi w X Y).2.2]
  exact (exp_log (div_pos hw (rpow_pos_of_pos (grid_pos _) _))).symm

end StableHeat.Restart

#print axioms StableHeat.Restart.step_units
#print axioms StableHeat.Restart.epoch_height

