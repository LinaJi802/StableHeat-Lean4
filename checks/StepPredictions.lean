import checks.RescaledHeight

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

local notation "Δ₀" => differenceAt Q₀ ℱ X Y b J
local notation "W₀" => prize X Y b J
local notation "E₀" => prediction Q₀ ℱ X Y b J
local notation "Mⱼ" => branchMass X Y J
variable (q : Share H m₀)
include q

theorem mean_on_good (hx : Pin μ η m₀ ξ) (h : IntervalRule a R 4 b d) (hi : i < J) :
    ∀ᵐ w ∂Q₀, max (scaleBackground Y a ξ J (i+1) w) (radiusRatio X Y ξ J (i+1) w) ≤ R →
      gammaAt a (Mⱼ w) (i+1) ≤ log d → 4 ≤ E₀ i w := by
  let _ := q.prob
  filter_upwards [mean_from_ratio q hx h hi,epoch_height q hi ξ] with w hw hp hl hg
  have hv : 0 < grid (i+1)^p a := rpow_pos_of_pos (grid_pos _) _
  have he := (step_units H.ha ξ hi w X Y).2.2
  have hc : capital X Y (epoch J (i+1)) w / grid (i+1)^p a ≤ d := by
    rw [← he, hp]
    exact (exp_le_exp.mpr hg).trans_eq (exp_log h.small)
  exact hw ((div_le_iff₀ hv).mp hc)
    (max_le_iff.mp hl).1 (max_le_iff.mp hl).2

theorem conditional_bounds (hx : Pin μ η m₀ ξ) (h : IntervalRule a R 4 b d) (J) :
    ∀ᵐ w ∂Q₀, StepBounds (fun j => prediction Q₀ ℱ X Y b J j w)
      (fun j => flagged X Y a ξ R J j w) (gammaAt a (branchMass X Y J w)) d J := by
  have hl := ae_all_iff.mpr fun i => ae_all_iff.mpr fun (hi : i < J) => floor_at q h.bound hi
  have hg := ae_all_iff.mpr fun i => ae_all_iff.mpr fun (hi : i < J) => mean_on_good q hx h hi
  filter_upwards [hl,hg] with w hw hv
  refine ⟨hw,?_,?_⟩
  · intro j hj hh
    dsimp only [flagged]
    split_ifs with he
    · linarith only [hw j hj]
    simpa only [mul_zero,add_zero] using hv j hj (not_lt.mp he) hh.le
  intro j _
  dsimp only [flagged]
  split <;> norm_num

end StableHeat.Restart

#print axioms StableHeat.Restart.mean_on_good
#print axioms StableHeat.Restart.conditional_bounds

