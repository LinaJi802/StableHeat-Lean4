import checks.SamplingClimb
import checks.ExceptionalByBracket
import checks.StoppedGain

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
open Side Growth
variable {b L R m₀ : ℝ} {A : Set Ω} {H : Twin N μ η X Y u v}
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j k : ℕ} {δ C c β ε : ℝ} {w : Ω}
variable [IsProbabilityMeasure P] {Q : Measure Ω} {K D d₀ x y : ℝ}
variable {M G U E : ℕ → ℝ}

local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y

theorem interval_rule_by_stopping (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (R L : ℝ) :
    ∃ b d, IntervalRule a R L b d := by
  obtain ⟨K,hk,d,hd,h⟩ := Sampling.one_interval_by_stopping.{0} ha hp R L
  refine ⟨K+1,d,add_pos hk one_pos,hd,?_⟩
  intro Q hQ μ η H h₀
  let q : Share H.twin (mass μ - mass η) := ⟨h₀.positive,rfl⟩
  have hg := (h q h₀.small h₀.background h₀.spread).2.2
  let F := gainStep (high.live Q) (low.live Q) (K+1) 0 1
  have he : L < ∫ w, F w ∂shifted Q.completion (high.live Q) (low.live Q) (mass μ - mass η) := by
    refine hg.trans_eq (integral_congr_ae ?_)
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le q.cap0] with w hw
    change min _ _ = capped _ (capital _ _ 0 w) _
    rw [hw]
    rfl
  rw [q.expect ⟨zero_le_one,le_rfl⟩ (H.twin.gain_read le_rfl zero_le_one (K+1)),
    lt_div_iff₀ q.positive] at he
  have hi := completion_integral Q (mresult (K+1)) MeasurableSet.univ
  rw [preimage_univ,setIntegral_univ,setIntegral_univ] at hi
  exact he.le.trans_eq hi

end StableHeat.Restart

#print axioms StableHeat.Restart.interval_rule_by_stopping

