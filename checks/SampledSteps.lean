import checks.ExceptionalSteps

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

lemma mean_at_epoch (q₀ : Share H m₀) (hx : Pin μ η m₀ ξ)
    (h : IntervalRule a R 4 b d) (hi : i < J) :
    ∀ᵐ w ∂Q₀, Mₜ (epoch J (i+1)) w ≤ d * grid (i+1)^p a →
      scaleBackground Y a ξ J (i+1) w ≤ R →
      radiusRatio X Y ξ J (i+1) w ≤ R →
      4 ≤ stepMean Q₀ ℱ X Y b (epoch J (i+1)) (epoch J i) w := by
  let D : Zoom a := ⟨epoch J (i+1),grid (i+1),ξ,H.ha,epoch_nn hi,grid_pos _⟩
  have he := D.mean q₀ hx ((epoch_step J i).trans_le (epoch_mem hi.le).2) h
  have hp : D.S + D.h = epoch J i := epoch_step J i
  rw [hp] at he
  exact he

lemma valid_on_path (q₀ : Share H m₀) (hx : Pin μ η m₀ ξ)
    (h : IntervalRule a R 4 b d) (J) :
    ∀ᵐ w ∂Q₀, ∀ i < J, ValidStep a d (branchMass X Y J w)
      (adjustment Q₀ ℱ X Y a ξ b R J w) i := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ?_
  have hn := q₀.mean_floor (epoch_nn hi) (epoch_anti J (Nat.le_succ i)) (epoch_mem hi.le).2 h.bound.le
  filter_upwards [hn,mean_at_epoch q₀ hx h hi] with w hw hh
  unfold ValidStep
  rw [adjustment_step]
  exact adjusted_step (b := b) hw hh

end StableHeat.Restart

#print axioms StableHeat.Restart.mean_at_epoch
#print axioms StableHeat.Restart.valid_on_path

