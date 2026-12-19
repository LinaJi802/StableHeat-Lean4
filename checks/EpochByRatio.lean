import checks.ExceptionalSteps
import checks.MeanFromConditionalLaw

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

lemma mean_from_ratio (q₀ : Share H m₀) (hx : Pin μ η m₀ ξ)
    (h : IntervalRule a R 4 b d) (hi : i < J) :
    ∀ᵐ w ∂Q₀, Mₜ (epoch J (i+1)) w ≤ d * grid (i+1)^p a →
      scaleBackground Y a ξ J (i+1) w ≤ R →
      radiusRatio X Y ξ J (i+1) w ≤ R →
      4 ≤ stepMean Q₀ ℱ X Y b (epoch J (i+1)) (epoch J i) w := by
  let D : Zoom a := ⟨epoch J (i+1),grid (i+1),ξ,H.ha,epoch_nn hi,grid_pos _⟩
  have he := D.mean_by_ratio q₀ hx ((epoch_step J i).trans_le (epoch_mem hi.le).2) h
  have hp : D.S + D.h = epoch J i := epoch_step J i
  rw [hp] at he
  exact he

/-- The unscaled record itself also has the stated likelihood ratio,
with both times written as in Lemma 4.2. -/
theorem epoch_conditional_law (q : Share H m₀) (hi : i < J) :
    letI := q.prob
    ∀ᵐ k ∂(Q₀).map (archive N X Y (epoch J (i+1))), 0 < balance k ∧
      condDistrib (archive N X Y (epoch J i)) (archive N X Y (epoch J (i+1))) Q₀ k =
      (condDistrib (archive N X Y (epoch J i)) (archive N X Y (epoch J (i+1))) P k).withDensity
        (fun r => ENNReal.ofReal (balance r / balance k)) := by
  exact conditional_capital q (epoch_nn hi) (epoch_anti J (Nat.le_succ i))
    (epoch_mem hi.le).2 (archive_read N H.high.adapted H.low.adapted (epoch_nn hi))
    (archive_read N H.high.adapted H.low.adapted (epoch_nn hi.le)) balance_read
    balance_read EventuallyEq.rfl EventuallyEq.rfl

end StableHeat.Restart

#print axioms StableHeat.Restart.mean_from_ratio
#print axioms StableHeat.Restart.epoch_conditional_law

