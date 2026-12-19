import checks.StepPredictions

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

/-- The first six copies of δ come from the sum over scales. The seventh
comes from the running drop on the current interval. -/
lemma seven_delta (hx : 0 < x) (hy : 0 < y)
    (hg : -D-6*δ*j ≤ height a x j) (hf : log (x/y) ≤ C+δ*j) :
    exp (-(D+C))*grid j^p a*exp (-7*δ*j) ≤ y := by
  have hp := rpow_pos_of_pos (grid_pos j) (p a)
  rw [← log_le_log_iff (by positivity) hy,log_mul (by positivity) (by positivity),
    log_mul (exp_pos _).ne' hp.ne',log_exp,log_exp]
  rw [height,log_div hx.ne' hp.ne'] at hg
  rw [log_div hx.ne' hy.ne'] at hf
  linarith only [hf,hg]

lemma absorb_loss (hd : 7*δ ≤ (β-p a)*log 2) (j : ℕ) :
    grid j^β ≤ grid j^p a * exp (-7*δ*j) := by
  have hp := grid_pos j
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_rpow hp,log_rpow hp,grid_log]
  linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg j)]

lemma interval_to_scale (hb : 0 < β) (hs : 0 ≤ s)
    (hi : grid J + s ≤ 2*grid j) :
    (2:ℝ)^(-β)*(grid J+s)^β ≤ grid j^β := by
  have hp := grid_pos j
  have hi' := grid_pos J
  rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_mul_le_iff₀ (by positivity),
    ← mul_rpow (by norm_num) hp.le]
  exact rpow_le_rpow (by positivity) hi hb.le

theorem path_chain (hx : 0 < x) (hy : 0 < y) (hb : 0 < β)
    (hg : -D-6*δ*j ≤ height a x j) (hf : log (x/y) ≤ C+δ*j)
    (hd : 7*δ ≤ (β-p a)*log 2) (hs : 0 ≤ s) (hi : grid J + s ≤ 2*grid j) :
    let B := D+C
    exp (-B)*grid j^p a*exp (-7*δ*j) ≤ y ∧
    exp (-B)*grid j^β ≤ exp (-B)*grid j^p a*exp (-7*δ*j) ∧
    2^(-β)*exp (-B)*(grid J+s)^β ≤ exp (-B)*grid j^β := by
  refine ⟨seven_delta hx hy hg hf,?_,?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (absorb_loss hd _) (exp_pos _).le
  rw [mul_comm _ (exp _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (interval_to_scale hb hs hi) (exp_pos _).le

end StableHeat.Restart

#print axioms StableHeat.Restart.seven_delta
#print axioms StableHeat.Restart.absorb_loss
#print axioms StableHeat.Restart.interval_to_scale
#print axioms StableHeat.Restart.path_chain

