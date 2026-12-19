import checks.ConditionalDrop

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

def commonCost (b δ : ℝ) := max (reserve b δ) (-log (discountStep (δ/log 2)))

lemma common_nonneg (b) (hd : 0 < δ) : 0 ≤ commonCost b δ :=
  (reserve_nn b hd).trans (le_max_left _ _)

lemma cost_discount (b) (hd : 0 < δ) (i : ℕ) :
    exp (-(commonCost b δ + δ*(i+1))) ≤ discountStep (δ/log 2) * grid i^(δ/log 2) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hh := discountStep_pos (div_pos hd hp)
  have ht := grid_pos i
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,
    log_mul hh.ne' (rpow_pos_of_pos ht _).ne',log_rpow ht,grid_log]
  have he : (δ/log 2)*(-(i:ℝ)*log 2) = -δ*i := by field_simp
  rw [he]
  unfold commonCost
  linarith only [hd,le_max_right (reserve b δ) (-log (discountStep (δ/log 2)))]

theorem drops_all (q : Share H m₀) (b) (hd : 0 < δ) (J) :
    Likely Q₀ (1/50) (fun w => ∀ i < J,
      fallAt X Y J i w ≤ commonCost b δ + δ*(i+1)) := by
  let _ := q.prob
  let E (i : ℕ) := {w | commonCost b δ + δ*(i+1) < fallAt X Y J i w}
  have he (i) (hi : i ∈ Finset.range J) :
      (Q₀).real (E i) ≤ discountStep (δ/log 2) * grid i^(δ/log 2) :=
    (drop_probability q (Finset.mem_range.mp hi) _).trans (cost_discount b hd _)
  refine le_trans ?_ ((measureReal_biUnion_finset_le (μ := Q₀) (Finset.range J) E).trans
    ((Finset.sum_le_sum he).trans (drop_sum J _)))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw
  by_contra h
  exact hw (fun i hi => le_of_not_gt (fun hu =>
    h (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,hu⟩)))

end StableHeat.Restart

#print axioms StableHeat.Restart.common_nonneg
#print axioms StableHeat.Restart.cost_discount
#print axioms StableHeat.Restart.drops_all

