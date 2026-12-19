import checks.RewardsAtScale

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

lemma reward_diff (hb : 0 < b) (hi : i < J) :
    MemLp (Δ₀ i) 2 Q₀ ∧
    (Q₀[Δ₀ i | ℱ (epoch J (i+1))] =ᵐ[Q₀] fun _ => 0) := by
  let _ := q.prob
  have hv := (prize_moment q hb hi).1
  have hu := hv.condExp (m := ℱ (epoch J (i+1))) (by norm_num)
  refine ⟨hv.sub hu,?_⟩
  refine (condExp_sub (hv.integrable (by norm_num)) (hu.integrable (by norm_num))
    (ℱ (epoch J (i+1)))).trans ?_
  rw [condExp_of_stronglyMeasurable (ℱ.le _) stronglyMeasurable_condExp integrable_condExp]
  filter_upwards with w
  simp

lemma reward_orthogonal (hb : 0 < b) (hij : i < j) (hj : j < J) :
    (∫ w, Δ₀ j w * Δ₀ i w ∂Q₀) = 0 := by
  let _ := q.prob
  have hm := (Share.surprise_read H hj b m₀).mono (ℱ.mono (epoch_anti J hij)) le_rfl
  have hu := (prize_moment q hb (hij.trans hj)).1
  simp only [diff_sign,neg_mul_neg]
  exact orthogonal hm (q.surprise_lp hj hb) hu

lemma reward_square (hb : 0 < b) (hi : i ≤ J) :
    (∫ w, (∑ j ∈ Finset.range i, Δ₀ j w)^2 ∂Q₀) ≤ scatter (b^2+4) decayStep ^ 2 * i := by
  let _ := q.prob
  simp only [diff_sign,Finset.sum_neg_distrib,neg_sq]
  exact ((q.fluctuations hb J).variance i hi).2

end StableHeat.Restart

#print axioms StableHeat.Restart.reward_diff
#print axioms StableHeat.Restart.reward_orthogonal
#print axioms StableHeat.Restart.reward_square

