import checks.LogChain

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

lemma crossingCost_floor (hC : 0 ≤ C) (hD : 0 ≤ D) (c d) :
    -crossingCost C D c d ≤ min (log c) (log d) := by
  unfold crossingCost
  linarith only [hC,hD,le_max_right (0:ℝ) (C+5*(D+1)-min (log c) (log d))]

theorem all_heights (hm : ∀ i ≤ J, 0 < M i) (hc : log c ≤ gammaAt a M J)
    (hb : StepBounds E U (gammaAt a M) d J)
    (hu : ∀ k ≤ J, (∑ j ∈ Finset.range k, U j) ≤ δ*k+D)
    (he : ∀ k ≤ J, ∀ i < k, -C - δ*k ≤ ∑ j ∈ Finset.Ico i k, (gainAt b M j - E j))
    (hC : 0 ≤ C) (hδ : 0 < δ) (hd : 6*δ ≤ 4-p a*log 2) (hi : i ≤ J) :
    -crossingCost C D c d - 6*δ*i ≤ gammaAt a M i := by
  have hD := hu 0 (Nat.zero_le _)
  simp only [Finset.range_zero,Finset.sum_empty,Nat.cast_zero,mul_zero,zero_add] at hD
  have hh := crossingCost_floor hC hD c d
  have h₀ := (sub_le_self (-crossingCost C D c d)
    (show 0 ≤ 6*δ*i by positivity)).trans hh
  rcases hi.eq_or_lt with h|h
  · subst i; exact h₀.trans ((min_le_left _ _).trans hc)
  by_cases hx : log d ≤ gammaAt a M i
  · exact h₀.trans ((min_le_right _ _).trans hx)
  obtain ⟨k,hk⟩ := least_crossing (gammaAt a M) d h
  obtain ⟨h₁,h₂,h₃⟩ := log_chain hk hm hc hb (hu k hk.2.1) (he k hk.2.1 i hk.1) hd
  exact h₃.trans (h₂.trans h₁)

end StableHeat.Restart

#print axioms StableHeat.Restart.crossingCost_floor
#print axioms StableHeat.Restart.all_heights

