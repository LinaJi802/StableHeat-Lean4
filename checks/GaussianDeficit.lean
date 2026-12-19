import checks.HolderStatistic

noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r h ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}



def pointGap (μ : State) (a L t x : ℝ) :=
  eval μ (diracTest a (2*L) t x) - eval μ (diracTest a L t x)

lemma pointGap_eq (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (ht : 0 < t) (μ x) :
    pointGap μ a L t x = ∫ y, pointV a (2*L) t (x-y) - pointV a L t (x-y) ∂(μ : Measure ℝ) := by
  have hd := mul_nonneg two_pos.le hL
  rw [pointGap,eval,eval,← integral_sub (dirac_data ha hd ht _).integrable
    (dirac_data ha hL ht _).integrable]
  apply integral_congr_ae
  filter_upwards with y
  rw [diracTest,diracTest,← neg_sub x y,Statement.pointV_even ha hd ht,
    Statement.pointV_even ha hL ht]

theorem gaussian_deficit (ha : a ∈ Ioo (1:ℝ) 2) (hk : k ∈ Ioo (0:ℝ) (1/2)) :
    ∃ C > 0, ∀ ε > 0, ∀ t > 0, ∀ x y,
      diracTest a (2*pulse a ε) t x y - diracTest a (pulse a ε) t x y ≤
        C*(ε/t)^ρ₀ * (t^(-p₀ a) * gaussianAt t x k y) := by
  obtain ⟨C,hC,h⟩ := point_deficit ha hk.2
  refine ⟨C,hC,fun ε he t ht x y => ?_⟩
  have hl := pulse_pos a he
  have hh := (h (pulse a ε*t^γ a) (by positivity) ((y-x)/√t)).2
  rw [pulse_rate ha he ht,rpow_neg ht.le,← div_eq_mul_inv,← div_rpow he.le ht.le] at hh
  refine (sub_le_sub (dirac_le_infinite ha
    (mul_nonneg two_pos.le hl.le) ht y x) le_rfl).trans ?_
  rw [infiniteTest,diracTest,point_scaling ha hl.le ht,← mul_sub,gaussianAt,
    mul_left_comm (C * _)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end StableHeat.Selection

#print axioms StableHeat.Selection.pointGap_eq
#print axioms StableHeat.Selection.gaussian_deficit

