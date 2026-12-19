import checks.TimeRestartCost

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



open Function (uncurry)
variable {F G : ℝ → ℝ → ℝ}

lemma shifted_charge (hB : 1 < B) (hx : |x| ≤ 1/4) (hr : -1 < slope B + r)
    (hm : Measurable (uncurry F)) (hn : ∀ t y, 0 ≤ F t y) (hc : 0 ≤ C)
    (hu : ∀ t ∈ Ioc (0:ℝ) 1, ∀ y, F t y ≤ C*t^r) :
    Budget region (charge B x F) (C*integralPrice B r) := by
  have hg := price_budget hB hr
  have hp : Budget (volume.restrict (Ioc (0:ℝ) 1))
      (fun t => spatialPrice B t * t^r) (integralPrice B r) :=
    ⟨hg.nn,hg.int,le_rfl⟩
  refine Budget.prod (charge_m _ _ hm)
    (ae_of_all _ fun z => mul_nonneg (kernel_nn ..) (hn _ _)) (hp.scale hc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have he := (displaced_site hB ht.1 hx).mul_right (mul_nonneg hc (rpow_nonneg ht.1.le r))
  rw [mul_left_comm (spatialPrice B t) C] at he
  exact he.mono ((show Measurable (kernel B t x) by unfold kernel distance; fun_prop).mul
    (hm.comp (measurable_const.prodMk measurable_id')))
    (ae_of_all _ fun y => mul_nonneg (kernel_nn ..) (hn _ _))
    (ae_of_all _ fun y => mul_le_mul_of_nonneg_left (hu t ht y) (kernel_nn ..))

def slack (a B : ℝ) := min 1 ((3-B-2*ρ a (Lambda a))/4)

lemma admissible_slack (ha : a ∈ Ioo (1:ℝ) 2) (hb : B < 3-2*ρ₀) :
    slack a B ∈ Ioc (0:ℝ) 1 ∧ B+2*ρ₀+2*slack a B < 3 ∧
      -1 < slope B + (-ρ₀-slack a B) ∧ -ρ₀-slack a B ≤ 0 := by
  have hh : 0 < slack a B := lt_min zero_lt_one (by linarith)
  have he : slack a B ≤ (3-B-2*ρ₀)/4 := min_le_right _ _
  exact ⟨⟨hh,min_le_left _ _⟩,by linarith,by unfold slope; linarith,
    by linarith [(rates ha).1]⟩

end StableHeat.Selection

#print axioms StableHeat.Selection.shifted_charge
#print axioms StableHeat.Selection.admissible_slack

