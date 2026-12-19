import checks.SpatialRestartCost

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

def integralPrice (B r : ℝ) := ∫ t in Ioc (0:ℝ) 1, spatialPrice B t * t^r

lemma price_meas (B) : Measurable (spatialPrice B) := by
  refine param_integral (μ := volume.restrict (Icc (-1:ℝ) 1))
    (h := fun t y => (max (√t) |y|)^(-B)) ?_
  unfold uncurry
  fun_prop

lemma price_budget (hB : 1 < B) (hr : -1 < slope B + r) :
    Budget (volume.restrict (Ioc (0:ℝ) 1)) (fun t => spatialPrice B t*t^r)
      (cost B r) := by
  refine (time_cost B hr zero_le_one).mono
    ((price_meas B).mul (by fun_prop)) ?_ ?_ |>.bigger (by rw [mul_one])
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans (spatial_bounds hB ht).1)
      (rpow_nonneg ht.1.le _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (spatial_bounds hB ht).2 (rpow_nonneg ht.1.le _)

lemma price_positive (hB : 1 < B) (hr : -1 < slope B + r) (hn : r ≤ 0) :
    2 ≤ integralPrice B r := by
  have h : (∫ _t in Ioc (0:ℝ) 1, (2:ℝ)) = 2 := by
    rw [setIntegral_const,smul_eq_mul,measureReal_def,volume_Ioc]
    norm_num
  refine h.symm.le.trans (integral_mono_ae (integrable_const _) (price_budget hB hr).int ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2)
    (one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 hn)).trans
      (mul_le_mul_of_nonneg_right (spatial_bounds hB ht).1 (rpow_nonneg ht.1.le _))

theorem price_finite (hB : 1 < B) (hr : -1 < slope B + r) :
    IntegrableOn (fun t => spatialPrice B t*t^r) (Ioc (0:ℝ) 1) ∧
      integralPrice B r ≤ cost B r := ⟨(price_budget hB hr).int,(price_budget hB hr).le⟩

end StableHeat.Selection

#print axioms StableHeat.Selection.price_budget
#print axioms StableHeat.Selection.price_positive
#print axioms StableHeat.Selection.price_finite

