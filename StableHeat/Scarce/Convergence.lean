import StableHeat.Scarce.Integral

/-! Continuity of the integrated fee, including motion of the center. -/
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

variable {F : ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ → ℝ} {v : ℕ → ℝ}
open Function (uncurry)


lemma kernel_limit (B) (ht : 0 < t) (y) (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => kernel B t (v n) y) atTop (𝓝 (kernel B t x y)) := by
  have hc : Continuous (fun z => distance t (y-z)) := by unfold distance; fun_prop
  exact ((hc.rpow_const (p := -B) (fun z => .inl (distance_pos ht _).ne')).tendsto _).comp hv

lemma fee_lim (hB : 1 < B) (hb : B < 3) (hm : Measurable (uncurry F))
    (hf : ∀ t y, F t y ∈ Icc (0:ℝ) 1) (hg : ∀ n, Measurable (uncurry (G n)))
    (hh : ∀ n t y, G n t y ∈ Icc (0:ℝ) 1) (hv : Tendsto v atTop (𝓝 x))
    (he : ∀ t > 0, ∀ᵐ y, Tendsto (fun n => G n t y) atTop (𝓝 (F t y))) :
    Tendsto (fun n => fee B (v n) (G n)) atTop (𝓝 (fee B x F)) := by
  simp only [fee_slice hB hb hm hf,fun n => fee_slice hB hb (hg n) (hh n) (v n)]
  have hi := (time_cost B (r := 0) (by unfold slope; linarith) zero_le_one).int
  simp only [rpow_zero,one_mul] at hi
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (charge_unit hB hb (hg n) (hh n) (v n)).int.integral_prod_left.aestronglyMeasurable)
      hi ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := slice_charge (F := G n) hB ht.1
      ((hg n).comp (measurable_const.prodMk measurable_id')) (fun y => (hh n _ _).1)
      zero_le_one (ae_of_all _ fun y => (hh n _ _).2) (v n)
    rw [norm_eq_abs,abs_of_nonneg (integral_nonneg_of_ae h.nn)]
    exact h.le
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine tendsto_integral_of_dominated_convergence (fun _ => (√t)^(-B)) (fun n =>
    ((charge_m B (v n) (hg n)).comp
      (measurable_const.prodMk measurable_id')).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with y
    rw [norm_eq_abs,charge,abs_of_nonneg (mul_nonneg (kernel_nn ..) (hh n t y).1)]
    exact (mul_le_of_le_one_right (kernel_nn ..) (hh n t y).2).trans
      (kernel_bound (by linarith) ht.1 _ _)
  filter_upwards [ae_restrict_of_ae (he t ht.1)] with y hy
  exact (kernel_limit B ht.1 y hv).mul hy

end StableHeat.Selection

