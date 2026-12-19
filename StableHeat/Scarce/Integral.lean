import StableHeat.Scarce.Kernel

/-! Parabolic integration against the density test. The time exponent is integrable exactly under the packing restriction. -/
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


abbrev region := (volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict site)
def charge (B x : ℝ) (F : ℝ → ℝ → ℝ) (z : ℝ × ℝ) := kernel B z.1 x z.2 * F z.1 z.2
def fee (B x : ℝ) (F : ℝ → ℝ → ℝ) := ∫ z, charge B x F z ∂region
def slope (B : ℝ) := (1-B)/2
def cost (B r : ℝ) := unit B/(slope B+r+1)

instance site_finite : IsFiniteMeasure (volume.restrict site) := by unfold site; infer_instance
lemma region_le : region ≤ spacetime :=
  Measure.prod_mono (Measure.restrict_mono (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1) le_rfl) Measure.restrict_le_self

lemma charge_m (B x) (hm : Measurable (uncurry F)) : Measurable (charge B x F) := by
  refine Measurable.mul (f := fun z : ℝ × ℝ => kernel B z.1 x z.2) ?_ hm
  unfold kernel distance
  fun_prop

lemma slice_charge (hB : 1 < B) (ht : 0 < t) (hm : Measurable (F t)) (hn : ∀ y, 0 ≤ F t y)
    (hc : 0 ≤ C) (hu : ∀ᵐ y ∂volume.restrict site, F t y ≤ C) (x) :
    Budget (volume.restrict site) (fun y => charge B x F (t,y)) (unit B*t^slope B*C) := by
  refine ((site_budget hB ht x).mul_right hc).mono
    (Measurable.mul (show Measurable (kernel B t x) by unfold kernel distance; fun_prop) hm)
    (ae_of_all _ fun y => mul_nonneg (kernel_nn ..) (hn y)) ?_
  filter_upwards [hu] with y hy
  exact mul_le_mul_of_nonneg_left hy (kernel_nn ..)

lemma time_cost (B : ℝ) (hr : -1 < slope B + r) (hc : 0 ≤ C) :
    Budget (volume.restrict (Ioc (0:ℝ) 1)) (fun t => unit B*t^slope B*(C*t^r)) (cost B r*C) := by
  have hi : IntegrableOn (fun t : ℝ => t^(slope B+r)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hr)
  have hh : Budget (volume.restrict (Ioc (0:ℝ) 1)) (fun t => t^(slope B+r))
      (1/(slope B+r+1)) := by
    refine ⟨?_,hi,by rw [Levy.power_Ioc hr zero_le_one,one_rpow]⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact rpow_nonneg ht.1.le _
  refine ((hh.scale (unit_nn B)).mul_right hc).bigger ?_ |>.transfer ?_
  · unfold cost; exact le_of_eq (by ring)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [rpow_add ht.1]; ring

lemma charge_budget (hB : 1 < B) (hr : -1 < slope B + r) (hm : Measurable (uncurry F))
    (hn : ∀ t y, 0 ≤ F t y) (hc : 0 ≤ C) (hu : ∀ᵐ z ∂region, F z.1 z.2 ≤ C*z.1^r) (x) :
    Budget region (charge B x F) (cost B r*C) := by
  refine Budget.prod (charge_m _ _ hm) (ae_of_all _ fun z => mul_nonneg (kernel_nn ..) (hn _ _))
    (time_cost B hr hc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,Measure.ae_ae_of_ae_prod hu] with t ht hh
  exact slice_charge hB ht.1 (hm.comp (measurable_const.prodMk measurable_id')) (hn t)
    (mul_nonneg hc (rpow_nonneg ht.1.le _)) hh x

lemma charge_unit (hB : 1 < B) (hb : B < 3) (hm : Measurable (uncurry F))
    (hf : ∀ t y, F t y ∈ Icc (0:ℝ) 1) (x) : Budget region (charge B x F) (cost B 0*1) :=
  charge_budget hB (by unfold slope; linarith) hm (fun t y => (hf t y).1) zero_le_one
    (ae_of_all _ fun z => by rw [rpow_zero,one_mul]; exact (hf _ _).2) x

lemma fee_slice (hB : 1 < B) (hb : B < 3) (hm : Measurable (uncurry F))
    (hf : ∀ t y, F t y ∈ Icc (0:ℝ) 1) (x) :
    fee B x F = ∫ t in Ioc (0:ℝ) 1, ∫ y in site, charge B x F (t,y) ∂volume ∂volume :=
  integral_prod _ (charge_unit hB hb hm hf x).int

end StableHeat.Selection
