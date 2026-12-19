import checks.ComparisonAtZero
import checks.Localization

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}
variable {β : ℝ}


def bStar (a v : ℝ) := min v (v^(-θ a))

/-- The factor 1/t accounts for integrating in logarithmic time. -/
def scalePrice (a h t : ℝ) := bStar a (t/h) / t

lemma scalePrice_nn (a : ℝ) (hh : 0 < h) (ht : 0 < t) : 0 ≤ scalePrice a h t :=
  div_nonneg (le_min (by positivity) (by positivity)) ht.le

lemma price_short (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 < t) (he : t ≤ h) :
    scalePrice a h t = h⁻¹ := by
  have hh := ht.trans_le he
  have hi := (div_le_one hh).mpr he
  have hm := rpow_le_rpow_of_nonpos (div_pos ht hh) hi (neg_nonpos.mpr (theta_range ha).1.le)
  rw [one_rpow] at hm
  rw [scalePrice,bStar,min_eq_left (hi.trans hm)]
  field_simp

lemma price_long (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (he : h ≤ t) :
    scalePrice a h t = h^θ a * t^(-θ a - 1) := by
  have ht := hh.trans_le he
  have hi := (one_le_div hh).mpr he
  have hm := rpow_le_one_of_one_le_of_nonpos hi (neg_nonpos.mpr (theta_range ha).1.le)
  rw [scalePrice,bStar,min_eq_right (hm.trans hi),div_rpow ht.le hh.le,
      rpow_neg hh.le,div_inv_eq_mul,rpow_sub_one ht.ne']
  ring

lemma short_cost (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 < t) (he : t ≤ h) :
    IntegrableOn (scalePrice a h) (Ioc 0 t) ∧
      (∫ s in Ioc 0 t, scalePrice a h s) = t/h := by
  have hd : EqOn (fun _ => h⁻¹) (scalePrice a h) (Ioc 0 t) :=
    fun _ hs => (price_short ha hs.1 (hs.2.trans he)).symm
  refine ⟨IntegrableOn.congr_fun (integrableOn_const (measure_Ioc_lt_top ..).ne) hd measurableSet_Ioc,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc hd,setIntegral_const,volume_real_Ioc,sub_zero,
    max_eq_left ht.le,smul_eq_mul,div_eq_mul_inv]

lemma long_cost (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (he : h ≤ t) :
    IntegrableOn (scalePrice a h) (Ioi t) ∧
      (∫ s in Ioi t, scalePrice a h s) = (h/t)^θ a / θ a := by
  have ht := hh.trans_le he
  have hd : EqOn (fun s => h^θ a * s^(-θ a-1)) (scalePrice a h) (Ioi t) :=
    fun _ hs => (price_long ha hh (he.trans (le_of_lt hs))).symm
  have hr : -θ a - 1 < -1 := by linarith [(theta_range ha).1]
  refine ⟨IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt hr ht).const_mul _) hd measurableSet_Ioi,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hd,integral_const_mul,
    integral_Ioi_rpow_of_lt hr ht,sub_add_cancel,rpow_neg ht.le,div_rpow hh.le ht.le]
  ring

end StableHeat.Mix

#print axioms StableHeat.Mix.scalePrice_nn
#print axioms StableHeat.Mix.price_short
#print axioms StableHeat.Mix.price_long
#print axioms StableHeat.Mix.short_cost
#print axioms StableHeat.Mix.long_cost

