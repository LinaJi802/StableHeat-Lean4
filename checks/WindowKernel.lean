import checks.TranslatedCost
import checks.WindowFactor

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The truncated survival weight from (4.16). Choosing Ico in the
backward clock gives Ioc in the forward clock. -/

def windowKernel (a C b L : ℝ) := (Ico (0:ℝ) L).indicator (survival a C b)
def price (a b : ℝ) := (log b)^((1+exponent a)/2)

lemma price_pos (hb : 1 < b) (a) : 0 < price a b := rpow_pos_of_pos (log_pos hb) _

lemma surv_range (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 0 < b) (ht : 0 ≤ t) :
    survival a C b t ∈ Ioc 0 1 := by
  refine ⟨exp_pos _,?_⟩
  rw [survival_eq hc hb ht]
  have hp := zero_lt_one.trans (one_lt_p ha)
  exact rpow_le_one_of_one_le_of_nonpos (denom_ge hc hb ht _) (neg_nonpos.mpr (by unfold exponent; positivity))

lemma survival_meas (a C b : ℝ) : Measurable (survival a C b) := by
  have hm : Measurable (Function.uncurry (fun _ : ℝ => lossRate a C b)) := by
    unfold Function.uncurry lossRate ceilingRate denom
    fun_prop
  unfold survival
  simpa only [acc,zero_div,Pi.neg_apply] using (measurable_acc hm measurable_id' 0).neg.exp

lemma kernel_meas (a C b L : ℝ) : Measurable (windowKernel a C b L) :=
  (survival_meas a C b).indicator measurableSet_Ico

lemma kernel_range (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 0 < b) (L t : ℝ) :
    windowKernel a C b L t ∈ Icc 0 1 := by
  by_cases ht : t ∈ Ico (0:ℝ) L
  · rw [windowKernel,indicator_of_mem ht]
    exact Ioc_subset_Icc_self (surv_range ha hc hb ht.1)
  rw [windowKernel,indicator_of_notMem ht]
  exact ⟨le_rfl,zero_le_one⟩

lemma kernel_int (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 0 < b) (L) :
    Integrable (windowKernel a C b L) ∧
    (∫ t, windowKernel a C b L t) = ∫ t in Ioc 0 L, survival a C b t := by
  refine ⟨?_,(integral_indicator measurableSet_Ico).trans integral_Ico_eq_integral_Ioc⟩
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Ico (0:ℝ) L) := integrableOn_const (by simp)
  apply IntegrableOn.integrable_indicator
  · refine hi.mono' (survival_meas _ _ _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have hv := surv_range ha hc hb ht.1
    exact (Real.norm_of_nonneg hv.1.le).le.trans hv.2
  exact measurableSet_Ico

lemma kernel_shift (u v : ℝ) :
    u-v ∈ Ico (0:ℝ) L ↔ v ∈ Ioc (u-L) u := by
  simp only [mem_Ico,mem_Ioc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.price_pos
#print axioms StableHeat.Growth.Sampling.surv_range
#print axioms StableHeat.Growth.Sampling.survival_meas
#print axioms StableHeat.Growth.Sampling.kernel_int
#print axioms StableHeat.Growth.Sampling.kernel_shift

