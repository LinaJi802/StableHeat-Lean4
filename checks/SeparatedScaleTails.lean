import checks.TotalScalePrice

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}
variable {β : ℝ}


def farTimes (h r : ℝ) := {t : ℝ | 0 < t ∧ r < |log (t/h)|}

lemma farTimes_eq (hh : 0 < h) (r) :
    farTimes h r = Ioo 0 (h*exp (-r)) ∪ Ioi (h*exp r) := by
  ext t
  simp only [farTimes,mem_ofPred_eq,mem_union,mem_Ioo,mem_Ioi]
  by_cases ht : 0 < t
  · rw [lt_abs,show r < -log (t/h) ↔ log (t/h) < -r by constructor <;> intro <;> linarith,
      ← exp_lt_exp (x := r) (y := log (t/h)),
      ← exp_lt_exp (x := log (t/h)) (y := -r),exp_log (div_pos ht hh),
      lt_div_iff₀ hh,div_lt_iff₀ hh,mul_comm (exp r) h,mul_comm (exp (-r)) h]
    tauto
  simp [ht,show ¬h*exp r < t from fun hu => ht ((mul_pos hh (exp_pos _)).trans hu)]

theorem price_tail_exact (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hr : 0 ≤ r) :
    (∫ s in farTimes h r, scalePrice a h s) = exp (-r) + exp (-(θ a)*r)/θ a := by
  have hu : h * exp (-r) ≤ h := mul_le_of_le_one_right hh.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr hr))
  have hv : h ≤ h * exp r := le_mul_of_one_le_right hh.le (one_le_exp_iff.mpr hr)
  obtain ⟨hi,he⟩ := short_cost ha (by positivity) hu
  obtain ⟨hj,hf⟩ := long_cost ha hh hv
  have hd : Disjoint (Ioo 0 (h*exp (-r))) (Ioi (h*exp r)) :=
    disjoint_left.mpr fun _ hs hg => (not_lt.mpr (hs.2.le.trans (hu.trans hv))) hg
  rw [farTimes_eq hh, setIntegral_union hd measurableSet_Ioi (hi.mono_set Ioo_subset_Ioc_self) hj,
    setIntegral_congr_set Ioo_ae_eq_Ioc,he,hf,mul_div_cancel_left₀ _ hh.ne',
    show h/(h*exp r) = exp (-r) by rw [exp_neg]; field_simp,
    ← Real.exp_mul,show -r * θ a = -(θ a)*r by ring]

lemma six_omega_le (a : ℝ) : 6 * omega a ≤ 1 ∧ 6 * omega a ≤ θ a ∧ 6 * omega a ≤ gap a := by
  rw [omega,mul_div_cancel₀ _ (by norm_num : (6:ℝ) ≠ 0)]
  exact ⟨(min_le_left ..).trans (min_le_left ..),(min_le_left ..).trans (min_le_right ..),min_le_right ..⟩

end StableHeat.Mix

#print axioms StableHeat.Mix.farTimes_eq
#print axioms StableHeat.Mix.price_tail_exact
#print axioms StableHeat.Mix.six_omega_le

