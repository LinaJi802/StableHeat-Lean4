import checks.SeparatedScaleTails

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}
variable {β : ℝ}


def logBound (a r : ℝ) := exp (-(6 * omega a) * r)

lemma logBound_range (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 ≤ r) : logBound a r ∈ Ioc (0:ℝ) 1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by have := (omega_bounds ha).1; positivity)) hr)⟩

lemma bStar_log (a : ℝ) (hh : 0 < h) (ht : 0 < t) :
    bStar a (t/h) ≤ logBound a |log (t/h)| := by
  have hp := div_pos ht hh
  unfold bStar logBound
  rcases le_total 0 (log (t/h)) with hi|hi
  · rw [abs_of_nonneg hi]
    apply (min_le_right ..).trans
    rw [rpow_def_of_pos hp,exp_le_exp,mul_comm]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (six_omega_le a).2.1) hi
  rw [abs_of_nonpos hi,neg_mul_neg]
  apply (min_le_left ..).trans
  nth_rw 1 [← exp_log hp]
  rw [exp_le_exp]
  exact le_mul_of_le_one_left hi (six_omega_le a).1

theorem price_for_distant_times (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hr : 0 ≤ r)
    (hs : S ⊆ farTimes h r) :
    (∫ s in S, scalePrice a h s) ∈ Icc 0 ((1 + (θ a)⁻¹) * logBound a r) := by
  have hp : farTimes h r ⊆ Ioi (0:ℝ) := fun _ h => h.1
  have hm : MeasurableSet (farTimes h r) := by
    rw [farTimes_eq hh]
    exact measurableSet_Ioo.union measurableSet_Ioi
  have hi := (scalePrice_integral ha hh).1.mono_set hp
  have hn : 0 ≤ᵐ[volume.restrict (farTimes h r)] scalePrice a h := by
    filter_upwards [ae_restrict_mem hm] with t ht
    exact scalePrice_nn a hh ht.1
  refine ⟨(price_subset ha hh (hs.trans hp)).1,
    (setIntegral_mono_set hi hn (Eventually.of_forall hs)).trans ?_⟩
  rw [price_tail_exact ha hh hr,add_mul,one_mul,div_eq_inv_mul]
  have he {d : ℝ} (hd : 6 * omega a ≤ d) : exp (-d*r) ≤ logBound a r :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) hr)
  exact add_le_add (by simpa using he (six_omega_le a).1)
    (mul_le_mul_of_nonneg_left (he (six_omega_le a).2.1) (inv_nonneg.mpr (theta_range ha).1.le))

end StableHeat.Mix

#print axioms StableHeat.Mix.logBound_range
#print axioms StableHeat.Mix.bStar_log
#print axioms StableHeat.Mix.price_for_distant_times

