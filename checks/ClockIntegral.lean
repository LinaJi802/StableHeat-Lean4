import checks.ClockPenalty

/-! Uniform integrated loss. The majorant has an integrable power at
zero because p*(8/9) < 1, and a power less than -1 at infinity. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def decay (a t : ℝ) := (exp t-1)^(-exponent a)

lemma exp_sq (ht : 0 ≤ t) : (1/4)*t^2 ≤ exp t-1 := by
  have he := pow_le_pow_left₀ (show 0 ≤ t/2+1 by positivity) (add_one_le_exp (t/2)) 2
  rw [sq, sq,← exp_add,show t/2+t/2=t by ring] at he
  linarith

theorem decay_integral (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) :
    IntegrableOn (decay a) (Ioi 0) := by
  have hr := exp_range ha hp
  have hm : Measurable (decay a) := by unfold decay;fun_prop
  have hz := neg_nonpos.mpr (le_trans (show (0:ℝ) ≤ 1/2 by norm_num) hr.1.le)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ)),integrableOn_union]
  constructor
  · have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (zero_le_one (α := ℝ))).mp (intervalIntegral.intervalIntegrable_rpow'
        (show -1 < -exponent a by linarith [hr.2]))
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have he := sub_pos.mpr (one_lt_exp_iff.mpr ht.1)
    rw [decay,Real.norm_of_nonneg (rpow_pos_of_pos he _).le]
    exact rpow_le_rpow_of_nonpos ht.1 (le_sub_iff_add_le.mpr (add_one_le_exp t)) hz
  have hi := integrableOn_Ioi_rpow_of_lt (show 2*(-exponent a) < -1 by linarith [hr.1])
    (zero_lt_one (α := ℝ))
  refine (hi.const_mul ((1/4:ℝ)^(-exponent a))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hu := zero_lt_one.trans (show 1 < t from ht)
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hu)
  rw [decay,Real.norm_of_nonneg (rpow_pos_of_pos he _).le]
  refine (rpow_le_rpow_of_nonpos (by positivity) (exp_sq hu.le) hz).trans_eq ?_
  rw [mul_rpow (by norm_num) (by positivity),← rpow_natCast_mul hu.le]
  norm_num

lemma survival_decay (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 0 < b) (ht : 0 < t) :
    survival a C b t ≤ C^(-exponent a)*b^(-(8/9:ℝ)) * decay a t := by
  have he := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  have hp := zero_lt_one.trans (one_lt_p ha)
  rw [survival_eq hc hb ht.le,decay,← price_power ha hb,
    ← mul_rpow hc.le (by positivity),← mul_rpow (by positivity) he.le]
  exact rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left zero_le_one)
    (neg_nonpos.mpr (by unfold exponent; positivity))

def timeCap (a C : ℝ) := C^(-exponent a)*(∫ t in Ioi 0, decay a t)

theorem survival_upper (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9)
    (hc : 0 < C) (hb : 0 < b) (ht : 0 ≤ T) :
    IntegrableOn (survival a C b) (Ioc 0 T) ∧
      (∫ t in Ioc 0 T, survival a C b t) ≤ timeCap a C * b^(-(8/9:ℝ)) := by
  have hm : ContinuousOn (denom a C b) (Icc 0 T) := by unfold denom;fun_prop
  have hu : ContinuousOn (survival a C b) (Icc 0 T) :=
    (hm.rpow_const (p := -exponent a) (fun t h => .inl
      (zero_lt_one.trans_le (denom_ge hc hb h.1 a)).ne')).congr (fun _ h => survival_eq hc hb h.1 a)
  have hi : IntegrableOn (survival a C b) (Ioc 0 T) := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hu.intervalIntegrable_of_Icc ht)
  have hk : IntegrableOn (fun t => C^(-exponent a)*b^(-(8/9:ℝ))*decay a t) (Ioi 0) :=
    (decay_integral ha hp).const_mul (C^(-exponent a)*b^(-(8/9:ℝ)))
  refine ⟨hi,?_⟩
  refine (integral_mono_ae hi (hk.mono_set Ioc_subset_Ioi_self)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t h => survival_decay ha hc hb h.1)).trans ?_
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun t => C^(-exponent a)*b^(-(8/9:ℝ))*decay a t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    have he := sub_pos.mpr (one_lt_exp_iff.mpr (show 0 < t from ht'))
    dsimp only [Pi.zero_apply,decay]
    positivity
  refine (setIntegral_mono_set hk hn
    (ae_of_all _ (fun _ h => Ioc_subset_Ioi_self h))).trans_eq ?_
  rw [integral_const_mul,timeCap]
  ring

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.decay_integral
#print axioms StableHeat.Growth.Sampling.survival_upper
