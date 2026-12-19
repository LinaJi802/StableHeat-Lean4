import StableHeat.Aim.Tilt

/-! The singularity in time is integrable with 9/25 of a power to spare. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def kernel (d t q : ℝ) := if q-t ∈ Ioc (0:ℝ) 1 then (q-t)^d else 0

lemma average_power (hd : -(39/40) ≤ d) (t : ℝ) : Budget times (kernel d t) 40 := by
  have h : -1 < d := by linarith
  have hi := intervalIntegral.integral_comp_sub_right (a := t) (b := t+1) (fun x => x^d) t
  rw [sub_self,add_sub_cancel_left,integral_rpow (.inl h),rpow_def_of_pos zero_lt_one,log_one,
    zero_mul,exp_zero,zero_rpow (by linarith : d+1 ≠ 0),sub_zero,
    intervalIntegral.integral_of_le (by linarith)] at hi
  have he : (∫ q, kernel d t q) = 1/(d+1) := by
    have hh : kernel d t = (Ioc t (t+1)).indicator (fun q => (q-t)^d) := by
      ext q
      simp only [kernel,indicator,mem_Ioc]
      simp only [sub_pos,sub_le_iff_le_add',add_comm t (1:ℝ)]
    rw [hh,integral_indicator measurableSet_Ioc,hi]
  have hb : Budget volume (kernel d t) 40 := by
    have hp : 0 < d+1 := by linarith
    refine ⟨ae_of_all _ fun q => ?_,?_,he.trans_le ((div_le_iff₀ hp).mpr (by linarith))⟩
    · change 0 ≤ kernel d t q
      unfold kernel; split
      · next hh => exact rpow_nonneg hh.1.le _
      · exact le_rfl
    · by_contra hu
      rw [integral_undef hu] at he
      exact (show 0 < 1/(d+1) by positivity).ne he
  exact hb.smaller Measure.restrict_le_self

def aim (a δ h v t : ℝ) (f g : ℝ → ℝ) (q : ℝ × ℝ) :=
  if q.1-t ∈ Ioc (0:ℝ) 1 then (q.1-t)^(-(9/25):ℝ) *
    (δ + spread (infiniteTest a (h*(q.1-t)) (v+√h*q.2)) f g) else 0

lemma aim_meas {U : Type*} [MeasurableSpace U] {s : U → ℝ} {Q : U → ℝ × ℝ}
    {f g : U → ℝ → ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (δ h v : ℝ)
    (hs : Measurable s) (hq : Measurable Q) (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun w => aim a δ h v (s w) (f w) (g w) (Q w)) := by
  have ht := hq.fst.sub hs
  have hi := (measurable_const (a := h)).mul ht
  have hx := (measurable_const (a := v)).add ((measurable_const (a := √h)).mul hq.snd)
  have hu := mSpread (F := fun w => infiniteTest a (h*((Q w).1-s w)) (v+√h*(Q w).2))
    (profile_meas ha (hi.comp measurable_fst) (hx.comp measurable_fst) measurable_snd) hf hg
  exact Measurable.ite (ht measurableSet_Ioc)
    ((ht.pow_const _).mul (measurable_const.add hu)) measurable_const

lemma Scene.aim (H : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hl : 19/10 ≤ a)
    (hc : Envelope a C) (hh : 0 < h) (hd : 0 < δ) (v t : ℝ) :
    Budget sample (Growth.aim a δ h v t f g)
      ((2*δ+C*h^(-p a)*(total f-total g))*40) := by
  have hb := average_power (d := -(9/25) + -γ a)
    (by unfold γ; linarith only [small_p hl]) t
  have he := H.equity.pos; have hC := hc.1
  have hm := aim_meas (f := fun _ : ℝ × ℝ => f) (g := fun _ => g)
    ha δ h v (measurable_const (a := t)) measurable_id'
    (H.high.meas.comp measurable_snd) (H.low.meas.comp measurable_snd)
  refine Budget.full hm (hb.scale (show 0 ≤ 2*δ+C*h^(-p a)*(total f-total g) by positivity))
    (ae_of_all times fun q => ?_)
  by_cases hr : q-t ∈ Ioc (0:ℝ) 1
  · simp only [Growth.aim,kernel,hr,ite_true,rpow_add hr.1]
    rw [mul_left_comm]
    exact (H.estimate ha hc hh hd hr v).scale (rpow_nonneg hr.1.le _)
  · simpa only [Growth.aim,kernel,hr,ite_false,mul_zero] using
      (Budget.constant places (le_refl (0:ℝ)))

end StableHeat.Growth
