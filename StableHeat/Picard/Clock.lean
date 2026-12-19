import StableHeat.Picard.Field

/-! Killed heat flow and the compensating source balance exactly. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE SPDE.Dynkin Levy Cloud Bands Physical
open scoped ENNReal
variable {a d t s : ℝ}

lemma survival_meas (a d) : Measurable (survival a d) := by unfold survival; fun_prop

lemma clock (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (ht : 0 ≤ t) :
    survival a d t + (∫⁻ s in Ioo 0 t, survival a d (t-s)*ENNReal.ofReal (kill a d)) = 1 := by
  let f := fun s : ℝ => exp (-kill a d*(t-s))
  let g := fun s : ℝ => exp (-kill a d*(t-s))*kill a d
  have hh (s) : HasDerivAt f (g s) s := by
    refine ((((hasDerivAt_id' s).const_sub t).const_mul (-kill a d)).exp).congr_deriv ?_
    simp [g]
  have hg : Continuous g := by unfold g; fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hh s)
    (hg.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_of_le ht] at he
  have hk := kill_pos ha hd
  have hu (s) : 0 ≤ g s := mul_nonneg (exp_pos _).le hk.le
  have hi : IntegrableOn g (Ioc 0 t) := hg.integrableOn_Ioc
  simp only [survival,← ENNReal.ofReal_mul (exp_pos _).le]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hu),← ENNReal.ofReal_add (exp_pos _).le
    (integral_nonneg hu),he]
  simp [f]

lemma heat_compose (μ : State) (hs : 0 < s) (ht : s < t) (x) :
    (∫⁻ y, ENNReal.ofReal (heatTest (t-s) x y)*heat μ s y) = heat μ t x := by
  have hh := sub_pos.mpr ht
  have hf := (state_slice hs μ).1
  have hg := (heatTest_data hh x).toBB
  have he := M_av μ hs hh x
  rw [add_sub_cancel] at he
  rw [heat,he,av,pair,ofReal_integral_eq_lintegral_ofReal (hf.integral hg)
    (ae_of_all _ fun y => mul_nonneg (hf.nn y) (Jump.heat_pos hh x y).le)]
  exact lintegral_congr fun y => by rw [ENNReal.ofReal_mul (hf.nn y),mul_comm]; rfl

end StableHeat.Cut
