import checks.SampleTime

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Fubini estimates for the mass-exit event, uniform over the initial
states at the exit. Spread is integrated against the measure difference,
without any assumption of a density at a stopping time. -/

lemma measure_profile (ha : a ∈ Ioo (1:ℝ) 2) (hc : Envelope a C) (hr : 0 < r)
    (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) :
    Budget places (fun x => difference μ η (infiniteTest a r x))
      (C*r^(-γ a)*(mass μ-mass η)) := by
  let Z := (μ : Measure ℝ) - (η : Measure ℝ)
  have hm : Z.real univ = mass μ - mass η := by
    have he : difference μ η (fun _ => (1:ℝ)) = mass μ - mass η := by simp [difference]
    rw [difference_integral ho ⟨measurable_const,1,fun _ => by norm_num⟩,integral_const,
      smul_eq_mul,mul_one] at he
    exact he
  have hp := hc.1
  have hv := Budget.constant Z (show 0 ≤ C*r^(-γ a) by positivity)
  rw [hm,mul_comm (mass μ-mass η)] at hv
  have hf : Measurable (fun b : ℝ × ℝ => infiniteTest a r b.2 b.1) :=
    profile_meas ha measurable_const measurable_snd measurable_fst
  refine (Budget.full hf hv (σ := places) ?_).project.transfer
    (ae_of_all _ fun x => (difference_integral ho (infinite_data ha hr x).toBB).symm)
  filter_upwards with y
  simpa only [one_mul,Real.sqrt_one,zero_add,Real.one_rpow,mul_one] using
    space_band ha hc zero_lt_one hr 0 y

lemma score_profile (ha : a ∈ Ioo (1:ℝ) 2) (hc : Envelope a C)
    (hz : 0 < z) (hs : s < T) (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) :
    Budget places (fun x => Laplace.score a z T x s μ η)
      (C*(T-s)^(-γ a)*((mass μ-mass η)/z)) := by
  have hi := (measure_profile ha hc (sub_pos.mpr hs) ho).mul_right (inv_nonneg.mpr hz.le)
  rw [mul_assoc,← div_eq_mul_inv] at hi
  have he (ρ : State) := Laplace.moving ha (measurable_const (a := ρ))
    (measurable_const (a := T)) (measurable_id' (α := ℝ)) (measurable_const (a := s))
  refine hi.mono (((he η).sub (he μ)).div_const z)
    (ae_of_all _ fun x => (Laplace.score_bounds ha hz hs ho x).1) ?_
  filter_upwards with x
  rw [← div_eq_mul_inv,le_div_iff₀' hz]
  exact (Laplace.score_bounds ha hz hs ho x).2

def ticket (a h s z : ℝ) (μ η : State) (b : ℝ × ℝ) :=
  if s < b.1 then (b.1-s)^(-(1/4):ℝ)*Laplace.score a z (b.1+h) b.2 s μ η else 0

lemma ticket_meas (ha : a ∈ Ioo (1:ℝ) 2) (h s z μ η) :
    Measurable (ticket a h s z μ η) := by
  have he (ρ : State) := Laplace.moving ha (I := ℝ × ℝ) (measurable_const (a := ρ))
    (measurable_fst.add (measurable_const (a := h))) measurable_snd (measurable_const (a := s))
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (((measurable_fst.sub measurable_const).pow_const _).mul
      (((he η).sub (he μ)).div_const z)) measurable_const

theorem exit_profile (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9)
    (hc : Envelope a C) (hh : 0 < h) (hz : 0 < z) (hs : 0 ≤ s)
    (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) :
    Budget sample (ticket a h s z μ η) (40*C*((mass μ-mass η)/z)) := by
  have hd : -(39/40) ≤ -(1/4) + -(γ a) := by unfold γ; linarith only [hp]
  have hn := div_nonneg (sub_nonneg.mpr (mass_le ho)) hz.le
  have h₁ := (average_power hd s).mul_right hc.1.le
  refine Budget.full (ticket_meas ha h s z μ η) (h₁.mul_right hn) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc (a := (1/2:ℝ)) (b := 1))] with t ht
  by_cases heta : s < t
  · have hr := sub_pos.mpr heta
    have ht' : t-s ∈ Ioc (0:ℝ) 1 := ⟨hr,by linarith [ht.2]⟩
    simp only [ticket,ite_eq_left heta,Growth.kernel,ite_eq_left ht']
    refine ((score_profile ha hc hz (by linarith : s < t+h) ho).scale
      (rpow_nonneg hr.le (-(1/4):ℝ))).bigger ?_
    rw [Real.rpow_add hr]
    have hv := rpow_le_rpow_of_nonpos hr (by linarith : t-s ≤ t+h-s)
      (neg_nonpos.mpr (gamma_pos ha).le)
    calc
      _ ≤ (t-s)^(-(1/4):ℝ) * (C*(t-s)^(-γ a)*((mass μ-mass η)/z)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hv hc.1.le) hn) (by positivity)
      _ = _ := by ring
  have he : t-s ∉ Ioc (0:ℝ) 1 := fun ht => heta (sub_pos.mp ht.1)
  simpa only [ticket,ite_eq_right heta,Growth.kernel,ite_eq_right he,zero_mul,mul_zero] using
    (Budget.constant places (le_refl (0:ℝ)))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.measure_profile
#print axioms StableHeat.Growth.Sampling.score_profile
#print axioms StableHeat.Growth.Sampling.exit_profile

