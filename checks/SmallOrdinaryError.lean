import checks.TwoMeasures

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat Function SPDE Poisson Joint
open scoped ENNReal NNReal
variable {a s t : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {F G : Poisson.Field Ω}
  {D E : ℕ → Poisson.Field Ω} {W : Ω → ℝ}

omit m in
lemma charge_error {w : Ω} (hf : Integrable (F w) (intensity a))
    (hg : Integrable (G w) (intensity a)) :
    charge a G F w ≤ (dev (intensity a) (F w) (G w)).toReal := by
  rw [charge_flip]
  have hu : Integrable (fun p => F w p - G w p) (intensity a) := hf.sub hg
  refine (integral_mono (toll_int hu) hu.abs (fun p => toll_le _)).trans_eq ?_
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => abs_nonneg _))
    hu.abs.aestronglyMeasurable]
  simp only [dev,Real.eNorm_eq_ofReal_abs]

variable [IsProbabilityMeasure P]

lemma small_ordinary_error (N : Noise a P ℱ) (hd : ∀ n, Known ℱ (D n))
    (he : ∀ n, Known ℱ (E n))
    (hi : ∀ n, Integrable (uncurry (D n)) (P.prod (intensity a)))
    (hj : ∀ n, Integrable (uncurry (E n)) (P.prod (intensity a)))
    (hb : ∀ n, dev (P.prod (intensity a)) (uncurry (D n)) (uncurry (E n)) ≤ dime n) :
    ∀ᵐ w ∂P, Tendsto (fun n => charge a (E n) (D n) w) atTop (𝓝 0) ∧
      Tendsto (fun n => Poisson.payment N (D n) w - Poisson.payment N (E n) w) atTop (𝓝 0) := by
  filter_upwards [intensity_limit (fun n => (hd n).meas) (fun n => (he n).meas) hb,
    counting_limit N hd he hb,ae_all_iff.mpr fun n => (hi n).prod_right_ae,
    ae_all_iff.mpr fun n => (hj n).prod_right_ae,
    ae_all_iff.mpr fun n => noise_integrable N (hd n) (hi n),
    ae_all_iff.mpr fun n => noise_integrable N (he n) (hj n)] with w hx hy hm hn hp hq
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx
    (fun _ => charge_nn _ _ _ _) (fun n => charge_error (hm n) (hn n)),?_⟩
  have h₁ : Tendsto (fun n => (∫ p, D n w p ∂intensity a) - ∫ p, E n w p ∂intensity a)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hx
    rw [Real.norm_eq_abs]
    exact integral_error (hm n) (hn n)
  have h₂ : Tendsto (fun n => (∫ p, D n w p ∂N.N w) - ∫ p, E n w p ∂N.N w)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hy
    rw [Real.norm_eq_abs]
    exact integral_error (hp n) (hq n)
  have h := h₂.sub h₁
  rw [sub_zero] at h
  exact h.congr' (.of_forall fun n => by unfold Poisson.payment; ring)

end StableHeat.Restart

#print axioms StableHeat.Restart.charge_error
#print axioms StableHeat.Restart.small_ordinary_error

