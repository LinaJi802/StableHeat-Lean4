import checks.CoefficientBoxes

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat Function SPDE Poisson Joint
open scoped ENNReal NNReal
variable {a s t : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {F G : Poisson.Field Ω}
  {D E : ℕ → Poisson.Field Ω} {W : Ω → ℝ}

open Growth.Sampling.Quadratic (markRegion jumpWindow jumpWindow_meas jumpWindow_full markRegion_box)

omit m in
lemma boundedField_full (hu : ∀ w p, p.1 ∉ Ioc 0 t → F w p = 0)
    (w : Ω) (p : Mark) (hz : 0 < p.2.2) :
    ∀ᶠ n in atTop, boundedField F t n w p = F w p := by
  by_cases h : p.1 ∈ Ioc 0 t
  · have he : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    filter_upwards [jumpWindow_full (x := p.2.1) hz,
      he.eventually (eventually_ge_atTop (|F w p| / p.2.2))] with n hn hv
    exact (boundedField_eq F t n w p).trans (ite_eq_left ⟨⟨h,hn⟩,(div_le_iff₀ hz).mp hv⟩)
  exact .of_forall fun n => (boundedField_time _ _ _ _ _ h).trans (hu _ _ h).symm

lemma boundedField_charge (h : Known ℱ F) (hf : FiniteAction P a F)
    (hu : ∀ w p, p.1 ∉ Ioc 0 t → F w p = 0) :
    ∀ᵐ w ∂P, Tendsto (fun n => charge a (boundedField F t n) F w) atTop (𝓝 0) := by
  have he : ∀ᵐ q ∂(volume : Measure ℝ).prod (nu a), 0 < q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)
  have hz : ∀ᵐ p ∂intensity a, 0 < p.2.2 := Measure.quasiMeasurePreserving_snd.ae he
  filter_upwards [hf.finite] with w hw
  have hc := toll_convergence (u := fun n => boundedField F t n w) (f := F w)
    (fun n => (boundedField_known h t n).meas.comp measurable_prodMk_left) hw
    (fun n => ae_of_all _ fun p => (boundedField_cap _ _ _ _ _).2)
    (hz.mono fun p hp => tendsto_const_nhds.congr' ((boundedField_full hu w p hp).mono fun _ h => h.symm))
    (hf.at_mark w) hw
  simpa only [charge,sub_self,toll,abs_zero,κ_zero,integral_zero] using hc

theorem boundedField_limit [IsProbabilityMeasure P] (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ t)
    (hw : LocalIntegral N 0 t F W) (h : Known ℱ F) (hu : ∀ w p, p.1 ∉ Ioc 0 t → F w p = 0) :
    TendstoInMeasure P (fun n => Poisson.payment N (boundedField F t n)) atTop W :=
  ordinary_convergence hw le_rfl ht (boundedField_known h t) (boundedField_int h ha t)
    (boundedField_time F t) (boundedField_charge h hw.field hu)

end StableHeat.Restart

#print axioms StableHeat.Restart.boundedField_full
#print axioms StableHeat.Restart.boundedField_charge
#print axioms StableHeat.Restart.boundedField_limit

