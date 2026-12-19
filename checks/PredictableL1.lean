import checks.RecordIntegral
import StableHeat.Compensation.Full

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat Function SPDE Poisson Joint
open scoped ENNReal NNReal
variable {a s t : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {F G : Poisson.Field Ω}
  {D E : ℕ → Poisson.Field Ω} {W : Ω → ℝ}

variable {A : ℕ → Ω → ℝ≥0∞}

/-- Summability both for the intensity measure and the random measure
will give one pathwise comparison of the two compensated sums. -/
lemma ae_total_small (hm : ∀ n, AEMeasurable (A n) P)
    (hh : ∀ n, (∫⁻ w, A n w ∂P) ≤ dime n) :
    ∀ᵐ w ∂P, (∀ n, A n w < ∞) ∧ Tendsto (fun n => (A n w).toReal) atTop (𝓝 0) := by
  have hi : (∫⁻ w, ∑' n, A n w ∂P) < ∞ := by
    rw [lintegral_tsum hm]
    exact (tsum_le_tsum (g := dime) (f := fun n => ∫⁻ w, A n w ∂P) hh).trans_lt
      (ENNReal.tsum_geometric_two.trans_lt (by norm_num))
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hi.ne] with w hw
  exact ⟨fun n => (le_tsum (fun n => A n w) n).trans_lt hw,
    (ENNReal.summable_toReal (f := fun n => A n w) hw.ne).tendsto_atTop_zero⟩

variable [IsProbabilityMeasure P]

lemma noise_integrable (N : Noise a P ℱ) (hf : Known ℱ F)
    (hi : Integrable (uncurry F) (P.prod (intensity a))) :
    ∀ᵐ w ∂P, Integrable (F w) (N.N w) := by
  let _ := predict ℱ
  have hm : Measurable (uncurry F) := hf
  obtain ⟨hh,he⟩ := N.compensation hm.eNorm
  filter_upwards [ae_lt_top' hh (he.trans_lt hi.2).ne] with w hw
  exact ⟨(hf.meas.comp measurable_prodMk_left).aestronglyMeasurable,hw⟩

lemma payment_ae (N : Noise a P ℱ) (hf : Known ℱ F)
    (hi : Integrable (uncurry F) (P.prod (intensity a))) :
    AEStronglyMeasurable (Poisson.payment N F) P := by
  have hp : AEMeasurable (fun w => ∫ p, F w p ∂N.N w) P := by
    let _ := predict ℱ
    have hm : Measurable (uncurry F) := hf
    have h₁ := (N.compensation hm.ennreal_ofReal).1
    have h₂ := (N.compensation hm.neg.ennreal_ofReal).1
    refine (h₁.ennreal_toReal.sub h₂.ennreal_toReal).congr ?_
    filter_upwards [noise_integrable N hf hi] with w hw
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hw).symm
  exact hp.aestronglyMeasurable.sub hi.integral_prod_left.aestronglyMeasurable

end StableHeat.Restart

#print axioms StableHeat.Restart.ae_total_small
#print axioms StableHeat.Restart.noise_integrable
#print axioms StableHeat.Restart.payment_ae

