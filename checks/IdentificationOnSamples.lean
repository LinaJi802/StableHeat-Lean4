import checks.CoefficientExhaustion
import StableHeat.Integrals.Existence

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat Function SPDE Poisson Joint
open scoped ENNReal NNReal
variable {a s t : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {F G : Poisson.Field Ω}
  {D E : ℕ → Poisson.Field Ω} {W : Ω → ℝ}

variable [IsProbabilityMeasure P]

theorem boundedField_identifies (N : Noise a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (ht : 0 ≤ t) (hF : Known ℱ F) (h : FiniteAction P a F)
    (hu : ∀ w p, p.1 ∉ Ioc 0 t → F w p = 0)
    {B : ℕ → ℕ} (hB : StrictMono B)
    (he : ∀ᵐ w ∂P, Tendsto (fun n => Poisson.payment N (boundedField F t (B n)) w)
      atTop (𝓝 (W w))) : LocalIntegral N 0 t F W := by
  obtain ⟨X,hx,_,_⟩ := hF.compensated N le_rfl ht
    (h.finite.mono fun w hw => (smallLarge_int (h.at_mark w)).mpr hw) hu
  have hv := boundedField_limit ha ht hx.toLocal hF hu
  obtain ⟨k,hk,hk'⟩ := (hv.comp hB.tendsto_atTop).exists_seq_tendsto_ae
  apply hx.toLocal.congr
  filter_upwards [hk',he] with w hw he'
  exact tendsto_nhds_unique hw (he'.comp hk.tendsto_atTop)

end StableHeat.Restart

#print axioms StableHeat.Restart.boundedField_identifies

