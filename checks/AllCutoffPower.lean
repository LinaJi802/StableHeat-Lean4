import checks.MassForEveryCutoff
import checks.CutoffMaximal

noncomputable section
namespace StableHeat.Truncated
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat Paper
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d s t r C : ℝ} {X : Path Ω} {u : Density Ω} {N : Noise a P ℱ} {μ : State}
  {σ : Ω → ℝ} {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ} {F : Poisson.Field Ω}
variable [IsProbabilityMeasure P]

open Manuscript.Details

lemma Weak.power (he : Weak N d X u) (h : Paper.Process P ℱ μ X u)
    (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (T : ℝ) :
    flowPower P T u ≤ ENNReal.ofReal (mass μ) * ENNReal.ofReal T := by
  have hh := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (show ∀ᵐ w ∂P.prod (volume.restrict (Ioi (0:ℝ))), (X w.2 w.1 : Measure ℝ) =
      volume.withDensity fun y => ENNReal.ofReal (u w.2 w.1 y) from h.represents))
  rw [switch_field h.predictable]
  refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (mass μ)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono_set volume (show Ioc (0:ℝ) T ⊆ Ioi 0 from Ioc_subset_Ioi_self)) hh]
      with r hr hw
    obtain ⟨hi,hle⟩ := he.mass_bound h ha hd hr.1.le
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hle)
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => mass_nn _)]
    refine (lintegral_congr_ae ?_).le
    filter_upwards [hw] with w hw'
    have hr' : Represents (X r w) (u r w) := ⟨h.predictable.space _ _,h.nonneg _ _,hw'⟩
    rw [← hr'.total,SPDE.total,ofReal_integral_eq_lintegral_ofReal hr'.slice.int
      (ae_of_all _ (h.nonneg r w))]
  simp only [setLIntegral_const,Real.volume_Ioc,sub_zero,le_refl]

end StableHeat.Truncated

#print axioms StableHeat.Truncated.Weak.power

