import checks.ScaledCost


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

lemma costFactor_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < costFactor a := by
  have hi : Integrable quadratic (nu a) := by
    simpa [one_mul] using scaled_quad_int ha zero_le_one
  have hn : 0 ≤ᵐ[nu a] quadratic := (Levy.ae_pos a).mono fun z hz => quad_nn hz.le
  have hs : bandRange 1 ⊆ Function.support quadratic := by
    intro z hz
    have hh := ((bandRange_iff one_pos).mp hz).1
    rw [one_mul] at hh
    have hp := zero_lt_one.trans hh
    exact (show 0 < quadratic z by unfold quadratic; positivity).ne'
  apply (integral_pos_iff_support_of_nonneg_ae hn hi).mpr
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  have ht : 0 < (nu a).real (bandRange 1) := by
    rw [(bandRange_mass ha one_pos).1,one_rpow,mul_one]
    exact unitPrice_pos ha
  exact ENNReal.toReal_pos_iff.mp ht |>.1

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.costFactor_pos

