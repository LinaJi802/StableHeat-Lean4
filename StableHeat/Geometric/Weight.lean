import StableHeat.Geometric.Integral

/-! The spatial weight in the uniqueness argument. -/
noncomputable section
namespace StableHeat.SPDE
open Set Real Filter Topology MeasureTheory
open scoped ENNReal

def ψ (x : ℝ) := exp (-√(1+x^2))
lemma ψ_pos (x) : 0 < ψ x := exp_pos _
lemma ψ_le (x) : ψ x ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sqrt_nonneg _))
lemma ψ_meas : Measurable ψ := by unfold ψ; fun_prop

lemma ψ_int : Integrable ψ := by
  have he (x : ℝ) : |x| ≤ √(1+x^2) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
  rw [← integrableOn_univ,← (show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi)]
  apply IntegrableOn.union
  · refine (integrableOn_exp_Iic 0).mono' ψ_meas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (ψ_pos x),ψ,exp_le_exp]
    exact (neg_le_neg (he _)).trans (neg_abs_le _)
  · refine (integrableOn_exp_neg_Ioi 0).mono' ψ_meas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (ψ_pos x),ψ,exp_le_exp]
    exact neg_le_neg ((le_abs_self x).trans (he _))

def spatialWeight := volume.withDensity fun x => ENNReal.ofReal (ψ x)

instance : IsFiniteMeasure spatialWeight := by
  constructor
  rw [spatialWeight,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ψ_int (ae_of_all _ fun x => (ψ_pos x).le)]
  exact ENNReal.ofReal_lt_top

lemma weighted_lintegral {f : ℝ → ℝ≥0∞} (hm : Measurable f) :
    (∫⁻ x, f x ∂spatialWeight) = ∫⁻ x, ENNReal.ofReal (ψ x) * f x :=
  lintegral_withDensity_eq_lintegral_mul _ ψ_meas.ennreal_ofReal hm

open Geometric
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {a τ : ℝ} {N : Poisson.Noise a P ℱ}
  {u v : Density Ω} {X Y : Path Ω} {μ : State}

/-- Lemma 2.8, equation u:log-integral. -/
theorem Solution.geometric (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hτ : 0 < τ) (T) :
    (∫⁻ h in Ioc (0:ℝ) 1, ENNReal.ofReal h⁻¹ * I spatialWeight P τ T E u v h) < ⊤ :=
  logarithmic _ hx hy ha E hτ T

end StableHeat.SPDE
