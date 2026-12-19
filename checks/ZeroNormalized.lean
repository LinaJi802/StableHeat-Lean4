import checks.InitialAtomLaw
import checks.NormalizedMoment

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


lemma mass_of_difference (ho : (η : Measure ℝ) ≤ μ) :
    ((μ : Measure ℝ) - (η : Measure ℝ)) univ = ENNReal.ofReal (mass μ - mass η) := by
  have he : difference μ η (fun _ => (1:ℝ)) = mass μ - mass η := by simp [difference]
  rw [difference_integral ho (BB.const 1),integral_const,smul_eq_mul,mul_one] at he
  rw [← he,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma excessLaw_zero (ho : (η : Measure ℝ) ≤ μ) (he : mass μ - mass η = 0) :
    excessLaw μ η = 0 := by
  have hh := mass_of_difference ho
  rw [he,ENNReal.ofReal_zero] at hh
  have hm : (μ : Measure ℝ) - (η : Measure ℝ) = 0 := by
    ext B _
    exact measure_mono_null (subset_univ B) hh
  rw [excessLaw,hm,smul_zero]

lemma normalize_all (ho : (η : Measure ℝ) ≤ μ) :
    excessLaw μ η = Manuscript.Ordered.normalized μ η (mass μ - mass η) := by
  rcases (sub_nonneg.mpr (mass_le ho)).eq_or_lt with h|h
  · rw [excessLaw_zero ho h.symm,Manuscript.Ordered.normalized,← h]
    simp
  rw [excessLaw,Manuscript.Ordered.normalized,one_div,ENNReal.ofReal_inv_of_pos h]

end StableHeat.Growth

#print axioms StableHeat.Growth.mass_of_difference
#print axioms StableHeat.Growth.excessLaw_zero
#print axioms StableHeat.Growth.normalize_all

