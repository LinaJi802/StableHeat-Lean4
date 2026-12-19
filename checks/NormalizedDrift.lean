import checks.CrossCost

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}


/-- The drift of the exponential under the mass-biased law. The assigned
value of a quotient at zero never enters the positive-mass event. -/
def localDrift (a : ℝ) (φ f g : ℝ → ℝ) :=
  exp (-pair g φ) * (ownTerm a φ g - a/(total f-total g) * ∫ x, interaction a φ f g x)

lemma mass_gap (S : Scene f g) : 0 ≤ total f - total g :=
  sub_nonneg.mpr (integral_mono_ae S.low.int S.high.int S.order)

variable (S : Scene f g) (ha : 1 < a) (hφ : Data φ) (hb : ∀ y, φ y ≤ C)

include S ha hφ hb

lemma net_formula :
    netRate a φ f g =
      exp (-pair g φ) * ((total f-total g)*ownTerm a φ g - a * ∫ x, interaction a φ f g x) := by
  have hi := dValue_int S ha hφ hb
  have hj := dValue_int (sameSlice S.low) ha hφ hb
  have he : a * (∫ x, interaction a φ f g x) =
      (∫ x, dValue a φ f g x) - ∫ x, dValue a φ g g x := by
    rw [← integral_const_mul,← integral_sub hi hj]
    exact integral_congr_ae (Eventually.of_forall fun _ => interaction_eq ha (hφ.nn _) (S.low.nn _))
  rw [he,netRate,rateAt,rateAt,baseline]
  ring

lemma drift_factor :
    netRate a φ f g = (total f-total g) * localDrift a φ f g := by
  rw [net_formula S ha hφ hb,localDrift]
  rcases (mass_gap S).eq_or_lt with h|h
  · have hi := interaction_budget S ha hφ hb
    rw [← h,mul_zero] at hi
    rw [← h,zero_mul,zero_mul,le_antisymm hi.2 hi.1,sub_zero,mul_zero]
  have hh := h.ne'
  field_simp

lemma drift_bound :
    |localDrift a φ f g| ≤ C^(a-1) := by
  have hx := mass_gap S
  have hc := (hφ.nn 0).trans (hb 0)
  have hf := fade (S.low.pair_nn hφ.nn)
  have h₁ := seen_bound S ha hφ hb
  have h₂ := interaction_budget S ha hφ hb
  have hm : (a * ∫ x, interaction a φ f g x)/(total f-total g) ∈ Icc 0 (C^(a-1)) := by
    refine ⟨div_nonneg h₂.1 hx,?_⟩
    rcases hx.eq_or_lt with h|h
    · rw [← h,div_zero]
      exact rpow_nonneg hc _
    exact (div_le_iff₀ h).mpr h₂.2
  rw [localDrift,mul_sub,div_mul_eq_mul_div,abs_le]
  exact ⟨by linarith only [h₁.1,(mul_le_of_le_one_left hm.1 hf.2).trans hm.2],
    (sub_le_self _ (mul_nonneg hf.1 hm.1)).trans h₁.2⟩

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.mass_gap
#print axioms StableHeat.Growth.Dyadic.net_formula
#print axioms StableHeat.Growth.Dyadic.drift_factor
#print axioms StableHeat.Growth.Dyadic.drift_bound

