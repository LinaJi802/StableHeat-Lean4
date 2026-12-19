import checks.JointDrift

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


def interaction (a : ℝ) (φ f g : ℝ → ℝ) (y : ℝ) :=
  φ y^(a-1)*(root a (f y)-root a (g y))*g y^(1-1/a)

lemma root_identity (ha : 1 < a) (hy : 0 ≤ y) : (root a y)^(a-1) = y^(1-1/a) := by
  have hh := zero_lt_one.trans ha
  rw [root,← rpow_mul hy,show 1/a*(a-1) = 1-1/a by field_simp]

lemma interaction_eq (ha : 1 < a) (hv : 0 ≤ φ y) (hy : 0 ≤ g y) :
    a * interaction a φ f g y = dValue a φ f g y - dValue a φ g g y := by
  rw [interaction,dValue,dValue,powerRate,powerRate,mul_rpow hv (root_nonneg _ hy),
    root_identity ha hy]
  ring

lemma interaction_bound (ha : 1 < a) (hv : φ y ∈ Icc 0 C)
    (hy : 0 ≤ g y) (ho : g y ≤ f y) :
    a * interaction a φ f g y ∈ Icc 0 (C^(a-1)*(f y - g y)) := by
  have h₁ := root_nonneg a hy
  have h₂ := sub_nonneg.mpr (root_order (zero_lt_one.trans ha) hy ho)
  have hp := zero_lt_one.trans ha
  have he : a * interaction a φ f g y =
      φ y^(a-1) * (a * (root a (g y))^(a-1) * (root a (f y)-root a (g y))) := by
    rw [interaction,root_identity ha hy]
    ring
  rw [he]
  have h := mul_nonneg (mul_nonneg hp.le (rpow_nonneg h₁ (a-1))) h₂
  exact ⟨mul_nonneg (rpow_nonneg hv.1 _) h,mul_le_mul
    (rpow_le_rpow hv.1 hv.2 (sub_nonneg.mpr ha.le)) (root_tangent ha hy ho)
    h (rpow_nonneg (hv.1.trans hv.2) _)⟩

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.root_identity
#print axioms StableHeat.Growth.Dyadic.interaction_eq
#print axioms StableHeat.Growth.Dyadic.interaction_bound

