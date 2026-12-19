import checks.LeftCapital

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


lemma scale_own (a) (hL : 0 ≤ L) (hφ : ∀ x, 0 ≤ φ x) (g) :
    ownTerm a (fun y => L*φ y) g = L^a * ownTerm a φ g := by
  unfold ownTerm pair Growth.source
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_rpow hL (hφ x)]
  ring

lemma scale_interaction (a) (hL : 0 ≤ L) (hφ : ∀ x, 0 ≤ φ x) (f g) :
    (∫ x, interaction a (fun y => L*φ y) f g x) = L^(a-1) * ∫ x, interaction a φ f g x := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [interaction,interaction,mul_rpow hL (hφ x)]
  ring

lemma scale_drift (a) (hL : 0 ≤ L) (hφ : ∀ x, 0 ≤ φ x) (f g) :
    localDrift a (fun y => L*φ y) f g =
    exp (-pair g (fun y => L*φ y)) * (L^a * ownTerm a φ g -
      a * L^(a-1) / (total f-total g) * ∫ x, interaction a φ f g x) := by
  rw [localDrift,scale_own a hL hφ,scale_interaction a hL hφ]
  ring

lemma actual_drift (a) (hL : 0 ≤ L) (hφ : ∀ x, 0 ≤ φ x)
    (hu : Represents μ f) (hv : Represents η g) :
    localDrift a (fun y => L*φ y) f g =
    observe η (fun y => L*φ y) * (L^a * eval η (fun y => φ y ^ a) -
      a * L^(a-1) / (mass μ - mass η) * ∫ x, interaction a φ f g x) := by
  rw [scale_drift a hL hφ,hu.total,hv.total,observe,hv.eval,hv.eval]
  rfl

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.scale_own
#print axioms StableHeat.Growth.Dyadic.scale_interaction
#print axioms StableHeat.Growth.Dyadic.scale_drift
#print axioms StableHeat.Growth.Dyadic.actual_drift

