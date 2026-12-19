import checks.HeatLag

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {I : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Horizon
variable (H : Horizon N μ η X Y u v m₀ T)
local notation "Q₀" => bias P X Y m₀ T
local notation "Mₜ" => capital X Y
include H

lemma scaled_diff (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hf : Data f)
    (hA : MeasurableSet[scaled ℱ H.term (s/T)] A) :
    (∫ w in A, difference (run X T (t/T) w) (run Y T (t/T) w) f ∂P) =
    ∫ w in A, difference (run X T (s/T) w) (run Y T (s/T) w) (Heat.P (t-s) f) ∂P := by
  have hs' := time_ratio (show s ∈ Icc (0:ℝ) T from ⟨hs,hst.trans ht⟩)
  have ht' := time_ratio (show t ∈ Icc (0:ℝ) T from ⟨hs.trans hst,ht⟩)
  change MeasurableSet[ℱ (s/T*T)] A at hA
  rw [hs'.2] at hA
  simp only [run,hs'.2,ht'.2]
  exact H.diff_set hs hst ht hA hf

theorem heat (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hf : Data f) :
    Q₀[normalizedTest X Y f t | ℱ s] =ᵐ[Q₀] normalizedTest X Y (Heat.P (t-s) f) s := by
  let _ := H.prob
  have hs' := time_ratio (show s ∈ Icc (0:ℝ) T from ⟨hs,hst.trans ht⟩)
  have ht' := time_ratio (show t ∈ Icc (0:ℝ) T from ⟨hs.trans hst,ht⟩)
  have hi := H.pair.conditional_lag (t-s) hs'.1.1 (div_le_div_of_nonneg_right hst H.term)
    ht'.1.2 hf.toBB (fun _ hA => H.scaled_diff hs hst ht hf hA)
  have clock (f : ℝ → ℝ) (q : ℝ) :
      normalizedTest (run X T) (run Y T) f q = normalizedTest X Y f (q*T) := rfl
  simp only [clock,hs'.2,ht'.2] at hi
  exact hi

theorem positive_heat {F : ℝ → ℝ≥0∞} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hF : Measurable F) :
    Q₀⁻[normalizedPositive X Y F t | ℱ s] =ᵐ[Q₀]
      normalizedPositive X Y (positiveHeat (t-s) F) s := by
  let _ := H.prob
  have hs' := time_ratio (show s ∈ Icc (0:ℝ) T from ⟨hs,hst.trans ht⟩)
  have ht' := time_ratio (show t ∈ Icc (0:ℝ) T from ⟨hs.trans hst,ht⟩)
  have hi := H.pair.positive_identity_lag (t-s) hs'.1.1 (div_le_div_of_nonneg_right hst H.term)
    ht'.1.2 hF (fun _ hf _ hA => H.scaled_diff hs hst ht hf hA)
  have clock (f : ℝ → ℝ≥0∞) (q : ℝ) :
      normalizedPositive (run X T) (run Y T) f q = normalizedPositive X Y f (q*T) := rfl
  simp only [clock,hs'.2,ht'.2] at hi
  exact hi

end Horizon

end StableHeat.Growth

#print axioms StableHeat.Growth.Horizon.heat
#print axioms StableHeat.Growth.Horizon.positive_heat

