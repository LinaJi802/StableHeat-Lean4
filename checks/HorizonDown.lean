import checks.HorizonReciprocal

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

omit H [IsProbabilityMeasure P] m in
lemma fall_clock (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (D : ℝ → Ω → ℝ) (w : Ω) :
    logFall (fun r => D (r*T)) (s/T) (t/T) w = logFall D s t w := by
  have hs' := time_ratio (show s ∈ Icc (0:ℝ) T from ⟨hs,hst.trans ht⟩)
  have ht' := time_ratio (show t ∈ Icc (0:ℝ) T from ⟨hs.trans hst,ht⟩)
  have hT := (hs.trans hst).trans ht
  simp only [logFall,hs'.2]
  congr 1
  ext z
  constructor
  · rintro ⟨q,⟨hq,hq'⟩,rfl⟩
    exact ⟨q*T,⟨hs'.2 ▸ mul_le_mul_of_nonneg_right hq hT,
      ht'.2 ▸ mul_le_mul_of_nonneg_right hq' hT⟩,rfl⟩
  rintro ⟨q,⟨hq,hq'⟩,rfl⟩
  refine ⟨q/T,⟨div_le_div_of_nonneg_right hq hT,div_le_div_of_nonneg_right hq' hT⟩,?_⟩
  simp only [(time_ratio (show q ∈ Icc (0:ℝ) T from ⟨hs.trans hq,hq'.trans ht⟩)).2]

theorem downward (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (b : ℝ) :
    NullMeasurableSet {w | b < logFall Mₜ s t w} Q₀ ∧
    Q₀[({w | b < logFall Mₜ s t w}).indicator (fun _ => (1:ℝ)) | ℱ s]
      ≤ᵐ[Q₀] fun _ => exp (-b) := by
  let _ := H.prob
  have hs' := time_ratio (show s ∈ Icc (0:ℝ) T from ⟨hs,hst.trans ht⟩)
  have ht' := time_ratio (show t ∈ Icc (0:ℝ) T from ⟨hs.trans hst,ht⟩)
  have hi := H.rescaled.down_conditional hs'.1.1
    (div_le_div_of_nonneg_right hst H.term) ht'.1.2 b
  simp only [fall_clock hs hst ht,hs'.2] at hi
  exact hi

end Horizon

end StableHeat.Growth

#print axioms StableHeat.Growth.Horizon.fall_clock
#print axioms StableHeat.Growth.Horizon.downward

