import checks.HorizonClock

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

abbrev during (ℱ : Filtration ℝ m) (T : ℝ) : Filtration (Icc (0:ℝ) T) m :=
  ⟨fun i => ℱ i.val,fun _ _ h => ℱ.mono h,fun i => ℱ.le i.val⟩

include H

lemma forward :
    Martingale (fun i : Icc (0:ℝ) T => Mₜ i.val) (during ℱ T) P := by
  refine ⟨fun i => (H.cap_read i.property.1).stronglyMeasurable,?_⟩
  intro i j hij
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _)
    (H.cap_int j.property) (fun _ _ _ => (H.cap_int i.property).integrableOn)
    (fun _ hA _ => (H.cap_set i.property.1 hij j.property.2 hA).symm)
    (H.cap_read i.property.1).aestronglyMeasurable).symm

lemma reciprocal (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Q₀[(fun w => (Mₜ t w)⁻¹) | ℱ s] =ᵐ[Q₀]
      fun w => P[(lives Mₜ t).indicator (fun _ => (1:ℝ)) | ℱ s] w / Mₜ s w := by
  let _ := H.prob
  have hs' := time_ratio (show s ∈ Icc (0:ℝ) T from ⟨hs,hst.trans ht⟩)
  have ht' := time_ratio (show t ∈ Icc (0:ℝ) T from ⟨hs.trans hst,ht⟩)
  have hi := H.rescaled.reciprocal hs'.1.1 (div_le_div_of_nonneg_right hst H.term) ht'.1.2
  simp only [lives,hs'.2,ht'.2] at hi
  exact hi

lemma inverse :
    Supermartingale (fun (i : Icc (0:ℝ) T) w => (Mₜ i.val w)⁻¹) (during ℱ T) Q₀ := by
  let _ := H.prob
  refine ⟨fun i => (H.cap_read i.property.1).inv.stronglyMeasurable,?_,?_⟩
  · intro i j hij
    have hs := time_ratio i.property
    have ht := time_ratio j.property
    have hi := H.rescaled.reciprocal_le hs.1.1 (div_le_div_of_nonneg_right hij H.term) ht.1.2
    simp only [hs.2,ht.2] at hi
    exact hi
  intro i
  have hi := H.rescaled.inverse_int (time_ratio i.property).1
  rwa [(time_ratio i.property).2] at hi

end Horizon

end StableHeat.Growth

#print axioms StableHeat.Growth.Horizon.forward
#print axioms StableHeat.Growth.Horizon.reciprocal
#print axioms StableHeat.Growth.Horizon.inverse

