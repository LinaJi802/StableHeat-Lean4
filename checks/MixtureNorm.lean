import checks.ReadingStopRates

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {I Ω : Type*} [i : MeasurableSpace I] [m : MeasurableSpace Ω]
  {ν : Measure I} {Q : I → Measure Ω} {Λ : Measure (I × Ω)} {w : I → ℝ≥0∞}
  {F : I × Ω → ℝ≥0∞} {A : Set (I × Ω)} {Y : I × Ω → ℝ}

namespace WeightedLaw
variable (H : WeightedLaw Λ ν w Q)
include H

variable {V : I × Ω → ℝ}

theorem isometry [IsFiniteMeasure Λ] (hm : AEMeasurable Y Λ) (hv : AEMeasurable V Λ)
    (hb : ∀ᵐ p ∂Λ, V p ≤ B)
    (h : ∀ᵐ x ∂ν, IsometryAt (Q x) (fun y => Y (x,y)) (fun y => V (x,y)) ∧
      ∀ᵐ y ∂Q x, 0 ≤ V (x,y)) : IsometryAt Λ Y V := by
  have hn : 0 ≤ᵐ[Λ] V := H.join (U := fun p => 0 ≤ V p)
    (hv.nullMeasurable measurableSet_Ici) (h.mono fun _ hx => hx.2)
  have hi : Integrable V Λ := by
    refine (integrable_const B).mono' hv.aestronglyMeasurable ?_
    filter_upwards [hn,hb] with p hp he
    rw [Real.norm_of_nonneg hp]
    exact he
  have hY : AEMeasurable (fun p => Y p ^ 2) Λ := hm.pow_const 2
  have he : (∫⁻ p, ENNReal.ofReal (Y p ^ 2) ∂Λ) = ENNReal.ofReal (∫ p, V p ∂Λ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hn,(H.rule hY.ennreal_ofReal).1,
      (H.rule hv.ennreal_ofReal).1]
    apply lintegral_congr_ae
    filter_upwards [h] with x hx
    rw [← ofReal_integral_eq_lintegral_ofReal hx.1.mart (ae_of_all _ fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hx.1.bracket hx.2,hx.1.equals]
  have hu := integral_nonneg_of_ae hn
  have hx := budget_cap hY (ae_of_all _ fun _ => sq_nonneg _) hu he.le
  refine ⟨hx.int,hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hx.int (ae_of_all _ fun _ => sq_nonneg _)] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) hu).mp he

end WeightedLaw

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.WeightedLaw.isometry

