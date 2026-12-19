import checks.JacobianClock

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q Q' : Measure Ω} 
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω}
  {M : Ω → Measure Mark} {D₀ : Set Mark} {K F : Ω × Mark → ℝ≥0∞}
  {B : ℝ≥0∞} {A : Set Ω} {Z : ℝ → Ω → ℝ≥0∞} {n j : ℕ}
open Joint
variable {ρ β W : Ω × Mark → ℝ≥0∞}
variable [IsProbabilityMeasure P] {H : Twin N μ η X Y u u'}
open Laplace

lemma restrict_intensity (a t : ℝ) :
    (intensity a).restrict (markSpan 0 t) =
      (volume.restrict (Ioc (0:ℝ) t)).prod (marks a) := by
  have he : markSpan 0 t = (Ioc 0 t) ×ˢ (univ : Set (ℝ × ℝ)) := by
    ext; simp [markSpan]
  rw [intensity,he,← Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self]

lemma intensity_log {F : Mark → ℝ≥0∞} (hm : Measurable F)
    (hh : 0 < h) (ht : 0 ≤ t) (a) :
    (∫⁻ p in markSpan 0 t, F p ∂intensity a) =
      ∫⁻ v in Ioc (0:ℝ) (spanTime h t), ENNReal.ofReal (t+h-age h t v) *
        ∫⁻ b, F (age h t v,b) ∂marks a := by
  rw [restrict_intensity,lintegral_prod _ hm.aemeasurable]
  exact age_substitution hh ht _

omit [IsProbabilityMeasure P] in
theorem Balance.on_clock (C₀ : Balance N Q t ρ) (hh : 0 < h) (hK : MarkTest ℱ K) :
    (∫⁻ w, ∫⁻ p in markSpan 0 t, K (w,p) ∂N.N w ∂Q) =
      ∫⁻ w, ∫⁻ v in Ioc (0:ℝ) (spanTime h t), ENNReal.ofReal (t+h-age h t v) *
        ∫⁻ b, ρ (w,age h t v,b) * K (w,age h t v,b) ∂marks a ∂volume ∂Q := by
  refine (C₀.full hK).trans (lintegral_congr fun w => ?_)
  exact intensity_log (F := fun p => (ρ*K) (w,p))
    ((C₀.meas.meas.mul hK.meas).comp measurable_prodMk_left) hh C₀.time a

theorem fiber_compensation (q : Share H z) (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h)
    (he : 0 < Laplace.start μ η a z h t x) (hK : MarkTest ℱ K) :
    let Q₀ := fiber P X Y μ η a z h t x
    (∫⁻ w, ∫⁻ p in markSpan 0 t, K (w,p) ∂N.N w ∂Q₀) =
      ∫⁻ w, ∫⁻ v in Ioc (0:ℝ) (spanTime h t), ENNReal.ofReal (t+h-age h t v) *
        ∫⁻ b, earlyChange X Y u u' a 1 h t x (w,age h t v,b) * K (w,age h t v,b)
          ∂marks a ∂volume ∂Q₀ :=
  (fiber_balance q ht hh he).on_clock hh hK

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.restrict_intensity
#print axioms StableHeat.Growth.Sampling.intensity_log
#print axioms StableHeat.Growth.Sampling.Balance.on_clock
#print axioms StableHeat.Growth.Sampling.fiber_compensation

