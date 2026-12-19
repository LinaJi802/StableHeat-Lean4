import checks.CountedDrift

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {R : Ω × Mark → ℝ≥0∞}

variable {w : Ω} {p : Mark} {ν : Measure Mark}

def spanBefore (s : ℝ) : Set Mark := {p | p.1 ∈ Ioo 0 s}

lemma measurable_before (s : ℝ) : MeasurableSet (spanBefore s) :=
  measurable_fst measurableSet_Ioo

def collected (N : Noise a P ℱ) (J : Fee Ω) (s : ℝ) (w : Ω) :=
  (receipts N J 0 s w).toReal
def oldCollected (N : Noise a P ℱ) (J : Fee Ω) (s : ℝ) (w : Ω) :=
  (tally N.N (spanBefore s) (fun q => ENNReal.ofReal (J q)) w).toReal

structure FiniteTotal (N : Noise a P ℱ) (J : Fee Ω) (T : ℝ) (w : Ω) : Prop where
  meas : Measurable (fun p => J (w,p))
  nn : ∀ p, 0 ≤ J (w,p)
  finite : receipts N J 0 T w ≠ ∞

namespace FiniteTotal
variable (h : FiniteTotal N J T w)
include h

lemma int : Integrable (fun p => J (w,p)) ((N.N w).restrict (markSpan 0 T)) :=
  ⟨h.meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ h.nn)).mpr (lt_top_iff_ne_top.mpr h.finite)⟩

lemma increment (ht : t ≤ T) :
    (∫ p, Slab.before t (fun p => J (w,p)) p ∂(N.N w).restrict (markSpan 0 T)) =
      collected N J t w := by
  let S := {p : Mark | p.1 ≤ t}
  have hm : MeasurableSet S := measurable_fst measurableSet_Iic
  have he : S ∩ markSpan 0 T = markSpan 0 t := by
    ext p
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht⟩⟩
  change (∫ p, S.indicator (fun p => J (w,p)) p ∂(N.N w).restrict (markSpan 0 T)) = _
  rw [integral_indicator hm,Measure.restrict_restrict hm,he,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h.nn) h.meas.aestronglyMeasurable]
  rfl

lemma previous (ht : t ≤ T) :
    (∫ p, beforeStrict t (fun p => J (w,p)) p ∂(N.N w).restrict (markSpan 0 T)) =
      oldCollected N J t w := by
  let S := {p : Mark | p.1 < t}
  have hm : MeasurableSet S := measurable_fst measurableSet_Iio
  have he : S ∩ markSpan 0 T = spanBefore t := by
    ext p
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans ht⟩⟩
  change (∫ p, S.indicator (fun p => J (w,p)) p ∂(N.N w).restrict (markSpan 0 T)) = _
  rw [integral_indicator hm,Measure.restrict_restrict hm,he,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h.nn) h.meas.aestronglyMeasurable]
  rfl

end FiniteTotal

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.FiniteTotal.int
#print axioms StableHeat.Growth.Sampling.Quadratic.FiniteTotal.increment
#print axioms StableHeat.Growth.Sampling.Quadratic.FiniteTotal.previous

