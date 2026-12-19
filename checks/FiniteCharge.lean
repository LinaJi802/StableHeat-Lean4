import checks.FixedCharge
import checks.CountingProcess

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ η : State} {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {u v : SPDE.Density Ω}
  {X Y : SPDE.Path Ω} {A : Set Ω}
variable {x ε : ℝ}
open Growth.Sampling
variable {w : Ω} {l r k : ℝ} {E : Geometric.Ground a} {n : ℕ} {Z : Ω → ℝ}
open SPDE.Dynkin Grid
variable {K : ℝ → ℝ} (q : Jump.Tune)
variable {J : Fee Ω} {R : Ω × ℝ → ℝ}


namespace PaidBy
variable (H : PaidBy N J R)
include H

omit [IsProbabilityMeasure P] in
lemma total_finite (ht : 0 ≤ t) :
    (∫⁻ w, receipts N J 0 t w ∂P) ≠ ∞ := by
  have he := (H.2.2 0 le_rfl t ht).2.2 univ MeasurableSet.univ
  rw [Measure.restrict_univ] at he
  exact he.trans_ne ENNReal.ofReal_ne_top

omit [IsProbabilityMeasure P] in
lemma collected_integrable (ht : 0 ≤ t) : Integrable (collected N J t) P :=
  integrable_toReal_of_lintegral_ne_top
    ((receipts_meas N H.1 t).mono (ℱ.le t) le_rfl).aemeasurable (H.total_finite ht)

omit [IsProbabilityMeasure P] in
lemma collected_event (ht : 0 ≤ t) (A : Set Ω) :
    (∫ w in A, collected N J t w ∂P) = (∫⁻ w in A, receipts N J 0 t w ∂P).toReal := by
  have hm := (receipts_meas N H.1 t).mono (ℱ.le t) le_rfl
  exact integral_toReal hm.aemeasurable (ae_restrict_of_ae (ae_lt_top hm (H.total_finite ht)))

omit [IsProbabilityMeasure P] in
lemma increment_event (hs : 0 ≤ s) (hst : s ≤ t) (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, collected N J t w ∂P) =
      (∫ w in A, collected N J s w ∂P) + ∫ w in A, rateTotal R s t w ∂P := by
  have hm := (receipts_meas N H.1 s).mono (ℱ.le s) le_rfl
  have h₀ := ne_top_of_le_ne_top (H.total_finite hs)
    (setLIntegral_le_lintegral A (receipts N J 0 s))
  obtain ⟨_,hn,he⟩ := H.2.2 s hs t hst
  rw [H.collected_event (hs.trans hst),H.collected_event hs]
  simp_rw [receipts_add N J _ hs hst]
  rw [lintegral_add_left hm,he A hA,ENNReal.toReal_add h₀ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae (rate_nn hn)))]

end PaidBy

end Details

end Manuscript

#print axioms Manuscript.Details.PaidBy.total_finite
#print axioms Manuscript.Details.PaidBy.collected_integrable
#print axioms Manuscript.Details.PaidBy.collected_event
#print axioms Manuscript.Details.PaidBy.increment_event

