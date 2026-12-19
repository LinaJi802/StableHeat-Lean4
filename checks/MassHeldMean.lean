import checks.MassFromRestart
import checks.MassClockCap

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
variable {n k : ℕ}


lemma held_expectation (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hτ : IsStoppingTime (flow a) τ) (h₀ : ∀ w, ↑(0:ℝ) ≤ τ w) (ht : 0 ≤ t) :
    Integrable (held a d μ τ t) (base a) ∧
    (∫ w, held a d μ τ t w ∂base a) = mass μ := by
  have hm := sample_mass ha hd μ (capAt_stop hτ t) (capAt_nn h₀ ht)
    (capAt_le τ t) ht MeasurableSet.univ
  rw [integrableOn_univ,setIntegral_univ,setIntegral_univ,Cut.mass_mean ha hd μ ht] at hm
  exact hm

lemma expected_later (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hA : MeasurableSet[flow a s] A) :
    (∫ w in A, mass (state a d μ s w) ∂base a) =
      ∫ w in A, mass (state a d μ t w) ∂base a := by
  have hi : MeasurableSet[(isStoppingTime_const (flow a) s).measurableSpace] A := by
    rwa [IsStoppingTime.measurableSpace_const]
  exact (sample_mass ha hd μ (isStoppingTime_const (flow a) s) (fun _ => WithTop.coe_le_coe.mpr hs)
    (fun _ => WithTop.coe_le_coe.mpr hst) (hs.trans hst) hi).2

lemma held_waiting (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hτ : IsStoppingTime (flow a) τ) (h₀ : ∀ w, ↑(0:ℝ) ≤ τ w)
    (hs : 0 ≤ s) (hst : s ≤ t) (hA : MeasurableSet[flow a s] A) :
    (∫ w in A ∩ {w | ↑s < τ w}, held a d μ τ s w ∂base a) =
      ∫ w in A ∩ {w | ↑s < τ w}, held a d μ τ t w ∂base a := by
  have he := (sample_mass ha hd μ (capAt_stop hτ t) (capAt_nn h₀ (hs.trans hst))
    (capAt_le τ t) (hs.trans hst) (later_at_cap hτ hA hst)).2
  have hm := hA.inter (hτ.measurableSet_gt s)
  have hx := expected_later ha hd μ hs hst hm
  refine Eq.trans ?_ (hx.trans he.symm)
  apply setIntegral_congr_fun ((flow a).le _ _ hm)
  exact fun _ h => held_before (le_of_lt h.2) _ _ _

end Details

end Manuscript

#print axioms Manuscript.Details.held_expectation
#print axioms Manuscript.Details.expected_later
#print axioms Manuscript.Details.held_waiting

