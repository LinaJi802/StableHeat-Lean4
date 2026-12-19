import checks.CellIntegralBound

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}

lemma lost_eq (hf : Integrable f) (l) :
    lost l f = ENNReal.ofReal (tail (box l) fun z => |f z|) :=
  (ofReal_integral_eq_lintegral_ofReal hf.abs.integrableOn
    (ae_of_all _ fun _ => abs_nonneg _)).symm

lemma lost_small (hf : Integrable f) (hε : 0 < ε) :
    ∀ᶠ l in atTop, lost l f ≤ ENNReal.ofReal ε := by
  filter_upwards [(tail_zero hf.abs).eventually (gt_mem_nhds hε)] with l hl
  exact (lost_eq hf l).trans_le (ENNReal.ofReal_le_ofReal (le_of_lt hl))

variable [IsProbabilityMeasure P]

lemma lost_expectation (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) (hT : 0 ≤ T) (l) :
    (∫⁻ w, lost l (padded T (R.field d μ) w) ∂P) ≤
      ENNReal.ofReal (tail (box l) (heatBox T μ)) := by
  have h := R.regular ha hd μ
  have hm := padded_meas T h.predictable
  have hi : Measurable (uncurry fun w z => ENNReal.ofReal |padded T (R.field d μ) w z|) :=
    (continuous_abs.measurable.comp hm).ennreal_ofReal
  rw [tail,ofReal_integral_eq_lintegral_ofReal (heatBox_budget hT μ).int.integrableOn
    (ae_of_all _ (heatBox_nn _ _))]
  unfold lost
  rw [lintegral_lintegral_swap hi.aemeasurable]
  refine lintegral_mono fun z => le_trans (lintegral_mono fun w => ?_) (padded_budget R ha hd μ T z).cap
  rw [abs_of_nonneg (padded_nn T h.nonneg w z)]

lemma regular_integrable (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) (T) :
    ∀ᵐ w ∂P, Integrable (padded T (R.field d μ) w) := by
  filter_upwards [(R.regular ha hd μ).finite T] with w hw
  rw [padded,integrable_indicator_iff (band_meas T),IntegrableOn,band_measure]
  exact hw

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.lost_eq
#print axioms Manuscript.Mesh.lost_small
#print axioms Manuscript.Mesh.lost_expectation
#print axioms Manuscript.Mesh.regular_integrable

