import checks.BackwardTestEquation
import checks.HorizonReciprocal

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}

def exponentialTest (X : SPDE.Path Ω) (f : SPDE.Surface) (r : ℝ) (w : Ω) :=
  exp (-SPDE.eval (X r w) (f r))

theorem exponential_martingale (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : SPDE.Backward a T f) :
    Martingale (fun i : Icc (0:ℝ) T => exponentialTest X f i.val) (Growth.Horizon.during ℱ T) P ∧
    ∀ t ∈ Icc (0:ℝ) T, ∀ w, exponentialTest X f t w ∈ Ioc (0:ℝ) 1 := by
  have hm (i : Icc (0:ℝ) T) : Measurable[ℱ i.val] (exponentialTest X f i.val) :=
    (transform_meas (hf.base.space _ i.property).measurable (hf.nonneg _ i.property)).comp
      (hx.adapted _ i.property.1)
  have hi (i : Icc (0:ℝ) T) : Integrable (exponentialTest X f i.val) P :=
    hx.transform_integrable i.property.1 (hf.base.space _ i.property).measurable
      (hf.nonneg _ i.property)
  refine ⟨⟨fun i => (hm i).stronglyMeasurable,?_⟩,?_⟩
  · intro i j hij
    exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i.val) (hi j)
      (fun _ _ _ => (hi i).integrableOn)
      (fun _ hA _ => ((hx.segment j.val).backward_laplace ha hf i.property.1 hij
        j.property.2 hA).symm) (hm i).aestronglyMeasurable).symm
  intro t ht w
  exact ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr (eval_nn _ (hf.nonneg t ht)))⟩

end Details

end Manuscript

#print axioms Manuscript.Details.exponential_martingale

