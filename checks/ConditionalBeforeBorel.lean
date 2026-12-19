import checks.ConditionalSmoothLimit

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
open Heat
variable {φ' ψ : ℝ → ℝ} {A : Set Ω}

theorem conditional_continuous (h : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hg : Data φ) (hc : Continuous φ) (hs : 0 ≤ s) (hst : s ≤ t) :
    P[(fun ω => transform φ (X t ω)) | ℱ s] =ᵐ[P]
      (fun ω => transform (functionV a φ (t-s)) (X s ω)) := by
  have hd := hg.sol ha (t-s)
  have hm := (transform_meas hd.meas hd.nn).comp (h.adapted s hs)
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _)
    (h.transform_integrable (hs.trans hst) hg.meas hg.nn)
    (fun _ _ _ => (h.transform_integrable hs hd.meas hd.nn).integrableOn)
    (fun _ hA _ => (laplace_from_process h ha hg hc hs hst hA).symm) hm.aestronglyMeasurable).symm

theorem conditional_mean_first (h : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hg : Data φ) (hs : 0 ≤ s) (hst : s ≤ t) :
    P[(fun ω => eval (X t ω) φ) | ℱ s] =ᵐ[P]
      (fun ω => eval (X s ω) (Heat.P (t-s) φ)) := by
  have hd := hg.propagate (t-s)
  have hm := (eval_meas_nn hd.meas hd.nn).comp (h.adapted s hs)
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _)
    (h.eval_integrable (hs.trans hst) hg)
    (fun _ _ _ => (h.eval_integrable hs hd).integrableOn)
    (fun _ hA _ => (mean_borel_set h ha hg hs hst hA).symm) hm.aestronglyMeasurable).symm

end Details

end Manuscript

#print axioms Manuscript.Details.conditional_continuous
#print axioms Manuscript.Details.conditional_mean_first

