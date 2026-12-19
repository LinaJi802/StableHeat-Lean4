import checks.EvolvedMeasure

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

theorem mean_evolved (h : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (ht : 0 ≤ t) (hp : Data φ) :
    (∫ ω, eval (X t ω) φ ∂P) = ∫ x, φ x ∂evolved μ t := by
  have e := mean_borel_set h ha hp le_rfl ht (MeasurableSet.univ : MeasurableSet[ℱ 0] univ)
  rw [setIntegral_univ,setIntegral_univ,sub_zero] at e
  rw [e,evolved_integral μ t hp.toBB]
  have eq : (fun ω => eval (X 0 ω) (Heat.P t φ)) =ᵐ[P]
      (fun _ => eval μ (Heat.P t φ)) := h.initial.mono fun _ hw => congrArg (fun ν => SPDE.eval ν (Heat.P t φ)) hw
  exact (integral_congr_ae eq).trans (by rw [integral_const,probReal_univ,one_smul])

theorem mean_semigroup (h : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (hst : s ≤ t) (hp : Data φ) :
    (∫ ω, eval (X s ω) (Heat.P (t-s) φ) ∂P) = ∫ x, φ x ∂evolved μ t := by
  rw [mean_evolved h ha hs (hp.propagate (t-s)),evolved_integral μ s (hp.propagate (t-s)).toBB,
    evolved_integral μ t hp.toBB]
  congr 1
  ext x
  rw [semigroup hp.toBB hs (sub_nonneg.mpr hst),add_sub_cancel]

end Details

end Manuscript

#print axioms Manuscript.Details.mean_evolved
#print axioms Manuscript.Details.mean_semigroup

