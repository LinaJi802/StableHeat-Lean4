import checks.ConditionalBeforeBorel
import checks.IntegratedLimits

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

theorem laplace_via_smooth (h : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hg : Data φ) (hs : 0 ≤ s) (hst : s ≤ t) :
    P[(fun ω => transform φ (X t ω)) | ℱ s] =ᵐ[P]
      (fun ω => transform (functionV a φ (t-s)) (X s ω)) := by
  obtain ⟨w,hw,hp,hl⟩ := smooth_approximation μ t hg
  have hδ := both_limits h ha hs hst hg hp hl
  have hd := hg.sol ha (t-s)
  exact ae_via_integrals
    (v := fun n => P[(fun ω => transform (w n) (X t ω)) | ℱ s])
    (w := fun n ω => transform (functionV a (w n) (t-s)) (X s ω))
    integrable_condExp (h.transform_integrable hs hd.meas hd.nn)
    (fun _ => integrable_condExp)
    (fun n => h.transform_integrable hs ((hp n).sol ha _).meas ((hp n).sol ha _).nn)
    (fun n => conditional_continuous h ha (hp n) (hw n).1.continuous hs hst) hδ.1 hδ.2

end Details

end Manuscript

#print axioms Manuscript.Details.laplace_via_smooth

