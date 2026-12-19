import checks.PriceOrder

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Remainders
open StableHeat
variable {a s τ T h δ L : ℝ} {μ : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X Y : Path Ω} {u₀ v₀ : Density Ω}

theorem partial_derivatives (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (ht : τ ≤ T)
    (hn : IsNoise a P 𝓕 N) (hx : Solution a P 𝓕 N μ X u₀)
    (hy : Solution a P 𝓕 N μ Y v₀) (hδ : 0 < δ) (hL : 1 ≤ L)
    (hh : h ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ s ∂volume.restrict (Ioc τ T),
      let F := score P T δ L X Y
      DifferentiableAt ℝ (F s) h ∧ DifferentiableAt ℝ (fun z => F z h) s ∧
      deriv (fun z => F z h) s = deriv (F s) h +
        ∫ w, (∫ x, timeWeight T (s+h) x *
          compensator a δ L h x (u₀ s.toNNReal w) (v₀ s.toNNReal w)) ∂P := by
  let q : Jump.Tune := ⟨δ,L,hδ,hL⟩
  let G := Physical.score q T P (extendX X) (extendX Y)
  have hu := (dynamics_iff hn ha).mp hx
  have hv := (dynamics_iff hn ha).mp hy
  filter_upwards [Details.physical_derivative q hu hv ha hτ ht hh,
    Measure.ae_ae_of_ae_prod (Bands.time_slices hu hτ T),
    Measure.ae_ae_of_ae_prod (Bands.time_slices hv hτ T),
    ae_restrict_mem measurableSet_Ioc] with z hd h₁ h₂ hz
  have h₀ := hτ.trans_lt hz.1
  have eh : score P T δ L X Y z =ᶠ[𝓝 h] G z := by
    filter_upwards [Ioi_mem_nhds hh.1] with r hr
    exact score_eq q ha h₀.le hr hn hx hy T
  have ez : (fun r => score P T δ L X Y r h) =ᶠ[𝓝 z] (fun r => G r h) := by
    filter_upwards [Ioi_mem_nhds h₀] with r hr
    exact score_eq q ha (show 0 < r from hr).le hh.1 hn hx hy T
  refine ⟨hd.1.congr_of_eventuallyEq eh,hd.2.differentiableAt.congr_of_eventuallyEq ez,?_⟩
  rw [eh.deriv_eq,ez.deriv_eq]
  exact hd.2.deriv.trans (congrArg (_ + ·)
    (Details.priced_order q hu hv ha ⟨h₀.le,hz.2⟩ hh h₁ h₂))

end Remainders

end Manuscript

#print axioms Manuscript.Remainders.partial_derivatives

