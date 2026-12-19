import checks.ConditionalError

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

omit [IsProbabilityMeasure P] in
theorem ae_via_integrals {F G : Ω → ℝ} {v w : ℕ → Ω → ℝ}
    (hF : Integrable F P) (hG : Integrable G P) (hv : ∀ n, Integrable (v n) P)
    (hw : ∀ n, Integrable (w n) P) (he : ∀ n, v n =ᵐ[P] w n)
    (h₁ : Tendsto (fun n => ∫ ω, |F ω - v n ω| ∂P) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => ∫ ω, |G ω - w n ω| ∂P) atTop (𝓝 0)) : F =ᵐ[P] G := by
  have hl := h₁.add h₂
  rw [zero_add] at hl
  have hn : ∀ ω, 0 ≤ |F ω - G ω| := fun _ => abs_nonneg _
  have hz : (∫ ω, |F ω - G ω| ∂P) ≤ 0 := by
    refine ge_of_tendsto' hl fun n => ?_
    apply le_trans _ (le_of_eq (integral_add (hF.sub (hv n)).abs (hG.sub (hw n)).abs))
    refine integral_mono_ae (hF.sub hG).abs
      ((hF.sub (hv n)).abs.add (hG.sub (hw n)).abs) ?_
    filter_upwards [he n] with ω hω
    change |F ω - G ω| ≤ |F ω - v n ω| + |G ω - w n ω|
    rw [hω,abs_sub_comm (G ω)]
    exact abs_sub_le _ _ _
  exact ((integral_eq_zero_iff_of_nonneg hn (hF.sub hG).abs).mp
    (le_antisymm hz (integral_nonneg hn))).mono fun _ e => sub_eq_zero.mp (abs_eq_zero.mp e)

end Details

end Manuscript

#print axioms Manuscript.Details.ae_via_integrals

