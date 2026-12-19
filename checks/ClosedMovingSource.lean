import checks.MovingSource

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Joint
variable {a h x y τ T s t r C B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ} {Z : Ω → ℝ}

theorem moving_closed (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (ht : s ≤ t) {F : ℕ → SPDE.Surface} {X' : ℕ → Ω → ℝ}
    (hi : ∀ n, LocalIntegral N₀ s t (movingSource a u (F n) s t) (X' n))
    (hb : ∀ n, ∀ r ∈ Ioc s t, ∀ y, |F n r y| ≤ B)
    (hf : ∀ r ∈ Ioc s t, ∀ y, Tendsto (fun n => F n r y) atTop (𝓝 (f r y)))
    (hz : ∀ᵐ w ∂P, Tendsto (fun n => X' n w) atTop (𝓝 (Z w))) :
    LocalIntegral N₀ s t (movingSource a u f s t) Z := by
  have hl := moving_limit a u (F := F) (f := f) (s := s) (t := t)
  have hd := toll_integrable hx ha hs t B
  have hm : Measurable (Function.uncurry (movingSource a u f s t)) :=
    measurable_of_tendsto_metrizable (fun n => (hi n).field.meas)
      (tendsto_pi_nhds.mpr fun z => hl z.1 z.2 hf)
  have hk : FiniteAction P a (movingSource a u f s t) := by
    refine ⟨hm,?_⟩
    filter_upwards [hd] with w hw
    have hm' := toll_cont.measurable.comp (hm.comp (measurable_prodMk_left (x := w)))
    refine hw.mono' hm'.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (toll_nn _)]
    exact source_bound a u w p fun r hr y =>
      le_of_tendsto ((hf r hr y).abs) (Eventually.of_forall fun n => hb n r hr y)
  refine LocalIntegral.dominated ht hi hk ?_ ?_ hz
  · filter_upwards [hd] with w hw
    exact ⟨_,hw,fun n => ae_of_all _ fun p => source_bound a u w p (hb n)⟩
  exact ae_of_all _ fun w => ae_of_all _ fun p => hl w p hf

end Details

end Manuscript

#print axioms Manuscript.Details.moving_closed

