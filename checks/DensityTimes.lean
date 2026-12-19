import checks.StateJumps

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}

omit [IsProbabilityMeasure P] in
lemma represents_ae (hx : Solution N μ X u) :
    ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))), Represents (X p.2 p.1) (u p.2 p.1) := by
  filter_upwards [hx.represents] with p hp
  exact ⟨hx.predictable.space _ _,hx.nonneg _ _,hp⟩

omit [IsProbabilityMeasure P] in
theorem density_times (hx : Solution N μ X u) (hy : Solution N μ Y v) :
    ∀ᵐ w ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      Represents (X s w) (u s w) ∧ Represents (Y s w) (v s w) ∧
      ∀ h > 0, ∀ x,
        M h x (leftLim (fun t => X t w) s) + M h x (leftLim (fun t => Y t w) s)
          = Heat.P h (u s w + v s w) x ∧
        M h x (leftLim (fun t => X t w) s) - M h x (leftLim (fun t => Y t w) s)
          = Heat.P h (u s w - v s w) x := by
  filter_upwards [left_values hx,left_values hy,
    Measure.ae_ae_of_ae_prod (represents_ae hx),
    Measure.ae_ae_of_ae_prod (represents_ae hy)] with w hx₀ hy₀ hx₁ hy₁
  filter_upwards [hx₀,hy₀,hx₁,hy₁] with s hX hY hu hv
  refine ⟨hu,hv,fun h hh x => ?_⟩
  rw [hX,hY]
  exact density_values (X := X) (Y := Y) (u := u) (v := v) (s := s) (w := w) hu hv hh x

end Details

end Manuscript

#print axioms Manuscript.Details.represents_ae
#print axioms Manuscript.Details.density_times

