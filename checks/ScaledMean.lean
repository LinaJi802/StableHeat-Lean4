import checks.MeasurableCriteria

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
namespace Zoom
variable (D : Zoom a)
open Growth
variable {b L R m₀ : ℝ} {A : Set Ω} {H : Twin N μ η X Y u v}

variable [IsProbabilityMeasure P]

theorem on_criteria (q : Share H m₀) (ht : D.S+D.h ≤ 1) (hg : IntervalRule a R L b d) :
    ∀ᵐ w ∂shifted P X Y m₀, D.passes d R (X D.S w,Y D.S w) →
      L ≤ stepMean (shifted P X Y m₀) ℱ X Y b D.S (D.S+D.h) w := by
  have hm := (H.high.adapted D.S D.hS).prodMk (H.low.adapted D.S D.hS)
  refine q.mean_on D.hS (le_add_of_nonneg_right D.hh.le) ht hg.bound.le
    (hm (D.mpasses d R)) ?_
  intro E hE hsub _
  apply D.lower H ht hg hE
  intro w hw
  obtain ⟨ho,hp,hf,hs,hy,hr⟩ := (D.passes_iff X Y w).mp (hsub hw)
  exact D.admissible ho hp hf hs hy hr

theorem mean (q : Share H m₀) (hx : Pin μ η m₀ D.ξ) (ht : D.S+D.h ≤ 1)
    (hg : IntervalRule a R L b d) :
    ∀ᵐ w ∂shifted P X Y m₀,
      capital X Y D.S w ≤ d*D.h^p a →
      D.weight * eval (Y D.S w) (Growth.window (1/32) D.h D.ξ) ≤ R →
      D.h⁻¹ * moment2 X Y D.ξ D.S w ≤ R →
      L ≤ stepMean (shifted P X Y m₀) ℱ X Y b D.S (D.S+D.h) w := by
  let _ := q.prob
  have hs : D.S ∈ Icc (0:ℝ) 1 := ⟨D.hS,(le_add_of_nonneg_right D.hh.le).trans ht⟩
  have hq := q.pinned hx
  filter_upwards [D.on_criteria q ht hg,hq.ordered,hq.positive _ hs,hq.finite2 hs]
    with w hw ho hp hf h₁ h₂ h₃
  exact hw ((D.passes_iff X Y w).mpr ⟨ho _ hs,hp,hf,h₁,h₂,h₃⟩)

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.on_criteria
#print axioms StableHeat.Restart.Zoom.mean

