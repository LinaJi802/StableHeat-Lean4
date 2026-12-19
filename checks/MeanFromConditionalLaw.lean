import checks.EventAndHistory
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

theorem criteria_by_ratio (q : Share H m₀) (ht : D.S+D.h ≤ 1) (hg : IntervalRule a R L b d) :
    ∀ᵐ w ∂shifted P X Y m₀, D.passes d R (X D.S w,Y D.S w) →
      L ≤ stepMean (shifted P X Y m₀) ℱ X Y b D.S (D.S+D.h) w := by
  have hm := (H.high.adapted D.S D.hS).prodMk (H.low.adapted D.S D.hS)
  have := q.prob
  let Q := shifted P X Y m₀
  let A := {w | D.passes d R (X D.S w,Y D.S w)}
  have hA : MeasurableSet[ℱ D.S] A := hm (D.mpasses d R)
  have hi := (q.step_moment D.hS (le_add_of_nonneg_right D.hh.le) ht hg.bound.le).1.integrable
    (by norm_num)
  have hu : Measurable[ℱ D.S] (stepMean Q ℱ X Y b D.S (D.S+D.h)) :=
    stronglyMeasurable_condExp.measurable
  change ∀ᵐ w ∂Q, w ∈ A → L ≤ stepMean Q ℱ X Y b D.S (D.S+D.h) w
  rw [← ae_restrict_iff' (ℱ.le _ _ hA)]
  refine past_le (measurable_const (a := L)) hu (integrable_const _)
    integrable_condExp.integrableOn ?_
  intro E hE
  rw [Measure.restrict_restrict (ℱ.le _ _ hE),stepMean,setIntegral_condExp (ℱ.le _) hi (hE.inter hA)]
  apply D.event_bound q ht hg (hE.inter hA)
  intro w hw
  obtain ⟨ho,hp,hf,hs,hy,hr⟩ := (D.passes_iff X Y w).mp hw.2
  exact D.admissible ho hp hf hs hy hr

theorem mean_by_ratio (q : Share H m₀) (hx : Pin μ η m₀ D.ξ) (ht : D.S+D.h ≤ 1)
    (hg : IntervalRule a R L b d) :
    ∀ᵐ w ∂shifted P X Y m₀,
      capital X Y D.S w ≤ d*D.h^p a →
      D.weight * eval (Y D.S w) (Growth.window (1/32) D.h D.ξ) ≤ R →
      D.h⁻¹ * moment2 X Y D.ξ D.S w ≤ R →
      L ≤ stepMean (shifted P X Y m₀) ℱ X Y b D.S (D.S+D.h) w := by
  let _ := q.prob
  have hs : D.S ∈ Icc (0:ℝ) 1 := ⟨D.hS,(le_add_of_nonneg_right D.hh.le).trans ht⟩
  have hq := q.pinned hx
  filter_upwards [D.criteria_by_ratio q ht hg,hq.ordered,hq.positive _ hs,hq.finite2 hs]
    with w hw ho hp hf h₁ h₂ h₃
  exact hw ((D.passes_iff X Y w).mpr ⟨ho _ hs,hp,hf,h₁,h₂,h₃⟩)

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.criteria_by_ratio
#print axioms StableHeat.Restart.Zoom.mean_by_ratio

