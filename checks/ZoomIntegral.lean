import checks.ZoomPlan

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
open Counting Joint
variable {f : Mark → ℝ} {ν : Measure Mark} {F G : Poisson.Field Ω} {W : Ω → ℝ}

lemma finite (h : FiniteAction P a F) : FiniteAction P a (D.lift F) := by
  refine ⟨h.meas.comp (measurable_fst.prodMk (D.mbig.comp measurable_snd)),?_⟩
  filter_upwards [h.finite] with w hw
  have hi : Integrable (fun p => toll (F w p)) ((intensity a).map D.big) := by
    rw [D.map_big]
    exact hw.mono_measure Measure.restrict_le_self
  exact (integrable_map_measure (toll_cont.measurable.comp
    (h.at_mark w)).aestronglyMeasurable D.mbig.aemeasurable).mp hi

lemma charge_eq (h : Plan a ℱ t D.S G) (hm : Measurable (uncurry F))
    (hz : ∀ w p, p.1 ≤ D.S → F w p = 0) (w) :
    charge a (D.lift G) (D.lift F) w = charge a G F w := by
  have h₁ : Measurable (G w) := h.measurable.comp measurable_prodMk_left
  have h₂ : Measurable (F w) := hm.comp measurable_prodMk_left
  refine D.back_intensity (f := fun p => toll (G w p - F w p))
    (toll_cont.measurable.comp (h₁.sub h₂)) (fun p hp => ?_)
  simp only [h.early w p hp,hz w p hp,sub_self,toll,abs_zero,κ_zero]

/-- Scaling transports the same elementary payments, term by term, including
their exponential modular. In particular the stochastic integral has the
same value as a random variable on the original probability space. -/
theorem integral (h : LocalIntegral N D.S (D.clock t) F W)
    (hz : ∀ w p, p.1 ≤ D.S → F w p = 0) :
    LocalIntegral (D.noise N) 0 t (D.lift F) W := by
  obtain ⟨G,Y,V,he,hc,hw⟩ := h.approx
  have hg n : Plan a (D.filtration ℱ) t 0 (D.lift (G n)) := by
    simpa only [D.elapsed_clock,D.elapsed_S] using D.plan (he n).plan le_rfl
  choose Y' V' he' using fun n => (hg n).realize (D.noise N)
  refine ⟨D.finite h.field,_,Y',V',he',?_,?_⟩
  · filter_upwards [hc] with w hh
    exact hh.congr' (Eventually.of_forall fun n =>
      (D.charge_eq (he n).plan h.field.meas hz w).symm)
  filter_upwards [hw,ae_all_iff.mpr fun n => (he n).payment_eq,
    ae_all_iff.mpr fun n => (he' n).payment_eq] with w h₁ h₂ h₃
  exact h₁.congr' (Eventually.of_forall fun n => (h₂ n).trans
    ((D.payment_eq (he n).plan N w).symm.trans (h₃ n).symm))

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.finite
#print axioms StableHeat.Restart.Zoom.charge_eq
#print axioms StableHeat.Restart.Zoom.integral

