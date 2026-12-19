import checks.ZoomNoise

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

def lift (F : Poisson.Field Ω) : Poisson.Field Ω := fun w => F w ∘ D.big

lemma plan (h : Plan a ℱ t s F) (hs : D.S ≤ s) :
    Plan a (D.filtration ℱ) (D.elapsed t) (D.elapsed s) (D.lift F) := by
  induction h with
  | zero => exact .zero _
  | @branch r F G A _ hA _ _ ih ik =>
    have hm : MeasurableSet[D.filtration ℱ (D.elapsed r)] A := by
      change MeasurableSet[ℱ (D.clock (D.elapsed r))] A
      rw [D.clock_elapsed]
      exact hA
    convert Plan.branch A hm (ih hs) (ik hs) using 1
    ext w p
    by_cases he : w ∈ A <;> simp [he,lift]
  | @cons r v F _ h₁ h₂ f hf _ ih =>
    have hh : 0 ≤ D.elapsed r := by simpa using D.mono_inv.monotone hs
    exact Plan.cons hh (D.mono_inv.monotone h₁) (D.mono_inv.monotone h₂) (D.big_slab hf)
      (ih (hs.trans h₁))

lemma back_integral (ν : Measure Mark) (hf : Measurable f) (hz : ∀ p, p.1 ≤ D.S → f p = 0) :
    (∫ p, f (D.big p) ∂D.reduce ν) = ∫ p, f p ∂ν := by
  refine (D.read_reduce ν (hf.comp D.mbig) (fun p hp => by
    rw [comp_apply,D.big_small]
    exact hz p (not_lt.mp hp))).trans ?_
  simp only [comp_apply,D.big_small]

lemma back_intensity (hf : Measurable f) (hz : ∀ p, p.1 ≤ D.S → f p = 0) :
    (∫ p, f (D.big p) ∂intensity a) = ∫ p, f p ∂intensity a := by
  have he := D.back_integral (intensity a) hf hz
  rw [reduce,D.map_small] at he
  exact he

lemma payment_eq (h : Plan a ℱ t D.S F) (N : Noise a P ℱ) (w : Ω) :
    Poisson.payment (D.noise N) (D.lift F) w = Poisson.payment N F w := by
  have hm : Measurable (F w) := h.measurable.comp measurable_prodMk_left
  exact congrArg₂ (· - ·) (D.back_integral (N.N w) hm (h.early w))
    (D.back_intensity hm (h.early w))

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.plan
#print axioms StableHeat.Restart.Zoom.back_integral
#print axioms StableHeat.Restart.Zoom.back_intensity
#print axioms StableHeat.Restart.Zoom.payment_eq

