import checks.BackwardProcess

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

def backRead (X : SPDE.Path Ω) (a T : ℝ) (f : SPDE.Surface) (r : ℝ) (w : Ω) :=
  backwardValue a T (SPDE.path X w) f r

theorem backward_process (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : SPDE.Backward a T f) (hT : 0 ≤ T)
    (hc : Continuous (uncurry f)) (hb : ∀ r x, |f r x| ≤ B) :
    IntegralOn N₀ (signedField a u f) T (backRead X a T f) := by
  refine ⟨hx.cadlag.mono (fun w hw => backward_path ha hT (q := SPDE.path X w) hw hf hc hb),
    fun t ht => ?_⟩
  have hh := backward_integral hx ha hf le_rfl ht.1 ht.2
  exact (hh.congr (ae_of_all _ fun w => (backward_eq a _ _ ht).symm)).prob ht.1

theorem backward_equation (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : SPDE.Backward a T f) (hT : 0 ≤ T)
    (hc : Continuous (uncurry f)) (hb : ∀ r x, |f r x| ≤ B)
    {I : ℝ → Ω → ℝ} (hi : IntegralOn N₀ (signedField a u f) T I) :
    ∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) T,
      SPDE.eval (X t w) (f t) = SPDE.eval μ (f 0) +
        (∫ r in Ioc 0 t, SPDE.eval (X r w) (fun y => f r y ^ a)) + I t w := by
  filter_upwards [hx.initial,integral_on_unique hi (backward_process hx ha hf hT hc hb) hT]
    with w h₀ hw
  intro t ht
  rw [hw t ht,backRead,backwardValue,driftPrimitive,trim_eq ht]
  simp only [SPDE.path,h₀]
  unfold SPDE.power
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.backward_process
#print axioms Manuscript.Details.backward_equation

