import StableHeat.Paper.Equation
import StableHeat.WeakLp.Interval

noncomputable section
namespace StableHeat.Truncated
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat Paper
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d s t r C : ℝ} {X : Path Ω} {u : Density Ω} {N : Noise a P ℱ} {μ : State}
  {σ : Ω → ℝ} {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ} {F : Poisson.Field Ω}
variable [IsProbabilityMeasure P]

/-- Only the integral identity is needed. The field can be nonlinear in the mark. -/
def Tested (N : Noise a P ℱ) (X : Path Ω) (f : ℝ → ℝ) (F : Poisson.Field Ω) :=
  ∀ t ≥ 0, LocalIntegral N 0 t (segmentField F 0 t) (output X f 0 t)

lemma Tested.step (h : Tested N X f F) (hf : Test f)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun r => X (max r 0) w)) (hs : 0 ≤ s) (ht : s ≤ t) :
    LocalIntegral N s t (segmentField F s t) (output X f s t) := by
  have he := ((h t (hs.trans ht)).add ((h s hs).extend ht).neg)
  have heq : (fun w p => segmentField F 0 t w p + -segmentField F 0 s w p) =
      segmentField F s t := by
    ext w p
    rw [← segment_join _ hs ht w p]
    ring
  rw [heq] at he
  apply (he.tail le_rfl hs ht (fun w p hp => by
    simp [segmentField,not_lt.mpr hp])).congr
  filter_upwards [hc] with w hw
  rw [← output_join _ hf hw le_rfl hs ht]
  ring

def rounded (F : Poisson.Field Ω) (σ : Ω → ℝ) (n : ℕ) (s t : ℝ) (w : Ω) :=
  segmentField F s (upperTime n s t (σ w)) w

omit m in
lemma split_segment (F : Poisson.Field Ω) (w : Ω) (p : Mark) (hs : s ≤ r) (b : ℝ) :
    segmentField F s (min r b) w p + segmentField F r (max r b) w p =
      segmentField F s b w p := by
  unfold segmentField
  simp only [mem_Ioc]
  split_ifs <;> grind

end StableHeat.Truncated

#print axioms StableHeat.Truncated.Tested.step
#print axioms StableHeat.Truncated.split_segment

