import checks.VariableThreshold

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T v x y : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {F : Poisson.Field Ω} {H : SPDE.Density Ω}

def lowMark (H : SPDE.Density Ω) (F : Poisson.Field Ω) (v : ℝ) : Poisson.Field Ω :=
  fun w p => if |linearField H w p| ≤ v then F w p else 0
def highMark (H : SPDE.Density Ω) (F : Poisson.Field Ω) (v : ℝ) : Poisson.Field Ω :=
  fun w p => if |linearField H w p| ≤ v then 0 else F w p

omit m in
lemma mark_split (H : SPDE.Density Ω) (F : Poisson.Field Ω) (v : ℝ) (w p) :
    F w p = lowMark H F v w p + highMark H F v w p := by
  unfold lowMark highMark
  split <;> simp

lemma split_known (hh : Predictable ℱ H) (hf : Known ℱ F) (v : ℝ) :
    Known ℱ (lowMark H F v) ∧ Known ℱ (highMark H F v) := by
  let _ := predict ℱ
  have he : MeasurableSet {q : Ω × Mark | |linearField H q.1 q.2| ≤ v} :=
    measurableSet_le (continuous_abs.measurable.comp (linearField_known hh)) measurable_const
  exact ⟨Measurable.ite he hf measurable_const,Measurable.ite he measurable_const hf⟩

lemma split_control (h : Controlled P a T F H) (v : ℝ) :
    Controlled P a T (lowMark H F v) H ∧ Controlled P a T (highMark H F v) H := by
  constructor <;> filter_upwards [h] with q hq <;> intro ht
  · unfold lowMark
    split
    · exact hq ht
    rw [abs_zero]
    exact abs_nonneg _
  unfold highMark
  split
  · rw [abs_zero]; exact abs_nonneg _
  exact hq ht

end Details

end Manuscript

#print axioms Manuscript.Details.mark_split
#print axioms Manuscript.Details.split_known
#print axioms Manuscript.Details.split_control

