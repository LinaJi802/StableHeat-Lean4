import checks.Specification

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

/- Statements of Lemma 2.1 and its mild-solution conventions.
The names of the two solution operators are existentially quantified.
Their values at positive times must agree with every nonnegative mild solution. -/
abbrev Field := ℝ → ℝ → ℝ

def Datum (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, 0 ≤ f x ∧ f x ≤ C

def heatFunction (f : ℝ → ℝ) (t x : ℝ) :=
  if 0 < t then (∫ y, heat t (x-y) * f y) else f x

def heatMeasure (μ : Measure ℝ) (t x : ℝ) := ∫ y, heat t (x-y) ∂μ

def Mild (a : ℝ) (initial V : Field) : Prop :=
  Measurable (uncurry V) ∧ (∀ t > 0, ∀ x, 0 ≤ V t x) ∧ ∀ t > 0, ∀ x,
    V t x = initial t x - ∫ r in Ioo 0 t, ∫ y, heat (t-r) (x-y) * V r y ^ a

def FiniteTerms (a : ℝ) (V : Field) : Prop :=
  ∀ t > 0, ∀ x, (∀ s ∈ Ioo 0 t, Integrable (fun y => heat (t-s) (x-y) * V s y ^ a)) ∧
    IntegrableOn (fun s => ∫ y, heat (t-s) (x-y) * V s y ^ a) (Ioo 0 t)

def Lemma21 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∃ (V : Measure ℝ → Field) (U : (ℝ → ℝ) → Field),
    (∀ μ : Measure ℝ, IsFiniteMeasure μ →
      Mild a (heatMeasure μ) (V μ) ∧ FiniteTerms a (V μ) ∧
      ∀ W, Mild a (heatMeasure μ) W → ∀ t > 0, W t = V μ t) ∧
    (∀ f, Datum f → U f 0 = f ∧ Mild a (heatFunction f) (U f) ∧ FiniteTerms a (U f) ∧
      ∀ W, W 0 = f → Mild a (heatFunction f) W → ∀ t ≥ 0, W t = U f t) ∧
    (∀ μ : Measure ℝ, IsFiniteMeasure μ → ∀ s > 0, ∀ t > 0,
      Datum (V μ s) ∧ U (V μ s) t = V μ (t+s)) ∧
    (∀ μ ν : Measure ℝ, IsFiniteMeasure μ → IsFiniteMeasure ν → ∀ t > 0, ∀ x,
      0 ≤ V (μ+ν) t x - V μ t x ∧ V (μ+ν) t x - V μ t x ≤ V ν t x ∧
      V ν t x ≤ heatMeasure ν t x) ∧
    ∀ f g, Datum f → Datum g → ∀ t > 0, ∀ x,
      max (U f t x - U g t x) 0 ≤ ∫ y, heat t (x-y) * max (f y - g y) 0

end Manuscript

#print axioms Manuscript.Lemma21

