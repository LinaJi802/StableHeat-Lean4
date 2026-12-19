import checks.TimeTests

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

/-- Independent of the sign of the test. Derivatives in time need only
hold in the interior, with a continuous extension to both endpoints. -/
structure SignedCurve (T : ℝ) (f d : SPDE.Surface) : Prop where
  base : SPDE.Regular T f
  time : SPDE.Regular T d
  space : SPDE.Regular T (SPDE.Lap f)
  smooth : ∀ r ∈ Icc 0 T, SPDE.Smooth (f r)
  derivative : ∀ r ∈ Ioo 0 T, ∀ x, HasDerivAt (fun t => f t x) (d r x) r

def constantEnds (T : ℝ) (f : SPDE.Surface) (r : ℝ) := f (min (max r 0) T)

lemma constantEnds_eq (f) (hr : r ∈ Icc (0:ℝ) T) : constantEnds T f r = f r := by
  rw [constantEnds,max_eq_left hr.1,min_eq_left hr.2]

lemma constantEnds_field (hf : SPDE.Regular T f) (hT : 0 ≤ T) :
    SPDE.Field (constantEnds T f) := by
  have hb (r : ℝ) : min (max r 0) T ∈ Icc 0 T :=
    ⟨le_min (le_max_right _ _) hT,min_le_right _ _⟩
  have h₁ (x) : Continuous (fun r => constantEnds T f r x) :=
    (hf.time x).comp_continuous (show Continuous (fun r : ℝ => min (max r 0) T)
      by fun_prop) hb
  have h₂ (t) : Continuous (constantEnds T f t) := hf.space _ (hb t)
  obtain ⟨B,hB,hb'⟩ := hf.bound
  exact ⟨measurable_uncurry_of_continuous_of_measurable h₁ (fun r => (h₂ r).measurable),
    h₂,h₁,B,hB,fun r => hb' _ (hb r)⟩

end Details

end Manuscript

#print axioms Manuscript.Details.SignedCurve
#print axioms Manuscript.Details.constantEnds_eq
#print axioms Manuscript.Details.constantEnds_field

