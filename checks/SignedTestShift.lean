import checks.SignedTimeTest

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

def plusTest (f : SPDE.Surface) (B r y : ℝ) := f r y + B

lemma lap_plus (f B) : SPDE.Lap (plusTest f B) = SPDE.Lap f := by
  funext r
  exact congrArg deriv (deriv_add_const' (f := f r) B)

lemma smooth_constant (B : ℝ) : SPDE.Smooth (fun _ => B) := by
  refine ⟨contDiff_const,|B|,abs_nonneg _,fun _ => ?_⟩
  simp [lap,abs_nonneg]

lemma smooth_plus (h : SPDE.Smooth φ) (B : ℝ) :
    SPDE.Smooth (fun x => φ x + B) := by
  obtain ⟨C,hC,hb⟩ := h.bounded
  refine ⟨h.smooth.add contDiff_const,C+|B|,add_nonneg hC (abs_nonneg _),fun x => ?_⟩
  rw [lap,deriv_add_const' B]
  have hc : C ≤ C+|B| := le_add_of_nonneg_right (abs_nonneg _)
  exact ⟨(abs_add_le _ _).trans (add_le_add (hb x).1 le_rfl),
    (hb x).2.1.trans hc,(hb x).2.2.trans hc⟩

lemma regular_plus (h : SPDE.Regular T f) (B) : SPDE.Regular T (plusTest f B) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  exact ⟨fun _ hr => (h.space _ hr).add continuous_const,
    fun y => (h.time y).add continuousOn_const,C+|B|,add_nonneg hC (abs_nonneg _),
    fun _ hr x => (abs_add_le _ _).trans (add_le_add (hb _ hr x) le_rfl)⟩

end Details

end Manuscript

#print axioms Manuscript.Details.lap_plus
#print axioms Manuscript.Details.smooth_constant
#print axioms Manuscript.Details.smooth_plus
#print axioms Manuscript.Details.regular_plus

