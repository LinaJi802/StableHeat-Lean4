import checks.TrialWeakDerivative
import StableHeat.Gap.Green

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

namespace Patch
variable (p : Patch)

open StableHeat.Gap

lemma well_bound : ∃ C, ∀ x, ‖p.well x‖ ≤ C := by
  obtain ⟨C,h⟩ := isCompact_Icc.exists_bound_of_continuousOn p.hV
  refine ⟨max 0 C,fun x => ?_⟩
  unfold well
  split
  · exact (h |x| ⟨abs_nonneg _,by assumption⟩).trans (le_max_right _ _)
  rw [norm_zero]
  exact le_max_left _ _

lemma cross_mem (hf : MemLp f 2 m) (hu : MemLp u 2 m) :
    Integrable (cross p.well p.test p.slope f u) m := by
  obtain ⟨C,h⟩ := p.well_bound
  exact ((prod_int p.slope_mem hu).const_mul (1/2:ℝ)).add
    ((prod_int p.test_mem hf).bdd_mul p.meas_well.aestronglyMeasurable (ae_of_all _ h))

def pairing (V f u : ℝ → ℝ) := (∫ x, cross V p.test p.slope f u x ∂m) - dot p.test f

def balance (f u : ℝ → ℝ) (x : ℝ) :=
  weight x * (cross p.well p.test p.slope f u x - p.test x*f x)

lemma balance_mem (hf : MemLp f 2 m) (hu : MemLp u 2 m) :
    Integrable (p.balance f u) :=
  gaussian_integrable.mp ((p.cross_mem hf hu).sub (prod_int p.test_mem hf))

lemma pairing_eq (hf : MemLp f 2 m) (hu : MemLp u 2 m) :
    p.pairing p.well f u = Z * (∫ x, p.balance f u x) := by
  rw [pairing,dot,← integral_sub (p.cross_mem hf hu) (prod_int p.test_mem hf),gaussian_integral]
  rfl

def avg (f : ℝ → ℝ) (x : ℝ) := (f x+f (-x))/2
def side (u : ℝ → ℝ) (x : ℝ) := (u x-u (-x))/2

structure Admissible (f u : ℝ → ℝ) : Prop where
  fm : MemLp f 2 m
  um : MemLp u 2 m
  inner : ContinuousOn (avg f) (Icc 0 p.b)
  outer : ContinuousWithinAt (avg f) (Ici p.b) p.b
  diff : ∀ x, 0 < x → x ≠ p.b → HasDerivAt (avg f) (side u x) x

end Patch

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.Patch.well_bound
#print axioms Manuscript.Enclosure.Patch.cross_mem
#print axioms Manuscript.Enclosure.Patch.balance_mem
#print axioms Manuscript.Enclosure.Patch.pairing_eq
