import checks.PrefixProof
import checks.SmallLawGrid

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Squares
open StableHeat
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {D : ℕ → Ω → ℝ} {J k n j : ℕ} {C R δ η : ℝ} {X Y : Ω → ℝ}

def norm₂ (P : Measure Ω) (X : Ω → ℝ) := (eLpNorm (fun w => |X w|) 2 P).toReal

lemma absolute_member (h : Integrable (fun w => X w ^ 2) P) :
    MemLp (fun w => |X w|) 2 P := by
  have hm : AEStronglyMeasurable (fun w => |X w|) P := by
    simpa only [Function.comp_def,sqrt_sq_eq_abs] using!
      continuous_sqrt.comp_aestronglyMeasurable h.aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq hm).mpr (by simpa using h)

lemma norm_finite (h : Integrable (fun w => X w ^ 2) P) :
    eLpNorm (fun w => |X w|) 2 P ≠ ⊤ := (absolute_member h).eLpNorm_ne_top

lemma root (h : Integrable (fun w => X w ^ 2) P) :
    norm₂ P X = √(∫ w, X w ^ 2 ∂P) := by
  rw [norm₂,(absolute_member h).eLpNorm_eq_integral_rpow_norm
    (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,Real.norm_eq_abs,abs_abs,rpow_ofNat,sq_abs,
    ← one_div,← sqrt_eq_rpow,ENNReal.toReal_ofReal (sqrt_nonneg _)]

lemma norm_bound (h : normBound P X C) : norm₂ P X ≤ C := (root h.1).le.trans h.2

end Squares

end Manuscript

#print axioms Manuscript.Squares.absolute_member
#print axioms Manuscript.Squares.norm_finite
#print axioms Manuscript.Squares.root
#print axioms Manuscript.Squares.norm_bound

