import checks.NormalFraction

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

theorem large_remainder (hA : q.B ≤ A) (hι : |ι| = 1) (hs : z = ι*|z|) (hw : 0 ≤ w)
    (hz : 8*rayK (q.σ A) D ι < |z|) :
    let b := q.σ A
    (1/4)*|z| *(b/rayK b D ι)^2 ≤ (1/2)*|z| *(1-ι*nx D b) ∧
    (1/2)*|z| *(1-ι*nx D b) ≤ q.rem D A z w := by
  have hb := q.σ_pos (q.B_pos.trans_le hA)
  have hl := (slope_bounds hb hι D).1
  rw [(smooth_x hb D).deriv] at hl
  obtain ⟨he,h₁,h₂,h₃⟩ := normal_fraction q hA hι hw hz
  have ht := (div_lt_iff₀ (total_increase hb hι D).1).mp
    (he.trans_lt (h₁.trans_lt (h₂.trans_lt h₃)))
  have he' : nx D (q.σ A)*z = nx D (q.σ A)*(ι*|z|) := congrArg _ hs
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hl (abs_nonneg z)]
  refine le_trans ?_ (q.bregman D z (q.B_pos.trans_le hA).le hw)
  unfold slack proj
  linarith only [ht,he',abs_N₁ z (q.σ w)]

end Details

end Manuscript

#print axioms Manuscript.Details.large_remainder

