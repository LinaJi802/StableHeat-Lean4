import checks.RealizedOperator
import StableHeat.Gap.Second

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space}
open StableHeat.Gap
variable {l a : ℝ} {p q : graph}

lemma bilinear_cross (hV : Form.Bounded V) (p q : graph) :
    bilinear hV p q =
      ∫ t, cross V (value p) (slope p) (value q) (slope q) t ∂m := by
  have h₁ := (Lp.memLp (slope p)).integrable_mul (Lp.memLp (slope q))
  have h₂ := (product_mem hV (value p)).integrable_mul (Lp.memLp (value q))
  rw [form_eq,scalar .rfl .rfl,scalar (potential_ae hV _) .rfl,← integral_const_mul]
  refine (integral_add' (h₁.const_mul (1/2:ℝ)) h₂).symm.trans (integral_congr_ae ?_)
  filter_upwards with t
  simp only [Pi.add_apply,Pi.mul_apply,Gap.cross]
  ring

theorem cross_ae (hV : Form.Bounded V) (hp : ⇑(value p) =ᵐ[m] f)
    (hv : ⇑(slope p) =ᵐ[m] v) (hq : ⇑(value q) =ᵐ[m] g) (hw : ⇑(slope q) =ᵐ[m] w) :
    bilinear hV p q = ∫ t, cross V f v g w t ∂m := by
  rw [bilinear_cross]
  apply integral_congr_ae
  filter_upwards [hp,hv,hq,hw] with t h₁ h₂ h₃ h₄
  simp only [Gap.cross,h₁,h₂,h₃,h₄]

lemma norm_ae {x : Space} (he : ⇑x =ᵐ[m] f) : ‖x‖^2 = normSq f := by
  rw [← real_inner_self_eq_norm_sq,scalar he he]
  exact dot_self f

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.bilinear_cross
#print axioms Manuscript.Sobolev.cross_ae
#print axioms Manuscript.Sobolev.norm_ae

