import checks.JoinedTests

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

namespace Patch
variable (p : Patch)

open StableHeat.Gap

lemma d_inner (ht : p.Admissible f u) (hx : x ∈ Ioo 0 p.b) :
    HasDerivAt (fun z => weight z*p.v z*avg f z)
      (p.balance f u x + p.balance f u (-x)) x := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := p.inside (Ioo_subset_Icc_self hx)
  refine (((weight_deriv x).mul (p.dv hx)).mul (ht.diff x hx.1 hx.2.ne)).congr_deriv ?_
  simp only [balance,cross,Pi.mul_apply,e₁,e₂,e₃,e₄,e₅,e₆,avg,side,weight,neg_sq]
  ring

lemma d_outer (ht : p.Admissible f u) (hx : p.b < x) :
    HasDerivAt (fun z => weight z*(p.c*dpoly z)*avg f z)
      (p.balance f u x + p.balance f u (-x)) x := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := p.outside hx
  refine (((weight_deriv x).mul (p.outer_equation x).2).mul
    (ht.diff x (p.hb.trans hx) hx.ne')).congr_deriv ?_
  simp only [balance,cross,Pi.mul_apply,e₁,e₂,e₃,e₄,e₅,e₆,avg,side,weight,neg_sq]
  ring

lemma no_charge_at_infinity (hf : MemLp f 2 m) :
    IntegrableOn (fun z => weight z*(p.c*dpoly z)*avg f z) (Ioi p.b) := by
  have hi := gaussian_integrable.mp (prod_int p.slope_mem hf)
  refine (((hi.sub hi.comp_neg).div_const 2).integrableOn).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  obtain ⟨_,_,e₃,e₄,_⟩ := p.outside hx
  simp only [Pi.sub_apply,avg,e₃,e₄,weight,neg_sq]
  ring

end Patch

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.Patch.d_inner
#print axioms Manuscript.Enclosure.Patch.d_outer
#print axioms Manuscript.Enclosure.Patch.no_charge_at_infinity
