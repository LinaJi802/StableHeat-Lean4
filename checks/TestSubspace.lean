import checks.GaussianTestPairs

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
def core : Submodule ℝ Pair where
  carrier := {z | inCore z}
  zero_mem' := by
    refine ⟨0,⟨contDiff_const,HasCompactSupport.zero⟩,Lp.coeFn_zero ..,?_⟩
    rw [deriv_zero]
    exact Lp.coeFn_zero ..
  add_mem' := by
    rintro u v ⟨f,hf,he,hd⟩ ⟨g,hg,hi,hj⟩
    have hg' : deriv (f + g) = deriv f + deriv g :=
      funext fun x => deriv_add (hf.smooth.diff x) (hg.smooth.diff x)
    exact ⟨f + g,⟨hf.1.add hg.1,hf.2.add hg.2⟩,(Lp.coeFn_add u.fst v.fst).trans (he.add hi),
      hg'.symm ▸ (Lp.coeFn_add u.snd v.snd).trans (hd.add hj)⟩
  smul_mem' := by
    rintro c z ⟨f,hf,he,hd⟩
    refine ⟨_,hf.scale c,(Lp.coeFn_smul c z.fst).trans ?_,(Lp.coeFn_smul c z.snd).trans ?_⟩
    · filter_upwards [he] with x hx
      simp only [Pi.smul_apply,smul_eq_mul,hx]
    filter_upwards [hd] with x hx
    rw [Pi.smul_apply,smul_eq_mul,hx,deriv_const_mul c (hf.smooth.diff x)]

def graph : Submodule ℝ Pair := core.topologicalClosure

lemma core_in_graph {z : Pair} (hz : inCore z) : z ∈ graph :=
  core.le_topologicalClosure (show z ∈ core from hz)

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.core
#print axioms Manuscript.Sobolev.core_in_graph

