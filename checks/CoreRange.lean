import checks.ShiftedOscillatorEquation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space} {p q : graph} {s t C : ℝ}

def coreRange (hV : Form.Bounded V) : Submodule ℝ Space where
  carrier := {z | ∃ (x y : Space) (φ : ℝ → ℝ), Test φ ∧ ⇑x =ᵐ[m] φ ∧
    (x,y) ∈ relation hV ∧ x+y = z}
  zero_mem' := ⟨0,0,0,⟨contDiff_const,HasCompactSupport.zero⟩,Lp.coeFn_zero ..,
    (relation hV).zero_mem,zero_add _⟩
  add_mem' := by
    rintro _ _ ⟨x,y,f,hf,hx,h,rfl⟩ ⟨w,z,g,hg,hw,h',rfl⟩
    exact ⟨x+w,y+z,f+g,⟨hf.1.add hg.1,hf.2.add hg.2⟩,
      (Lp.coeFn_add _ _).trans (hx.add hw),(relation hV).add_mem h h',by abel⟩
  smul_mem' := by
    rintro c _ ⟨x,y,φ,hφ,hx,h,rfl⟩
    refine ⟨c • x,c • y,_,hφ.scale c,(Lp.coeFn_smul c x).trans ?_,
      (relation hV).smul_mem c h,(smul_add c x y).symm⟩
    filter_upwards [hx] with t ht
    rw [Pi.smul_apply,smul_eq_mul,ht]

lemma ungauge_test (hφ : Test φ) : Test (ungauge φ) :=
  ⟨(root_smooth.inv fun t => (root_pos t).ne').mul hφ.1,hφ.2.mul_left⟩

theorem flat_range (hV : Form.Bounded V) (hφ : Test φ) :
    ∃ x y : Space, x + y ∈ coreRange hV ∧
      ⇑(U x) =ᵐ[volume] φ ∧ ⇑(U y) =ᵐ[volume] action V φ := by
  let x := U.symm ((test_flat hφ).base.toLp φ)
  let y := U.symm ((action_mem hV hφ).toLp _)
  have hx : U x = (test_flat hφ).base.toLp _ := U.apply_symm_apply _
  have hy : U y = (action_mem hV hφ).toLp _ := U.apply_symm_apply _
  have e : ⇑(U x) =ᵐ[volume] φ := hx.symm ▸ (test_flat hφ).base.coeFn_toLp
  refine ⟨x,y,⟨x,y,_,ungauge_test hφ,coordinates_ae e,?_,rfl⟩,e,?_⟩
  · rw [← operator_graph,conjugate,hx,hy]
    exact action_on_tests hV hφ
  rw [hy]
  exact (action_mem hV hφ).coeFn_toLp

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.coreRange
#print axioms Manuscript.Sobolev.ungauge_test
#print axioms Manuscript.Sobolev.flat_range

