import checks.StableKilledOperator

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

lemma realized_eigen (hV : Form.Bounded V) (hg : H1 g w) (he : Eigen V l g w) :
    (entry hg.f_mem,l • entry hg.f_mem) ∈ (operator hV).graph := by
  let q : graph := ⟨_,as_pair hg⟩
  rw [operator_graph,relation_iff]
  exact ⟨q,rfl,(cross_equation_iff (p := q) hV (entry_ae hg.f_mem) (entry_ae hg.v_mem)).mpr he⟩

theorem K_positive (ha : a ∈ Ioo (1:ℝ) 2) (h : (x,y) ∈ (K ha).graph) :
    Lambda a * ‖x‖^2 ≤ inner ℝ y x := by
  rw [K,operator_graph,relation_iff] at h
  obtain ⟨z,rfl,hz⟩ := h
  rw [← hz,form_cost,norm_ae .rfl]
  exact ((Lambda_ground ha).some.inequality (potential_bound ha)
    (potential_even ha) (form_domain z)).1

theorem K_simple (ha : a ∈ Ioo (1:ℝ) 2)
    (G : Shooting.Ground (StableHeat.W a) (Lambda a))
    (hx : (x,Lambda a • x) ∈ (K ha).graph) :
    ∃ c : ℝ, x = c • entry G.unit_mem.f_mem := by
  obtain ⟨p,rfl,he⟩ := (eigen_iff (potential_bound ha)).mp hx
  have hh := form_domain p
  obtain ⟨c,hc⟩ := (G.inequality (potential_bound ha) (potential_even ha)
    hh).2 (Gap.cost_eigen he hh)
  refine ⟨c * √(normSq G.ψ),Lp.ext ?_⟩
  filter_upwards [hc,entry_ae G.unit_mem.f_mem,
    Lp.coeFn_smul (c * √(normSq G.ψ)) (entry G.unit_mem.f_mem)] with t h₁ h₂ h₃
  rw [h₃,Pi.smul_apply,smul_eq_mul,h₂,h₁,Shooting.Ground.unit,← mul_assoc,
    mul_assoc c,mul_inv_cancel₀ (sqrt_pos_of_pos G.mass_pos).ne',mul_one]

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.realized_eigen
#print axioms Manuscript.Sobolev.K_positive
#print axioms Manuscript.Sobolev.K_simple

