import checks.GaussianGraphInclusion

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
theorem graph_weak {z : Pair} (h : z ∈ graph) : Weak z.fst z.snd := by
  rw [graph,← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal'] at h
  intro φ hφ hc
  obtain ⟨q,hq,h₁,h₂⟩ := reverse_pair (show Test φ from ⟨hφ,hc⟩)
  have he := h q hq
  rw [pair_inner,scalar .rfl .rfl,scalar .rfl .rfl,gaussian_integral,gaussian_integral,
    ← mul_add,mul_eq_zero] at he
  apply eq_neg_of_add_eq_zero_left
  refine Eq.trans ?_ (he.resolve_left Z_pos.ne')
  congr 1
  · apply integral_congr_ae
    filter_upwards [h₁] with t ht
    change weight t * q.fst t = deriv φ t at ht
    rw [← ht]
    ring
  apply integral_congr_ae
  filter_upwards [h₂] with t ht
  change weight t * q.snd t = φ t at ht
  rw [← ht]
  ring

theorem closure_iff (z : Pair) : z ∈ graph ↔ H1 z.fst z.snd :=
  ⟨fun hz => ⟨Lp.memLp _,Lp.memLp _,graph_weak hz⟩,fun hz => graph_of_weak hz.weak⟩

lemma as_pair (h : H1 f v) :
    (WithLp.toLp 2 (entry h.f_mem,entry h.v_mem) : Pair) ∈ graph :=
  graph_of_weak (weak_congr (entry_vol h.f_mem).symm (entry_vol h.v_mem).symm h.weak)

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.graph_weak
#print axioms Manuscript.Sobolev.closure_iff
#print axioms Manuscript.Sobolev.as_pair

