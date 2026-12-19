import checks.PolarDerivative

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
theorem graph_of_weak {z : Pair} (hd : Weak z.fst z.snd) : z ∈ graph := by
  have h₁ : H1 z.fst z.snd := ⟨Lp.memLp _,Lp.memLp _,hd⟩
  rw [graph,← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
  intro q hq
  rw [pair_inner,scalar .rfl .rfl,scalar .rfl .rfl]
  exact gaussian_by_parts h₁ (Lp.memLp _) (Lp.memLp _) ((polar_iff q).mp hq)

lemma divide_weight (hc : Continuous φ) (hs : HasCompactSupport φ) :
    MemLp (fun t => (weight t)⁻¹ * φ t) 2 m := by
  have h : Continuous fun t => (weight t)⁻¹ :=
    (continuous_iff_continuousAt.mpr fun t => (weight_deriv t).continuousAt).inv₀
      (fun t => (weight_pos t).ne')
  exact (h.mul hc).memLp_of_hasCompactSupport hs.mul_left

lemma reverse_entry (hc : Continuous φ) (hs : HasCompactSupport φ) :
    (fun t => weight t * entry (divide_weight hc hs) t) =ᵐ[volume] φ := by
  filter_upwards [entry_vol (divide_weight hc hs)] with t ht
  rw [ht,mul_inv_cancel_left₀ (weight_pos t).ne']

lemma reverse_pair (hφ : Test φ) :
    ∃ q : Pair, q ∈ coreᗮ ∧ (fun t => weight t * q.fst t) =ᵐ[volume] deriv φ ∧
      (fun t => weight t * q.snd t) =ᵐ[volume] φ := by
  have hc := (contDiff_infty_iff_deriv.mp hφ.1).2.continuous
  let x := entry (divide_weight hc hφ.2.deriv)
  let y := entry (divide_weight hφ.1.continuous hφ.2)
  let q : Pair := WithLp.toLp 2 (x,y)
  have he : (fun t => weight t * q.fst t) =ᵐ[volume] deriv φ := reverse_entry hc hφ.2.deriv
  have hg : (fun t => weight t * q.snd t) =ᵐ[volume] φ := reverse_entry hφ.1.continuous hφ.2
  refine ⟨q,(polar_iff q).mpr (weak_congr hg.symm he.symm ?_),he,hg⟩
  exact weak_of_ac (ac_C1 (fun t => (hφ.smooth.diff t).hasDerivAt) hc)
    (ae_of_all _ fun t => (hφ.smooth.diff t).hasDerivAt)

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.graph_of_weak
#print axioms Manuscript.Sobolev.divide_weight
#print axioms Manuscript.Sobolev.reverse_entry
#print axioms Manuscript.Sobolev.reverse_pair

