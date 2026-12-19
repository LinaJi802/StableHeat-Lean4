import checks.BaseModeInDomain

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
variable (P : StableHeat.Profile a)

theorem odd_domain (he : Function.Even P.F) :
    ∃ x : Space, x ≠ 0 ∧
      ⇑x =ᵐ[m] (fun t => exp (t^2/2) * deriv P.F t) ∧
      (x,StableHeat.p a • x) ∈ (operator (profile_bounded P he)).graph := by
  have h := Gap.odd_mem P he
  have hb := profile_bounded P he
  let z := entry h.f_mem
  have hz : z ≠ 0 := by
    have hpos := Gap.odd_mass P he
    rw [← norm_ae (entry_ae h.f_mem)] at hpos
    intro heq
    change entry h.f_mem = 0 at heq
    simp [heq] at hpos
  have heig : (z,StableHeat.p a • z) ∈ (operator hb).graph :=
    realized_eigen hb h (green hb h fun t => ⟨P.doddG t,P.doddV t⟩)
  refine ⟨-z,neg_ne_zero.mpr hz,?_,?_⟩
  · filter_upwards [Lp.coeFn_neg z,entry_ae h.f_mem] with t hn ht
    change z t = P.oddG t at ht
    rw [hn,Pi.neg_apply,ht,P.oddG_eq,(P.dF t).deriv,mul_neg,neg_neg,one_div,inv_mul_eq_div]
  rw [smul_neg]
  exact (operator hb).graph.neg_mem heig

theorem strict_potential_effect (he : Function.Even P.F) :
    ∃ l, IsLeast (pointSpectrum (operator (profile_bounded P he))) l ∧ γ a < l ∧ l < StableHeat.p a := by
  obtain ⟨l,_,⟨G⟩⟩ := Shooting.ground_for_profile P
  have hb := profile_bounded P he
  refine ⟨l,?_,P.gamma_lt G.toMode,P.lt_p G.toMode⟩
  rw [pointSpectrum_eq]
  constructor
  · exact ⟨G.unit,G.dunit,G.unit_mem,by rw [G.unit_norm]; norm_num,
      green hb G.unit_mem (G.unit_classical (P.W_even he))⟩
  rintro b ⟨f,v,hf,hp,hu⟩
  have h := (G.inequality hb (P.W_even he) hf).1
  rw [Gap.cost_eigen hu hf] at h
  exact le_of_mul_le_mul_right h hp

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.odd_domain
#print axioms Manuscript.Sobolev.strict_potential_effect

