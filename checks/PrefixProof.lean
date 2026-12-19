import checks.PrefixStatement
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

lemma normBound.square {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → ℝ} {C : ℝ}
    (h : normBound P D C) : (∫ w, D w ^ 2 ∂P) ≤ C^2 := by
  have hp : 0 ≤ ∫ w, D w ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  exact (Real.sq_sqrt hp).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h.2 2)

theorem lemma33 : Lemma33.{u} := by
  intro C δ hδ η hη
  refine ⟨prefixAllowance C δ η,by unfold prefixAllowance; positivity,rfl,?_⟩
  intro Ω m P hP D J hd hs
  apply prefix_bound P (fun i => D (i+1)) J C δ η hδ hη
  · intro j hj
    have h := hd (j+1) ⟨Nat.succ_pos j,hj⟩
    exact ⟨h.1,h.square⟩
  intro n hn
  cases n with
  | zero => simp [partialSum]
  | succ i =>
    have h := hs (i+1) ⟨Nat.succ_pos i,hn⟩
    have ht := h.square
    rw [mul_pow,Real.sq_sqrt (by positivity)] at ht
    exact ⟨h.1,ht⟩

theorem proposition44 : Proposition44 := by
  intro a ha hl μ hm
  obtain ⟨Ω,m,P,hP,𝓕,N,X,Y,v,w,hn,hx,hy,_,hg⟩ := separation ha hl hm
  exact ⟨Ω,m,P,hP,𝓕,N,X,Y,v,w,hn,hx,hy,hg⟩

end Manuscript

#print axioms Manuscript.normBound.square
#print axioms Manuscript.lemma33
#print axioms Manuscript.proposition44

