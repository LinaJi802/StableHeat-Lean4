import checks.ConvexIntegrable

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

lemma flux_monotone (hr : LocalAC f) (hv : LocalAC v) (hd : ∀ᵐ t, HasDerivAt f (v t) t)
    (hs : ∀ᵐ t, HasDerivAt v (h t) t) (hn : ∀ᵐ t, 0 ≤ f t * h t) :
    Monotone (fun t => f t * v t) := by
  have ha : LocalAC (fun t => f t * v t) := fun R hR => (hr R hR).mul (hv R hR)
  have he : ∀ᵐ t, HasDerivAt (fun x => f x * v x) (v t * v t + f t * h t) t := by
    filter_upwards [hd,hs] with t ht hy
    exact ht.mul hy
  intro s t hst
  rw [← sub_nonneg,ac_difference ha he hst]
  apply intervalIntegral.integral_nonneg_of_ae hst
  filter_upwards [hn] with x hx
  exact add_nonneg (mul_self_nonneg _) hx

theorem no_state (hf : MemLp f 2 volume) (hh : LocallyIntegrable h volume)
    (hd : SecondWeak f h) (hn : ∀ᵐ t, 0 ≤ f t * h t) : f =ᵐ[volume] 0 := by
  obtain ⟨r,v,hr,hv,he,hr',hv'⟩ :=
    second_representative (hf.locallyIntegrable (by norm_num)) hh hd
  have h₁ := hf.ae_eq he
  have h₂ := (memLp_two_iff_integrable_sq h₁.aestronglyMeasurable).mp h₁
  have hp := flux_monotone hr hv hr' hv' (show ∀ᵐ t, 0 ≤ r t * h t from by
    filter_upwards [hn,he] with t ht e
    rwa [← e])
  have ha : LocalAC (fun t => r t ^ 2) := by
    simp_rw [sq]
    exact fun R hR => (hr R hR).mul (hr R hR)
  have hs : ∀ᵐ t, HasDerivAt (fun x => r x ^ 2) (2 * (r t * v t)) t := by
    filter_upwards [hr'] with t ht
    convert ht.pow 2 using 1
    norm_num
    ring
  have hm : Monotone (fun t => 2 * (r t * v t)) :=
    fun _ _ hc => mul_le_mul_of_nonneg_left (hp hc) (by norm_num)
  exact he.trans (ae_of_all _ fun t => sq_eq_zero_iff.mp
    (integrable_convex_zero ha h₂ (fun _ => sq_nonneg _) hs hm t))

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.flux_monotone
#print axioms Manuscript.Sobolev.no_state

