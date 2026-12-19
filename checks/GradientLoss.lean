import checks.SinkRate

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)

lemma toll_change (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : MemLp f 2 m) (hg : MemLp g 2 m) (h : ∀ x, f x ∈ Icc (0:ℝ) (g x)) :
    toll (StableHeat.W a) g - toll (StableHeat.W a) f ≤
      StableHeat.W a 0 * (normSq g - normSq f) := by
  have hV := Sobolev.potential_bound ha
  have hi := Gap.square_int hf
  have hj := Gap.square_int hg
  rw [toll,toll,← integral_sub (Gap.toll_int hV hg) (Gap.toll_int hV hf),
    normSq,normSq,← integral_sub hj hi,← integral_const_mul]
  refine integral_mono ((Gap.toll_int hV hg).sub (Gap.toll_int hV hf))
    ((hj.sub hi).const_mul _) (fun x => ?_)
  simp only [← mul_sub]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hV.bound x))
    (sub_nonneg.mpr (pow_le_pow_left₀ (h x).1 (h x).2 2))

lemma gradient_cost (ha : a ∈ Ioo (1:ℝ) 2) (hf : H1 f g) :
    Lambda a * normSq f ≤ 1/2 * normSq g + toll (StableHeat.W a) f := by
  have hV := Sobolev.potential_bound ha
  obtain ⟨G⟩ := Lambda_ground ha
  rw [← Gap.cost_eq hV hf]
  exact (G.inequality hV (Sobolev.potential_even ha) hf).1

namespace Subheat
variable (U : Subheat s u)
include U

theorem gradient_loss (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s)
    (hm : MemLp (state u s) 2 m) (ht : s < t) :
    2/s * (Lambda a * freeEnergy u s t - toll (StableHeat.W a) (step u s t)) ≤
      (energy u s - freeEnergy u s t)/(t-s) := by
  obtain ⟨g,h,h'⟩ := U.free_gradient hs ht hm
  have hv : 2*(Lambda a * freeEnergy u s t - toll (StableHeat.W a) (step u s t)) ≤ normSq g :=
    by unfold freeEnergy;linarith only [gradient_cost ha h]
  have hd := sub_pos.mpr ht
  rw [le_div_iff₀ hd]
  refine le_trans ?_ (le_sub_iff_add_le'.mpr h')
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (div_nonneg hd.le hs.le))
  exact le_of_eq (by ring)

end Subheat

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.toll_change
#print axioms Manuscript.LinearEstimate.gradient_cost
#print axioms Manuscript.LinearEstimate.Subheat.gradient_loss

