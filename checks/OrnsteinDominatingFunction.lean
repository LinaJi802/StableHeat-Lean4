import checks.ShortGaussianBounds
import checks.OrnsteinGenerator

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
open Heat
variable {x t : ℝ}

def differenceQuotient (φ : ℝ → ℝ) (t x : ℝ) := (ou t φ x - φ x) / t

lemma difference_uniform (hp : Smooth φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t > 0, ∀ x, |differenceQuotient φ t x| ≤ B * (1+|x|) := by
  obtain ⟨B,hB,hb⟩ := hp.bounded
  refine ⟨B,hB,fun t ht x => ?_⟩
  rw [differenceQuotient,abs_div,abs_of_pos ht,div_le_iff₀ ht,ou_expansion hp ht.le,
    add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (spread_nn ht.le)]
  have h₁ := shrink_test_le hp (fun y => (hb y).2.1) ht.le x
  have h₂ := mul_le_mul (spread_le t) (curvature_le (fun y => (hb y).2.2) t x)
    (abs_nonneg _) ht.le
  exact (add_le_add h₁ h₂).trans (by nlinarith only [mul_nonneg hB ht.le])

theorem error_envelope (hp : Smooth φ) :
    ∃ f : ℝ → ℝ, Integrable f m ∧ ∀ t > 0, ∀ x,
      (differenceQuotient φ t x - Details.generator φ x)^2 ≤ f x := by
  obtain ⟨B,hB,hb⟩ := difference_uniform hp
  have h₀ : MemLp (fun x : ℝ => |x|) 2 m := Gap.linear_mem.norm
  have h₁ : MemLp (fun x : ℝ => 1 + |x|) 2 m := (memLp_const (1:ℝ)).add h₀
  refine ⟨_,Gap.square_int (h₁.const_mul (2*B)),fun t ht x => ?_⟩
  have hg : |Details.generator φ x| ≤ B * (1+|x|) :=
    le_of_tendsto (ou_generator hp x).abs
      (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hb s hs x)
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (abs_sub _ _).trans ((add_le_add (hb t ht x) hg).trans_eq (by ring))

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.difference_uniform
#print axioms Manuscript.Sobolev.error_envelope

