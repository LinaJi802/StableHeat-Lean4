import checks.GaussianLocalSign

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

namespace Patch
variable (p : Patch)

open StableHeat.Gap
open scoped ContDiff

/-- The regular part is strictly positive wherever the test function
is positive. Both atoms in the pairing have positive coefficients. -/
theorem positive_against (hB : Form.Bounded V) (hV : ∀ x, p.well x < V x)
    (hg : ∀ x, 0 < p.test x) (hd : 0 < p.drop)
    (ht : p.Admissible f u) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (hx : 0 < f x) :
    0 < p.pairing V f u := by
  rw [p.corrected_pairing hB ht]
  have hr : 0 < Z*weight p.b*p.drop/2 :=
    half_pos (mul_pos (mul_pos Z_pos (weight_pos _)) hd)
  refine add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg ?_ (mul_nonneg hr.le (hn _))) (mul_nonneg hr.le (hn _))
  refine gaussian_pos (x := x) (p.correction_mem hB ht.fm)
    (fun t => mul_nonneg (sub_pos.mpr (hV t)).le (mul_nonneg (hg t).le (hn t))) ?_
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact mul_pos (sub_pos.mpr (hV y)) (mul_pos (hg y) hy)

theorem distribution (hB : Form.Bounded V) (hV : ∀ x, p.well x < V x)
    (hg : ∀ x, 0 < p.test x) (hd : 0 < p.drop) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x) :
    0 ≤ p.pairing V f (deriv f) ∧
      ((∃ x, 0 < f x) → 0 < p.pairing V f (deriv f)) := by
  have hc := (contDiff_infty_iff_deriv.mp hf)
  have ht := p.classical_test (hf.continuous.memLp_of_hasCompactSupport hs)
    (hc.2.continuous.memLp_of_hasCompactSupport hs.deriv) (fun x => (hc.1 x).hasDerivAt)
  have hp : (∃ x, 0 < f x) → 0 < p.pairing V f (deriv f) := fun ⟨_,hx⟩ =>
    p.positive_against hB hV hg hd ht hf.continuous hn hx
  refine ⟨?_,hp⟩
  by_cases h : ∃ x, 0 < f x
  · exact (hp h).le
  have he : f = fun _ => 0 := funext fun x =>
    le_antisymm (not_lt.mp fun hx => h ⟨x,hx⟩) (hn _)
  simp [he,pairing,cross,dot,funext (fun t : ℝ => deriv_const t (0:ℝ))]

end Patch

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.Patch.positive_against
#print axioms Manuscript.Enclosure.Patch.distribution
