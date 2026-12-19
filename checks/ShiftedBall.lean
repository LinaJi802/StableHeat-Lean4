import checks.HilbertSelection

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

lemma shifted_lower (hV : Form.Bounded V) (hn : ∀ t, 0 ≤ V t) (p : graph) :
    ‖p‖ ^ 2 ≤ 2 * shifted hV p p := by
  rw [pair_norm,shifted_eq,form_eq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  linarith only [nonnegative_term hV hn (value p),sq_nonneg ‖value p‖]

lemma shifted_bound (hV : Form.Bounded V) (hn : ∀ t, 0 ≤ V t) (hp : shifted hV p p ≤ 1) :
    ‖p‖ ≤ 2 := by nlinarith [shifted_lower hV hn p]

lemma shifted_symmetric (hV : Form.Bounded V) (p q : graph) :
    shifted hV p q = shifted hV q p := by
  rw [shifted_eq,shifted_eq,form_symmetric hV p q,real_inner_comm]

lemma shifted_tangent (hV : Form.Bounded V) (hn : ∀ t, 0 ≤ V t) (p q : graph) :
    2 * shifted hV p q - shifted hV p p ≤ shifted hV q q := by
  have hi := shifted_lower hV hn (q-p)
  rw [map_sub,map_sub] at hi
  change ‖q-p‖^2 ≤ 2 * ((shifted hV q q - shifted hV p q) -
    (shifted hV q p - shifted hV p p)) at hi
  rw [shifted_symmetric hV q p] at hi
  linarith only [hi,sq_nonneg ‖q-p‖]

def WeakLimit (z : ℕ → graph) (p : graph) : Prop :=
  ∀ L : graph →L[ℝ] ℝ, Tendsto (fun n => L (z n)) atTop (𝓝 (L p))

theorem ball_subsequence (hV : Form.Bounded V) (hn : ∀ t, 0 ≤ V t)
    {z : ℕ → graph} (hb : ∀ n, shifted hV (z n) (z n) ≤ 1) :
    ∃ p : graph, shifted hV p p ≤ 1 ∧ ∃ k : ℕ → ℕ, StrictMono k ∧ WeakLimit (z ∘ k) p := by
  have := separable_graph
  obtain ⟨p,k,hk,hw⟩ := hilbert_subsequence (z := z) (fun n => shifted_bound hV hn (hb n))
  refine ⟨p,?_,k,hk,hw⟩
  have hu := ((hw (shifted hV p)).const_mul 2).sub_const (shifted hV p p)
  have hl := le_of_tendsto hu (Eventually.of_forall fun n =>
    (shifted_tangent hV hn p (z (k n))).trans (hb (k n)))
  linarith only [hl]

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.shifted_lower
#print axioms Manuscript.Sobolev.shifted_bound
#print axioms Manuscript.Sobolev.shifted_symmetric
#print axioms Manuscript.Sobolev.shifted_tangent
#print axioms Manuscript.Sobolev.ball_subsequence

