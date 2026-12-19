import checks.JoinCharges

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

namespace Patch
variable (p : Patch)

open StableHeat.Gap

def correction (V f : ℝ → ℝ) (x : ℝ) := (V x-p.well x)*(p.test x*f x)

lemma cross_change (V f u : ℝ → ℝ) :
    (fun x => cross V p.test p.slope f u x - cross p.well p.test p.slope f u x) = p.correction V f := by
  ext x
  unfold cross correction
  ring

lemma correction_mem (hV : Form.Bounded V) (hf : MemLp f 2 m) :
    Integrable (p.correction V f) m :=
  p.cross_change V f p.slope ▸
    (cross_int hV p.test_mem p.slope_mem hf p.slope_mem).sub (p.cross_mem hf p.slope_mem)

lemma corrected_pairing (hV : Form.Bounded V) (ht : p.Admissible f u) :
    p.pairing V f u =
      (∫ x, p.correction V f x ∂m) +
        Z*weight p.b*p.drop/2 * f p.b + Z*weight p.b*p.drop/2 * f (-p.b) := by
  rw [add_assoc,← p.charges ht,← p.cross_change V f u,
    integral_sub (cross_int hV p.test_mem p.slope_mem ht.fm ht.um) (p.cross_mem ht.fm ht.um),
    pairing,pairing]
  ring

lemma corrected_cost (hV : Form.Bounded V) :
    cost V p.test p.slope - normSq p.test =
      (∫ x, p.correction V p.test x ∂m) + Z*weight p.b*p.drop*p.g p.b := by
  have h := p.corrected_pairing hV p.self_test
  obtain ⟨e,d,_⟩ := p.inside ⟨p.hb.le,le_rfl⟩
  simp only [pairing,dot,cross,e,d,← sq] at h
  rw [cost,normSq]
  exact h.trans (by ring)

lemma whole_line (h : Function.Even V) (hi : ∀ x ∈ Icc 0 p.b, p.V x < V x)
    (ho : ∀ x, 0 < V x) : ∀ x, p.well x < V x := by
  intro x
  unfold well
  split
  · have he : V |x| = V x := by
      rcases le_total 0 x with h'|h'
      · rw [abs_of_nonneg h']
      rw [abs_of_nonpos h',h x]
    exact (hi _ ⟨abs_nonneg _,by assumption⟩).trans_eq he
  exact ho _

end Patch

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.Patch.cross_change
#print axioms Manuscript.Enclosure.Patch.correction_mem
#print axioms Manuscript.Enclosure.Patch.corrected_pairing
#print axioms Manuscript.Enclosure.Patch.corrected_cost
#print axioms Manuscript.Enclosure.Patch.whole_line
