import checks.PositiveDistribution

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

namespace Patch
variable (p : Patch)

open StableHeat.Gap

theorem two_boundary_terms (G : Shooting.Ground V l)
    (hB : Form.Bounded V) (he : Function.Even V) :
    (l-1)*dot p.test G.ψ =
      (∫ x, p.correction V G.ψ x ∂m) +
        Z*weight p.b*p.drop/2 * G.ψ p.b + Z*weight p.b*p.drop/2 * G.ψ (-p.b) := by
  have ha := p.classical_test G.sobolev.f_mem G.sobolev.v_mem G.dψ
  have hw := green hB G.sobolev (fun x => ⟨G.dψ x,G.dD he x⟩)
  rw [← p.corrected_pairing hB ha,pairing,hw _ _ p.test_H1]
  ring

theorem strict_ground (G : Shooting.Ground V l)
    (hB : Form.Bounded V) (he : Function.Even V)
    (hV : ∀ x, p.well x < V x) (hg : ∀ x, 0 < p.test x) (hd : 0 < p.drop) :
    0 < (l-1)*dot p.test G.ψ := by
  have ha := p.classical_test G.sobolev.f_mem G.sobolev.v_mem G.dψ
  rw [p.two_boundary_terms G hB he,← p.corrected_pairing hB ha]
  exact p.positive_against hB hV hg hd ha G.ψ_cont (fun x => (G.ψ_pos x).le) (G.ψ_pos 0)

theorem lower_by_pairing (G : Shooting.Ground V l)
    (hB : Form.Bounded V) (he : Function.Even V)
    (hV : ∀ x, p.well x < V x) (hg : ∀ x, 0 < p.test x) (hd : 0 < p.drop) :
    1 < l := by
  have h := p.strict_ground G hB he hV hg hd
  exact sub_pos.mp (pos_of_mul_pos_left h
    (integral_nonneg fun x => (mul_pos (hg x) (G.ψ_pos x)).le))

end Patch

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.Patch.two_boundary_terms
#print axioms Manuscript.Enclosure.Patch.strict_ground
#print axioms Manuscript.Enclosure.Patch.lower_by_pairing
