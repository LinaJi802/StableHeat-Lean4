import checks.BoundedPotential
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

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

instance graph_complete : CompleteSpace graph :=
  core.isClosed_topologicalClosure.completeSpace_coe

def value : graph →L[ℝ] Space :=
  (WithLp.fstL 2 ℝ Space Space).comp graph.subtypeL

def slope : graph →L[ℝ] Space :=
  (WithLp.sndL 2 ℝ Space Space).comp graph.subtypeL

def bilinear (hV : Bounded V) : graph →L[ℝ] graph →L[ℝ] ℝ :=
  (1/2:ℝ) • (innerSL ℝ (E := Space)).bilinearComp slope slope +
    (innerSL ℝ (E := Space)).bilinearComp ((potential hV).comp value) value

lemma form_eq (hV : Bounded V) (p q : graph) :
    bilinear hV p q = 1/2 * inner ℝ (slope p) (slope q) +
      inner ℝ (potential hV (value p)) (value q) := rfl

lemma form_symmetric (hV : Bounded V) (p q : graph) :
    bilinear hV p q = bilinear hV q p := by
  rw [form_eq,form_eq,real_inner_comm (slope p),
    scalar (potential_ae hV _) .rfl,scalar (potential_ae hV _) .rfl]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  ring

lemma form_domain (p : graph) : H1 (value p) (slope p) :=
  (closure_iff p.val).mp p.property

lemma pair_norm (p : graph) :
    ‖p‖^2 = ‖value p‖^2 + ‖slope p‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  exact pair_inner p.val p.val

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.bilinear
#print axioms Manuscript.Sobolev.form_eq
#print axioms Manuscript.Sobolev.form_symmetric
#print axioms Manuscript.Sobolev.form_domain
#print axioms Manuscript.Sobolev.pair_norm

