import checks.CrossFormIdentity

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

theorem cross_equation_iff (hV : Form.Bounded V)
    (hp : ⇑(value p) =ᵐ[m] g) (hw : ⇑(slope p) =ᵐ[m] w) :
    (∀ q, bilinear hV p q = inner ℝ (l • value p) (value q)) ↔ Eigen V l g w := by
  constructor
  · intro he f v hf
    obtain ⟨q,hq,hv⟩ := value_slope hf
    rw [← cross_ae hV hq hv hp hw,form_symmetric,he q,real_inner_smul_left,real_inner_comm,
      scalar hq hp]
    rfl
  intro he q
  rw [form_symmetric,cross_ae hV (p := q) .rfl .rfl hp hw,
    he _ _ (form_domain q),real_inner_smul_left,real_inner_comm,scalar .rfl hp]
  rfl

lemma eigen_iff (hV : Form.Bounded V) :
    (x,l • x) ∈ (operator hV).graph ↔
      ∃ p : graph, value p = x ∧ Eigen V l (value p) (slope p) := by
  rw [operator_graph,relation_iff]
  refine exists_congr fun p => and_congr_right fun h => ?_
  rw [← h]
  exact cross_equation_iff hV .rfl .rfl

def pointSpectrum (K : Space →ₗ.[ℝ] Space) : Set ℝ :=
  {l | ∃ x : Space, x ≠ 0 ∧ (x,l • x) ∈ K.graph}

theorem pointSpectrum_eq (hV : Form.Bounded V) :
    pointSpectrum (operator hV) = Gap.spectrum V := by
  ext b
  constructor
  · rintro ⟨x,hx,hb⟩
    obtain ⟨p,rfl,he⟩ := (eigen_iff hV).mp hb
    exact ⟨_,_,form_domain p,(norm_ae .rfl).symm ▸ pow_pos (norm_pos_iff.mpr hx) 2,he⟩
  rintro ⟨g,w,hg,hp,he⟩
  obtain ⟨p,hg',hw⟩ := value_slope hg
  refine ⟨value p,?_,?_⟩
  · rw [← norm_ae hg'] at hp
    exact fun h => by simp [h] at hp
  rw [operator_graph,relation_iff]
  exact ⟨p,rfl,(cross_equation_iff hV hg' hw).mpr he⟩

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.cross_equation_iff
#print axioms Manuscript.Sobolev.eigen_iff
#print axioms Manuscript.Sobolev.pointSpectrum_eq

