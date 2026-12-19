import checks.SchrodingerGraph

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

theorem conjugate (hV : Form.Bounded V) (x y : Space) :
    (x,y) ∈ (operator hV).graph ↔ Schrodinger V (U x) (U y) := by
  rw [operator_graph,relation_iff]
  constructor
  · rintro ⟨p,rfl,he⟩
    refine ⟨_,_,U_ae (value p),gauge_domain (form_domain p),?_⟩
    intro g w hw
    have h := ungauge_domain hw
    obtain ⟨q,hq,hv⟩ := value_slope h
    have hc := (change_form hV (form_domain p) h).2
    rw [lifted_inverse,gauge_ungauge] at hc
    have heq := gauge_ae hq
    rw [gauge_ungauge] at heq
    rw [hc,← cross_ae hV (p := p) .rfl .rfl hq hv,he,coordinate_inner y heq]
  rintro ⟨f,v,hx,hf,he⟩
  have h := ungauge_domain hf
  obtain ⟨p,hp,hv⟩ := value_slope h
  have hz : value p = x := Lp.ext (hp.trans (coordinates_ae hx).symm)
  refine ⟨p,hz,fun q => ?_⟩
  have hc := (change_form hV h (form_domain q)).2
  rw [lifted_inverse,gauge_ungauge] at hc
  rw [cross_ae hV hp hv (q := q) .rfl .rfl,← hc,
    he _ _ (gauge_domain (form_domain q)),coordinate_inner y (U_ae _)]

theorem K_conjugate {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (x y : Space) :
    (x,y) ∈ (K ha).graph ↔ Schrodinger (StableHeat.W a) (U x) (U y) :=
  conjugate (potential_bound ha) x y

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.conjugate
#print axioms Manuscript.Sobolev.K_conjugate

