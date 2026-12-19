import checks.OperatorConjugation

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

def speed (p : graph) := flatDerivative (value p) (slope p)

lemma realization (p : graph) :
    ∃ r : ℝ → ℝ, LocalAC r ∧ (∀ᵐ t, HasDerivAt r (speed p t) t) ∧
      ⇑(U (value p)) =ᵐ[volume] r := by
  have h := gauge_domain (form_domain p)
  obtain ⟨r,hr,hd,he⟩ := representative (h.base.locallyIntegrable (by norm_num))
    (h.deriv.locallyIntegrable (by norm_num)) h.weak
  exact ⟨r,hr,hd,(U_ae _).trans he⟩

def sample (p : graph) := (realization p).choose

lemma sample_ac (p : graph) : LocalAC (sample p) := (realization p).choose_spec.1
lemma sample_cont (p : graph) : Continuous (sample p) := (sample_ac p).continuous
lemma sample_deriv (p : graph) : ∀ᵐ t, HasDerivAt (sample p) (speed p t) t :=
  (realization p).choose_spec.2.1
lemma sample_ae (p : graph) : ⇑(U (value p)) =ᵐ[volume] sample p :=
  (realization p).choose_spec.2.2

lemma sample_add (p q : graph) : sample (p+q) = sample p + sample q := by
  refine Measure.eq_of_ae_eq ((sample_ae _).symm.trans ?_) (sample_cont _)
    ((sample_cont p).add (sample_cont q))
  rw [map_add,map_add]
  exact (Lp.coeFn_add _ _).trans ((sample_ae p).add (sample_ae q))

lemma sample_smul (c : ℝ) (p : graph) : sample (c • p) = c • sample p := by
  refine Measure.eq_of_ae_eq ((sample_ae _).symm.trans ?_) (sample_cont _)
    (continuous_const.smul (sample_cont p))
  rw [map_smul,map_smul]
  exact (Lp.coeFn_smul c _).trans ((sample_ae p).const_smul c)

def traceAt (t : ℝ) : graph →ₗ[ℝ] ℝ where
  toFun p := sample p t
  map_add' p q := congrFun (sample_add p q) t
  map_smul' c p := congrFun (sample_smul c p) t

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.realization
#print axioms Manuscript.Sobolev.sample_cont
#print axioms Manuscript.Sobolev.sample_deriv
#print axioms Manuscript.Sobolev.sample_add
#print axioms Manuscript.Sobolev.sample_smul
#print axioms Manuscript.Sobolev.traceAt

