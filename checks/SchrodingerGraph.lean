import checks.OscillatorRewriting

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

lemma gauge_ae {x : Space} (hx : ⇑x =ᵐ[m] f) : ⇑(U x) =ᵐ[volume] gauge f := by
  refine (U_ae x).trans ?_
  filter_upwards [vol_event hx] with t ht
  rw [gauge,gauge,ht]

lemma coordinates_ae {x : Space} (hx : ⇑(U x) =ᵐ[volume] f) : ⇑x =ᵐ[m] ungauge f := by
  apply gauss_event
  filter_upwards [hx,U_ae x] with t ht h
  rw [ungauge,← ht,h,gauge,inv_mul_cancel_left₀ (root_pos t).ne']

lemma coordinate_inner (y : Space) (hx : ⇑(U x) =ᵐ[volume] f) :
    inner ℝ y x = ∫ t, U y t * f t :=
  (U.inner_map_map y x).symm.trans (flat_scalar .rfl hx)

lemma lifted_inverse (g w : ℝ → ℝ) :
    flatDerivative (ungauge g) (liftedDerivative g w) = w := by
  ext t
  unfold flatDerivative liftedDerivative gauge ungauge
  have h := (root_pos t).ne'
  field_simp
  ring

/-- Unweighted realization of -u''/2 + (x²/8 - 1/4 + V)u. The domain
is specified by the Lebesgue quadratic form, independently of U and K. -/
def Schrodinger (V : ℝ → ℝ) (x y : Flat) : Prop :=
  ∃ f v, ⇑x =ᵐ[volume] f ∧ Oscillator f v ∧
    ∀ g w, Oscillator g w →
      (∫ t, oscillatorForm V f v g w t) = ∫ t, y t * g t

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.gauge_ae
#print axioms Manuscript.Sobolev.coordinates_ae
#print axioms Manuscript.Sobolev.coordinate_inner
#print axioms Manuscript.Sobolev.lifted_inverse
#print axioms Manuscript.Sobolev.Schrodinger

