import checks.ShiftedWeight
import checks.FluxByCalculus

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Remainders
open StableHeat
variable {a s τ T h x y D A b δ L r u v z : ℝ} {μ : State} {f g : ℝ → ℝ}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X Y : Path Ω} {u₀ v₀ : Density Ω}
variable (q : Jump.Tune)

lemma reverse_order {D : Site Ω → ℝ}
    (hi : Integrable D (SPDE.zone SPDE.spatialWeight P τ T)) :
    (∫ z, D z ∂SPDE.zone SPDE.spatialWeight P τ T) =
      ∫ w, (∫ s in Ioc τ T, ∫ x, D (x,s,w) ∂SPDE.spatialWeight) ∂P := by
  unfold SPDE.zone at *
  exact (integral_prod_symm _ hi).trans (integral_prod_symm _ hi.integral_prod_right)

theorem flux_eq (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : h ∈ Ioc (0:ℝ) 1)
    (hn : IsNoise a P 𝓕 N) (hx : Solution a P 𝓕 N μ X u₀)
    (hy : Solution a P 𝓕 N μ Y v₀) (T) :
    flux P τ T a q.δ q.L u₀ v₀ h =
      Physical.flux q τ T P a (extendD u₀) (extendD v₀) h := by
  have hu := (dynamics_iff hn ha).mp hx
  have hv := (dynamics_iff hn ha).mp hy
  have hi := q.weightedJ_int_calculus hu hv ha hτ hh T
  let D := fun w : Site Ω => Physical.ratio T (w.2.1+h) w.1 *
    atSite u₀ v₀ (compensator a q.δ q.L h) w
  have he : D =ᵐ[SPDE.zone SPDE.spatialWeight P τ T]
      q.weightedJ T a h (extendD u₀) (extendD v₀) := by
    filter_upwards [(both_terms q ha hτ hh.1 hn hx hy T).1] with w hw
    exact congrArg (_ * ·) hw
  refine Eq.trans ?_ ((integral_congr_ae he).trans (q.flux_integral_calculus hu hv ha hτ hh T).symm)
  rw [reverse_order (hi.congr he.symm)]
  unfold flux
  simp_rw [weighted_integral]
  rfl

end Remainders

end Manuscript

#print axioms Manuscript.Remainders.reverse_order
#print axioms Manuscript.Remainders.flux_eq

