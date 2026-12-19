import checks.PhysicalDerivative
import checks.HeatFlux

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.SPDE Jump Physical
variable {a h x y τ T s ξ B C H L b k ε t r z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  (q : Jump.Tune)

lemma priced_order (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : s ∈ Icc (0:ℝ) T) (hh : h ∈ Ioo (0:ℝ) 1)
    (hu : ∀ᵐ w ∂P, Represents (X s w) (u s w))
    (hv : ∀ᵐ w ∂P, Represents (Y s w) (v s w)) :
    priced q T P a u v s h =
      ∫ w, (∫ x, Remainders.timeWeight T (s+h) x *
        Remainders.compensator a q.δ q.L h x (u s w) (v s w)) ∂P := by
  let F := fun z : Ω × ℝ => ratio T (s+h) z.2 * q.J a h z.2 (u s z.1) (v s z.1)
  have hm : Measurable F :=
    (mratio T measurable_const measurable_snd).mul
      (q.mJ a measurable_const measurable_snd
        (Geometric.mdensity hx.predictable measurable_const measurable_fst)
        (Geometric.mdensity hy.predictable measurable_const measurable_fst))
  have hi : Integrable F (P.prod spatialWeight) := by
    have hd := chargeCap_budget q hx hy hs.1 (half_pos hh.1)
    refine (hd.int.mul_prod (integrable_const (unitCap T))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
      Measure.quasiMeasurePreserving_fst.ae hv] with z hw hw'
    unfold F
    rw [Real.norm_eq_abs,abs_mul,mul_comm]
    have ht := (J_control q ha hh.1 hw.slice hw'.slice z.2).bound h
      (show h ∈ Icc (h/2) 1 from ⟨(half_lt_self hh.1).le,hh.2.le⟩)
    rw [hw.total,hw'.total] at ht
    exact mul_le_mul ht ((ratio_control hs hh.1 z.2).bound _ ⟨(half_lt_self hh.1).le,hh.2.le⟩)
      (abs_nonneg _) ((abs_nonneg _).trans ht)
  have he := (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
  refine Eq.trans ?_ (he.trans ?_)
  · simp only [priced,Physical.rate,F,integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hu,hv] with w hw hw'
  rw [Remainders.weighted_integral]
  simp only [F,Remainders.compensator_eq q ha hh.1 hw.slice hw'.slice]

end Details

end Manuscript

#print axioms Manuscript.Details.priced_order

