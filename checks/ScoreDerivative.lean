import checks.RewardSlope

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

def scoreCapAt (T h : ℝ) (μ : State) :=
  unitCap T*(Form.Z/√(h/2)*(2*mass μ)) + unitCap T*(2*speed (h/2)*(2*mass μ))
def scoreCap (T h : ℝ) (μ : State) := ∫ _x, scoreCapAt T h μ ∂spatialWeight

theorem score_derivative (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hs : s ∈ Icc (0:ℝ) T) (hh : h ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (h/2) 1) :
    DCap (score q T P X Y s) t (scoreCap T h μ) := by
  let F := fun (r x : ℝ) => ratio T (s+r) x * reward q P X Y s r x
  have hp := half_pos hh.1
  have hm (r) : Measurable (F r) :=
    (mratio T measurable_const measurable_id').mul
      (mreward q hx hy hs.1 measurable_const measurable_id')
  have hi : Integrable (F t) spatialWeight := (score_budget q T hx hy hs.1 (hp.trans ht.1)).int
  have hd (x : ℝ) (r : ℝ) (hr : r ∈ Ioo (h/2) 1) :
      DCap (fun y => F y x) r (scoreCapAt T h μ) :=
    (ratio_slope hs ⟨hp.trans hr.1,hr.2⟩ x).product
      (reward_slope q hx hy hs.1 hp hr.1 x)
      ((ratio_control hs hh.1 x).bound r (Ioo_subset_Icc_self hr))
      ((reward_control q hx hy hs.1 hh x).bound r (Ioo_subset_Icc_self hr))
  exact (integrate_derivative (Ioo_mem_nhds ht.1 ht.2)
    (fun r _ => (hm r).aestronglyMeasurable) hi (integrable_const _) (ae_of_all _ hd)).2.2

theorem score_integral_deriv (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hτ : 0 ≤ τ) (hs : s ≤ T) (hh : h ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun r => deriv (score q T P X Y r) h) (Ioc τ s) ∧
    HasDerivAt (fun z => ∫ r in Ioc τ s, score q T P X Y r z)
      (∫ r in Ioc τ s, deriv (score q T P X Y r) h) h := by
  let F := fun z r => score q T P X Y r z
  have hi (z) (hz : z ∈ Ioo (0:ℝ) 1) : IntegrableOn (F z) (Ioc τ s) :=
    (score_time q hx hy hτ ⟨hz.1,hz.2.le⟩ T).mono_set (Ioc_subset_Ioc_right hs)
  have hd : ∀ᵐ r ∂volume.restrict (Ioc τ s), ∀ t ∈ Ioo (h/2) 1,
      DCap (score q T P X Y r) t (scoreCap T h μ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr t ht
    exact score_derivative q hx hy ⟨hτ.trans hr.1.le,hr.2.trans hs⟩ hh ht
  have hu := integrate_derivative (F := F) (Ioo_mem_nhds (half_lt_self hh.1) hh.2)
    (fun z hz => (hi z ⟨(half_pos hh.1).trans hz.1,hz.2⟩).aestronglyMeasurable)
    (hi h hh) (integrable_const (scoreCap T h μ)) hd
  exact ⟨hu.1,hu.2.1⟩

end Details

end Manuscript

#print axioms Manuscript.Details.score_derivative
#print axioms Manuscript.Details.score_integral_deriv

