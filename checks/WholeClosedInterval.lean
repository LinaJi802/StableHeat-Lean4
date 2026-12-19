import checks.MovingEvaluationBound
import StableHeat.WeakLp.Maximal

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}

variable {F : Poisson.Field Ω} {I J : ℝ → Ω → ℝ}

/-- Endpoints are included, even when the terminal time is irrational.
No continuity from the left is assumed there. -/
theorem integral_on_unique (hi : IntegralOn N₀ F T I) (hj : IntegralOn N₀ F T J)
    (hT : 0 ≤ T) : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, I t w = J t w := by
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : I t =ᵐ[P] J t :=
    (hi.fixed t ht).unique (hj.fixed t ht) ht.1
  have heq (q : ℚ) : ∀ᵐ w ∂P, I (trimTime T q) w = J (trimTime T q) w :=
    he _ (trim_mem hT q)
  filter_upwards [hi.cadlag,hj.cadlag,he _ ⟨hT,le_rfl⟩,ae_all_iff.mpr heq] with w hx hy hz hw
  intro t ht
  rcases ht.2.eq_or_lt with rfl|hlt
  · exact hz
  by_contra hn
  have h₀ : I (max t 0) w - J (max t 0) w ≠ 0 := by
    rw [max_eq_left ht.1]; exact sub_ne_zero.mpr hn
  have hh : ∀ᶠ r in 𝓝[>] t, I (max r 0) w - J (max r 0) w ≠ 0 :=
    ((hx.isRightContinuous t).sub (hy.isRightContinuous t)).tendsto.eventually
      (eventually_ne_nhds h₀)
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (show t < b from hb) hlt)
  have hp : 0 ≤ (q:ℝ) := ht.1.trans hq.le
  have hu := hw q
  rw [trim_eq ⟨hp,hq'.le.trans (min_le_right _ _)⟩] at hu
  apply hb' (show (q:ℝ) ∈ Ioc t b from ⟨hq,hq'.le.trans (min_le_left _ _)⟩)
  rw [max_eq_left hp]
  exact sub_eq_zero.mpr hu

end Details

end Manuscript

#print axioms Manuscript.Details.integral_on_unique

