import checks.TwoPairings
import checks.DensityBands
import checks.ComparisonCosts

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}
open Both Geometric
variable {k B H₀ ε ξ δ : ℝ}

def truncatedProfileCost (a d k h : ℝ) (u v : SPDE.Density Ω) (w : Site Ω) :=
  profileCost a d k (profile a h u w) (profile a h v w)

theorem cost_average (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)
    (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hk : 1 ≤ k) (hd : 0 < d) :
    ∃ C > 0, ∀ h > 0, Budget (zone θ P τ T) (truncatedProfileCost a d k h u v) (C*h^Rr a) := by
  obtain ⟨B,hB,hb⟩ := low_zone_direct θ T hx hy ha hτ hd
  obtain ⟨L,hL,hl⟩ := neighbor_zone_direct θ T hx hy ha hτ (by norm_num : (0:ℝ) < 2)
  obtain ⟨C,hC,hc⟩ := F_upper_direct ha
  have kp := zero_lt_one.trans_le hk
  refine ⟨B*k^(d+Qr a)+C*(L*k^(1+Qr a)),by positivity,fun h hh => ?_⟩
  have hp := rpow_pos_of_pos hh (γ a)
  have he := le_mul_of_one_le_left hp.le hk
  have h₁ := (hb h hh _ he).scale (rpow_nonneg hp.le (-d))
  have h₂ := ((hl h hh _ he).scale (inv_pos.mpr hp).le).scale hC.le
  refine ((h₁.add h₂).bigger ?_).mono ?_ ?_ ?_
  · rw [Both.normalize kp hp,← rpow_neg_one,Both.normalize kp hp 1,unit_power ha hh]
    exact le_of_eq (by ring)
  · exact cost_measurable ha d k
      (mprofile a hx.predictable measurable_const measurable_id)
      (mprofile a hy.predictable measurable_const measurable_id)
  · filter_upwards [site_slices θ hx hτ.le T,site_slices θ hy hτ.le T] with w hf hg
    exact cost_nonneg ha d k (rescaled_slice a hh w.1 hf.slice) (rescaled_slice a hh w.1 hg.slice)
  filter_upwards [site_slices θ hx hτ.le T,site_slices θ hy hτ.le T] with w hf hg
  exact scaled_cost ha hd hh w.1 k hf.slice hg.slice hc

theorem cost_weighted (T : ℝ) (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hk : 1 ≤ k) (hd : 0 < d) :
    ∃ C > 0, ∀ h > 0, Integrable (truncatedProfileCost a d k h u v) (zone spatialWeight P τ T) ∧
      (∫ w, truncatedProfileCost a d k h u v w ∂zone spatialWeight P τ T) ≤ C*h^Rr a := by
  obtain ⟨C,hC,hc⟩ := cost_average spatialWeight T hx hy ha hτ hk hd
  exact ⟨C,hC,fun h hh => ⟨(hc h hh).int,(hc h hh).le⟩⟩

end Details

end Manuscript

#print axioms Manuscript.Details.cost_average
#print axioms Manuscript.Details.cost_weighted
