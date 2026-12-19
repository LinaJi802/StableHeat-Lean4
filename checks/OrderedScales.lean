import checks.FiniteScaleEstimate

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
open Bands Jump.Tune
variable {D G : ℝ}

def scaleFamily (a b C D G : ℝ) :=
  ∀ L ≥ (1:ℝ), ∃ R : ℝ → ℝ, Tendsto R (𝓝[>] 0) (𝓝 0) ∧
    ∀ H ∈ Ioc (0:ℝ) b,
      D ≤ G + edgeCost a H + C * H^(Lambda a-1) * L^(1+Qr a-a) + R H

theorem strict_limit (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b)
    (hl : 1 < Lambda a) (hf : scaleFamily a b C D G) (hL : 1 ≤ L) :
    D ≤ G := by
  obtain ⟨R,hR,hu⟩ := hf L hL
  have he : Tendsto (fun H : ℝ => H^(Lambda a-1)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (sub_pos.mpr hl)
  have hi := (((tendsto_const_nhds (x := G)).add (edgeCost_zero ha)).add
    ((he.const_mul C).mul_const (L^(1+Qr a-a)))).add hR
  simp only [mul_zero,zero_mul,add_zero] at hi
  exact ge_of_tendsto hi ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hb)).mono hu)

theorem equality_limit (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b)
    (hl : 1 = Lambda a) (hf : scaleFamily a b C D G) (hL : 1 ≤ L) :
    D ≤ G + C * L^(1+Qr a-a) := by
  obtain ⟨R,hR,hu⟩ := hf L hL
  have hi := (((tendsto_const_nhds (x := G)).add (edgeCost_zero ha)).add_const
    (C * L^(1+Qr a-a))).add hR
  simp only [add_zero] at hi
  simp only [← hl,sub_self,rpow_zero,mul_one] at hu
  exact ge_of_tendsto hi ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hb)).mono hu)

theorem ordered_scales (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b)
    (hl : 1 ≤ Lambda a) (hf : scaleFamily a b C D G) : D ≤ G := by
  rcases hl.eq_or_lt with he|ht
  · have hi := ((tailPower_zero ha).const_mul C).const_add G
    rw [mul_zero,add_zero] at hi
    exact ge_of_tendsto hi ((eventually_ge_atTop 1).mono fun _ hL =>
      equality_limit ha hb he hf hL)
  · exact strict_limit ha hb ht hf (le_refl 1)

end Details

end Manuscript

#print axioms Manuscript.Details.strict_limit
#print axioms Manuscript.Details.equality_limit
#print axioms Manuscript.Details.ordered_scales

