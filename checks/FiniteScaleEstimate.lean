import checks.EndpointGap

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

theorem finite_scale_estimate (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hinc : HasIncrements P a X Y u v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (ht : τ ≤ T) (hl : 1 ≤ Lambda a)
    (hb : b ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∀ L ≥ (1:ℝ), ∃ R : ℝ → ℝ, Tendsto R (𝓝[>] 0) (𝓝 0) ∧
      ∀ H ∈ Ioc (0:ℝ) b,
        distance T P X Y T b ≤ shortTime a T μ τ + H^γ a * (∫ x, ‖SPDE.ψ x‖)
          + C * H^(Lambda a-1) * L^(1+Qr a-a) + R H := by
  obtain ⟨C,hC,hc⟩ := gap_average hx hy hinc ha hτ ht hl hb
  have hd := drain_pos ha
  have hf := dampingFloor_pos a
  have hu := unitCap_pos T
  refine ⟨unitCap T*C/drain a/dampingFloor a,by positivity,fun L hL => ?_⟩
  obtain ⟨R,hR,he⟩ := exact_residual hx hy ha hτ hl T C hL
  refine ⟨fun H => R H/dampingFloor a,?_,fun H hH => ?_⟩
  · simpa only [zero_div] using hR.div_const (dampingFloor a)
  have hw := hc hL H hH
  rw [he H ⟨hH.1,hH.2.trans hb.2⟩,fixedGap,edgeCost] at hw
  rw [sub_le_iff_le_add,sub_le_iff_le_add] at hw
  exact hw.trans_eq (by ring)

lemma edgeCost_zero (ha : a ∈ Ioo (1:ℝ) 2) :
    Tendsto (edgeCost a) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun H : ℝ => H^γ a) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (gamma_pos ha)
  have h := hi.mul_const (∫ x, ‖SPDE.ψ x‖)
  rw [zero_mul] at h
  exact h

lemma tailPower_zero (ha : a ∈ Ioo (1:ℝ) 2) :
    Tendsto (fun L : ℝ => L^(1+Qr a-a)) atTop (𝓝 0) := by
  simpa only [neg_neg,tailExp] using tendsto_rpow_neg_atTop (neg_pos.mpr (tail_neg ha))

end Details

end Manuscript

#print axioms Manuscript.Details.finite_scale_estimate
#print axioms Manuscript.Details.edgeCost_zero
#print axioms Manuscript.Details.tailPower_zero

