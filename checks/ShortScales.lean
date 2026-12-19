import checks.ComparableCap
import checks.ComparisonScales

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C H L b k ε : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)
open Geometric Jump.Tune
variable {d : ℝ → ℝ}

lemma short_time (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)
    (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hL : 1 ≤ L) :
    ∃ C > 0, ∀ H > (0:ℝ), ∀ b ∈ Ioc (0:ℝ) 1,
    Budget (volume.restrict (Ioc 0 (b*H))) (window θ T P τ a hL u v H) (C*b^drain a*H^Lambda a) := by
  obtain ⟨C,hC,hc⟩ := R_budget_direct θ T hx hy ha hτ
  have hd := drain_pos ha
  have hL₀ := zero_lt_one.trans_le hL
  refine ⟨C*L^(1+Qr a)/drain a,by positivity,fun r hr b hb => ?_⟩
  have hp := mul_pos hb.1 hr
  have he : b*r ≤ r := mul_le_of_le_one_left hr.le hb.2
  let t := atH a hL r
  have hm : Budget (volume.restrict (Ioc 0 (b*r))) (heatPow a) ((b*r)^drain a/drain a) :=
    ⟨(ae_restrict_mem measurableSet_Ioc).mono fun _ hw => (heatPow_pos _ hw.1).le,
      heatPow_int ha hp.le,(heatPow_total ha hp.le).le⟩
  have ht := t.dp
  have hw := hm.scale (by positivity : 0 ≤ C*L^(1+Qr a)*t.δ^sourceExp a)
  refine Budget.bigger (b := C*L^(1+Qr a)*t.δ^sourceExp a*((b*r)^drain a/drain a)) ?_ ?_
  · apply hw.mono (mmeanR θ T t P τ a hx.predictable hy.predictable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx'
      exact t.meanR_nn θ T hx hy hτ.le hx'.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx'
      exact (hc t _ hx'.1 ((atH_unit ha hL ⟨hx'.1,hx'.2.trans he⟩).trans t.dB)).le
  · rw [← mul_div_assoc,mul_assoc (C*L^(1+Qr a)),atH_rate ha hL hr hb.1]
    exact le_of_eq (by ring)

theorem short_average (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)
    (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hL : 1 ≤ L) :
    ∃ C > 0, ∀ H > 0, ∀ b ∈ Ioc (0:ℝ) 1,
      (∫ h in Ioc 0 (b*H), window θ T P τ a hL u v H h)/H ≤
        C*b^((3-a)/2) * H^(Lambda a-1) := by
  obtain ⟨C,hC,hc⟩ := short_time θ T hx hy ha hτ hL
  refine ⟨C,hC,fun r hr t ht => ?_⟩
  refine (div_le_div_of_nonneg_right (hc r hr t ht).le hr.le).trans_eq ?_
  rw [show drain a = (3-a)/2 by unfold drain; ring,rpow_sub hr,rpow_one,mul_div_assoc]

end Details

end Manuscript

#print axioms Manuscript.Details.short_time
#print axioms Manuscript.Details.short_average
