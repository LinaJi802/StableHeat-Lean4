import checks.RegularizedDistance
import Mathlib.MeasureTheory.Function.ContinuousMapDense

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
open Heat
variable {φ' ψ : ℝ → ℝ} {A : Set Ω}

theorem one_smooth_approximation (ν : Measure ℝ) [IsFiniteMeasure ν] (hφ : Data φ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ ψ : ℝ → ℝ, Test ψ ∧ Data ψ ∧ (∫ x, |φ x - ψ x| ∂ν) < ε := by
  obtain ⟨g,hp,hle,hc,_⟩ :=
    (bb_integrable ν hφ.toBB).exists_hasCompactSupport_integral_sub_le (half_pos he)
  have hg := compact_bb hc hp
  have hd := (distance_abs ν hφ hg).trans_lt (hle.trans_lt (half_lt_self he))
  have hl := regularized_distance ν hφ.toBB hg.norm hc.abs
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hd)).exists
  have ht := regularize_test hg.norm n
  exact ⟨_,ht,⟨compact_bb ht.1.continuous ht.2,regularize_nn (fun _ => abs_nonneg _) n⟩,hn⟩

theorem smooth_approximation (μ : SPDE.State) (t : ℝ) (hφ : Data φ) :
    ∃ w : ℕ → ℝ → ℝ, (∀ n, Test (w n)) ∧ (∀ n, Data (w n)) ∧
      Tendsto (fun n => ∫ x, |φ x - w n x| ∂evolved μ t) atTop (𝓝 0) := by
  choose w hw hg hb using fun n : ℕ =>
    one_smooth_approximation (evolved μ t) hφ (show (0:ℝ) < 1 / (n+1:ℝ) by positivity)
  exact ⟨w,hw,hg,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => integral_nonneg (fun _ => abs_nonneg _))
    (fun n => (hb n).le)⟩

end Details

end Manuscript

#print axioms Manuscript.Details.one_smooth_approximation
#print axioms Manuscript.Details.smooth_approximation

