import checks.LayerBound
import checks.StrictAverage
import checks.TonelliBound
import StableHeat.Low.Limit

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

theorem choose_H (ha : a ∈ Ioo (1:ℝ) 2) (hL : 1 ≤ L) :
    ∀ᶠ H : ℝ in 𝓝[>] 0, H ∈ Ioo (0:ℝ) 1 ∧ (atH a hL H).δ = H^γ a ∧
      (atH a hL H).B = L*H^γ a ∧ (atH a hL H).B ≤ 1 ∧
      ∀ h ∈ Ioc (0:ℝ) H, h^γ a ≤ (atH a hL H).δ := by
  have he : Tendsto (fun r : ℝ => L*r^γ a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_const_nhds (x := L)).mul
      ((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (gamma_pos ha))
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),
    he.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr h'
  have hx : (atH a hL r).B = L*r^γ a := by rw [Tune.B,atH_δ _ _ hr.1,atH_L]
  exact ⟨hr,atH_δ _ _ hr.1,hx,hx.trans_le (le_of_lt h'),fun _ hh => atH_unit ha hL hh⟩

lemma comparable_rate (ha : a ∈ Ioo (1:ℝ) 2) :
    (1-a)/2 + (2-a)*γ a = Lambda a-1-Rr a := by
  refine Eq.trans ?_ (scaling_identities (l := Lambda a) ha).2.2.1
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.choose_H
#print axioms Manuscript.Details.comparable_rate
