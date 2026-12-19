import checks.SmoothedSlope

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}

theorem slope_L1 (ht : 0 < t) (μ : State) :
    Integrable (fun x => deriv (fun r => M r x μ) t) ∧
    (∫ x, ‖deriv (fun r => M r x μ) t‖) ≤ 4/t * mass μ := by
  obtain ⟨hs,he⟩ := Physical.state_slice (by positivity : 0 < 2*t) μ
  have hm (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) :
      AEStronglyMeasurable (fun x => M r x μ) volume :=
    (Physical.state_slice hr μ).1.meas.aestronglyMeasurable
  have hd := derivative_meas (Ioi_mem_nhds ht) hm (ae_of_all _ fun x =>
    (M_slope ht x μ).2.differentiableAt)
  have hu := hs.int.const_mul (4/t)
  have hi := hu.mono' hd (ae_of_all _ fun x => M_slope_le ht x μ)
  refine ⟨hi, (integral_mono hi.norm hu (fun x => M_slope_le ht x μ)).trans_eq ?_⟩
  rw [integral_const_mul,← he]
  rfl

lemma slope_compact (ha : 0 < a) (hab : a ≤ b) (μ : State) :
    ∃ G : ℝ → ℝ, Integrable G ∧
      ∀ t ∈ Icc a b, ∀ x, ‖deriv (fun r => M r x μ) t‖ ≤ G x := by
  have hp : 0 < 2*b := by linarith
  refine ⟨fun x => 4/a*(√(2*b)/√(2*a)*M (2*b) x μ),
    (((Physical.state_slice hp μ).1.int.const_mul _).const_mul _),?_⟩
  intro t ht x
  dsimp only
  rw [(M_slope (ha.trans_le ht.1) x μ).2.deriv,M,SPDE.eval,
    ← integral_const_mul, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((heatTest_data hp x).integrable.const_mul _).const_mul _)
    (ae_of_all _ fun y => ?_)
  have hh := (compact_gaussian ha hab x).2 t ht y
  rw [(kernel_slope (ha.trans_le ht.1) _).deriv] at hh
  exact hh

end Details

end Manuscript

#print axioms Manuscript.Details.slope_L1
#print axioms Manuscript.Details.slope_compact

