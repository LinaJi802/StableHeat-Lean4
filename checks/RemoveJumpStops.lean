import checks.IntegrableRegularPeak

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
variable {n k : ℕ}


lemma held_dominated (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : State)
    (hτ : ∀ w, ↑(0:ℝ) ≤ τ w) (ht : 0 ≤ t) :
    ∀ᵐ w ∂base a, ‖held a d μ τ t w‖ ≤ peak (swings (state a d μ) μ) t w + mass μ := by
  filter_upwards [raw_swing_cadlag ha hd μ] with w hw
  have hr : (capAt τ t w).untopD 0 ∈ Icc (0:ℝ) t :=
    ⟨untop_nonneg (capAt_nn hτ ht w), (coe_time_le (capAt_le τ t w)).2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ held a d μ τ t w from mass_nn _)]
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans
    (Mesh.peak_at (I := swings (state a d μ) μ) hw hr))

lemma remove_jump_stops (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : State)
    (ht : 0 ≤ t) (A : Set World) :
    Tendsto (fun n => ∫ w in A, held a d μ (liveStop a d μ n) t w ∂base a) atTop
      (𝓝 (∫ w in A, mass (state a d μ t w) ∂base a)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun w => peak (swings (state a d μ) μ) t w + mass μ)
    (fun n => ((held_adapted (liveStop_stopping a d μ n) d μ t).mono
      ((flow a).le t) le_rfl).aestronglyMeasurable)
    ((raw_peak_integrable ha hd μ ht).add (integrable_const _)).integrableOn
    (fun n => ae_restrict_of_ae (held_dominated ha hd μ (liveStop_nn a d μ n) ht))
    (ae_restrict_of_ae ?_)
  filter_upwards [jumps_leave ha hd μ ht] with w hw
  exact tendsto_const_nhds.congr' (hw.mono fun _ h => (held_before h.le a d μ).symm)

end Details

end Manuscript

#print axioms Manuscript.Details.held_dominated
#print axioms Manuscript.Details.remove_jump_stops

