import StableHeat.Stability.Mass
import StableHeat.Existence

/-! Total mass of processes with moving initial data on the same joint probability space. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}


lemma track_close {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (X n)) (hi : ∀ n, Integrable (X n) P)
    (he : Tendsto (fun n => ∫ ω, |X n ω| ∂P) atTop (𝓝 0)) :
    Tracks P X (fun _ => 0) := by
  obtain ⟨D,hD⟩ := he.bddAbove_range
  have hh := tracks_st hm hi (C := D) (fun n => hD (mem_range_self n))
  have hv (ε) (hε : 0 < ε) : Budget (Loeb.law P) (fun w => |st X w|) ε := by
    apply hh.abs.fatou (mabs hm) (continuous_abs.measurable.comp (mst hm))
    filter_upwards [(he.mono_left finer).eventually (ge_mem_nhds hε)] with n hn
    exact ⟨ae_of_all _ fun _ => abs_nonneg _,(hi _).abs,hn⟩
  have hz : (∫ w, |st X w| ∂Loeb.law P) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_)
      (integral_nonneg fun _ => abs_nonneg _)
    simpa using (hv ε he).le
  have h := (integral_eq_zero_iff_of_nonneg_ae (hv _ one_pos).nn (hv _ one_pos).int).mp hz
  filter_upwards [hh,h] with w hw hh'
  rwa [abs_eq_zero.mp (show |st X w| = 0 from hh')] at hw

namespace Run
variable (R : Run a μ d)
include R

lemma varying {m : ℕ → State} (hm : Tendsto m atTop (𝓝 μ)) (ht : 0 ≤ t) :
    Tracks (base a) (fun n ω => mass (Cut.state a (d n) (m n) t ω)) (fun w => mass (R.X t w)) := by
  let D := fun n ω => mass (Cut.state a (d n) (m n) t ω) - mass (Cut.state a (d n) μ t ω)
  have hp : ∀ n, Measurable (D n) := fun n =>
    (Cut.mass_meas.comp (Cut.mstate _ _ _ measurable_const measurable_id')).sub
      (Cut.mass_meas.comp (Cut.mstate _ _ _ measurable_const measurable_id'))
  have hi : ∀ n, Integrable (D n) (base a) := fun n =>
    (Cut.mass_moment R.ha (R.hd n) _ ht).int.sub (Cut.mass_moment R.ha (R.hd n) _ ht).int
  have hh := track_close hp hi (Cut.mass_stability R.ha R.hd hm ht)
  simpa only [D,sub_add_cancel,zero_add] using hh.add ((R.tracks _ ht).map mass_cont)

end Run
end StableHeat.Joint
