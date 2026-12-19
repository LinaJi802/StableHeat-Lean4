import checks.ChangingPairLaw
import checks.TrackTimeline

noncomputable section
namespace StableHeat.Cut.WindowLimit
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Joint (spanTime strip panel Lone pack push)
open Manuscript.Mesh (Timeline time_distance timePack timePack_coe timePack_meas)
open scoped Manuscript.Mesh Joint
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {u v : Timeline 1} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {Z : Ω → Timeline 1}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State}
local notation "p₀" => StableHeat.p


set_option synthInstance.maxSize 1024

def projectPair (z : Joint.MovingSample) : Timeline 1 :=
  project (z.1 1) - project (z.2.1 1)

lemma projectPair_cont : Continuous projectPair :=
  ((project_cont 1).comp ((continuous_apply 1).comp continuous_fst)).sub
    ((project_cont 1).comp ((continuous_apply 1).comp continuous_snd.fst))

lemma start_projection (a d μ ν) :
    (Joint.movingLaw a d μ ν).map projectPair =
      pathLaw a d μ ν := by
  apply Subtype.ext
  exact Measure.map_map projectPair_cont.measurable
    (Joint.pairSample_meas (Cut.predictable a d μ) (Cut.predictable a d ν) Counting.cloud_meas)

lemma end_projection (R : Joint.Run a μ D₀) (S : Joint.Run a ν D₀) :
    (Joint.endLaw R S).map projectPair = limitLaw R S := by
  apply Subtype.ext
  exact Measure.map_map projectPair_cont.measurable
    (Joint.pairSample_meas R.field_pred S.field_pred
      (Counting.cloud_meas.comp (Joint.preserves a).measurable))

theorem moving_path (R : Joint.Run a μ D₀) (S : Joint.Run a ν D₀)
    (hm : Tendsto μ₀ atTop (𝓝 μ)) (hn : Tendsto ν₀ atTop (𝓝 ν)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => Joint.movingLaw a (D₀ (φ n)) (μ₀ (φ n)) (ν₀ (φ n)))
        atTop (𝓝 (Joint.endLaw R S)) ∧
      Tendsto (fun n => pathLaw a (D₀ (φ n)) (μ₀ (φ n)) (ν₀ (φ n)))
        atTop (𝓝 (limitLaw R S)) := by
  obtain ⟨φ,hφ,h⟩ := Joint.changing_subseq R S hm hn
  refine ⟨φ,hφ,h,?_⟩
  simpa only [start_projection,end_projection] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h projectPair_cont

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.projectPair_cont
#print axioms StableHeat.Cut.WindowLimit.start_projection
#print axioms StableHeat.Cut.WindowLimit.end_projection
#print axioms StableHeat.Cut.WindowLimit.moving_path

