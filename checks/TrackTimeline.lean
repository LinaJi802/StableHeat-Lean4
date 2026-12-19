import checks.VaryingPath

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

lemma track_one (R : Joint.Run a μ D₀) (hm : Tendsto μ₀ atTop (𝓝 μ)) :
    Loeb.Tracks (base a) (fun n => cutTotal a (D₀ n) (μ₀ n)) (totalPath 1 R.u) := by
  have ht := (Joint.tracks_pack (R.strong 1)).map (project_cont 1)
  let F : ℕ → World → ℝ := fun n w =>
    dist (cutTotal a (D₀ n) (μ₀ n) w) (cutTotal a (D₀ n) μ w)
  have he : Loeb.Tracks (base a) F (fun _ => 0) := by
    refine Joint.track_close (fun n => (cutTotal_meas ..).dist (cutTotal_meas ..))
      (fun n => dist_integrable R.ha (R.hd n) _ _) ?_
    simpa only [F,abs_of_nonneg dist_nonneg] using mass_path_stability R.ha R.hd hm
  filter_upwards [ht,he] with w hw hh
  rw [tendsto_iff_dist_tendsto_zero] at hw ⊢
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_triangle _ (cutTotal a (D₀ n) μ (w.get n)) _)
  exact zero_add (0:ℝ) ▸ hh.add hw

theorem track_both (R : Joint.Run a μ D₀) (S : Joint.Run a ν D₀)
    (hm : Tendsto μ₀ atTop (𝓝 μ)) (hn : Tendsto ν₀ atTop (𝓝 ν)) :
    Loeb.Tracks (base a) (fun n => cutMass a (D₀ n) (μ₀ n) (ν₀ n)) (diffTotal R.u S.u) := by
  filter_upwards [track_one R hm,track_one S hn] with w hw hv
  exact hw.sub hv

def pathLaw (a d μ ν) := push (base a) (cutMass a d μ ν) (cutMass_meas ..)

def limitLaw (R : Joint.Run a μ D₀) (S : Joint.Run a ν D₀) :=
  push (Joint.Q a) (diffTotal R.field S.field) (diffTotal_meas R.field_pred S.field_pred)

theorem path_tendsto (R : Joint.Run a μ D₀) (S : Joint.Run a ν D₀)
    (hm : Tendsto μ₀ atTop (𝓝 μ)) (hn : Tendsto ν₀ atTop (𝓝 ν)) :
    Tendsto (fun n => pathLaw a (D₀ n) (μ₀ n) (ν₀ n)) Loeb.L (𝓝 (limitLaw R S)) := by
  have hr : limitLaw R S =
      push (Joint.dist a) (diffTotal R.u S.u) (diffTotal_meas R.pred_u S.pred_u) := by
    apply Subtype.ext
    have hp := Poisson.completion_preserves (Joint.dist a)
    have hf := diffTotal_meas R.pred_u S.pred_u
    exact (Measure.map_map hf hp.measurable).symm.trans (congrArg (Measure.map _) hp.map_eq)
  rw [hr]
  exact Joint.tracks_law _ _ (track_both R S hm hn)

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.track_one
#print axioms StableHeat.Cut.WindowLimit.track_both
#print axioms StableHeat.Cut.WindowLimit.path_tendsto

