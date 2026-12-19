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

lemma limit_ae (R : Joint.Run a μ D₀) (S : Joint.Run a ν D₀) :
    ∀ᵐ w ∂Joint.Q a, ⇑(diffTotal R.field S.field w) =ᵐ[spanTime 1]
      fun t => capital R.state S.state t w := by
  filter_upwards [limit_total (R.solution.segment 1) (R.field_int 1),
    limit_total (S.solution.segment 1) (S.field_int 1)] with w hu hv
  exact (Lp.coeFn_sub _ _).trans (hu.sub hv)

theorem path_subseq (R : Joint.Run a μ D₀) (S : Joint.Run a ν D₀)
    (hm : Tendsto μ₀ atTop (𝓝 μ)) (hn : Tendsto ν₀ atTop (𝓝 ν)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => pathLaw a (D₀ (φ n)) (μ₀ (φ n)) (ν₀ (φ n)))
        atTop (𝓝 (limitLaw R S)) :=
  ((path_tendsto R S hm hn).mapClusterPt.mono Loeb.finer).tendsto_subseq

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.limit_ae
#print axioms StableHeat.Cut.WindowLimit.path_subseq

