import checks.AtomScaleSum
import checks.TimeDistance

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

def project (X : Lone T) := Manuscript.Mesh.pair (fun _ => 1) X

lemma project_cont (T) : Continuous (project (T := T)) :=
  Manuscript.Mesh.pair_cont T measurable_const (c := 1) (fun _ => by norm_num)

lemma project_ae {f' : ℝ × ℝ → ℝ} (hu : Integrable f' (strip T)) :
    ⇑(project (pack T f')) =ᵐ[spanTime T] fun t => ∫ x, f' (t,x) := by
  have he := Manuscript.Mesh.pair_ae (pack T f') (φ := fun _ => (1:ℝ)) measurable_const
    (c := 1) (fun _ => by norm_num)
  filter_upwards [he,Measure.ae_ae_of_ae_prod (Joint.pack_coe hu)] with t ht hv
  refine ht.trans (integral_congr_ae ?_)
  filter_upwards [hv] with x hx
  exact (mul_one _).trans hx

def totalPath (T : ℝ) (U : Density Ω) (w : Ω) := project (pack T (panel U w))

lemma totalPath_meas (hu : Predictable ℱ U) (T) : Measurable (totalPath T U) :=
  (project_cont T).measurable.comp (Joint.pack_meas T (Joint.mpanel hu))

omit mΩ in
lemma totalPath_eq {w : Ω} (hu : Integrable (panel U w) (strip T)) :
    ⇑(totalPath T U w) =ᵐ[spanTime T] fun t => total (U t w) :=
  project_ae hu

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.project_cont
#print axioms StableHeat.Cut.WindowLimit.project_ae
#print axioms StableHeat.Cut.WindowLimit.totalPath_meas
#print axioms StableHeat.Cut.WindowLimit.totalPath_eq

