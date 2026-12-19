import checks.TimeProjection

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

def cutTotal (a d : ℝ) (μ : State) := totalPath 1 (density a d μ)
def cutMass (a d : ℝ) (μ ν : State) (ω : World) :=
  cutTotal a d μ ω - cutTotal a d ν ω

lemma cutTotal_meas (a d μ) : Measurable (cutTotal a d μ) :=
  totalPath_meas (predictable ..) _

lemma cutMass_meas (a d μ ν) : Measurable (cutMass a d μ ν) :=
  (cutTotal_meas ..).sub (cutTotal_meas ..)

lemma cutTotal_ae (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) :
    ∀ᵐ ω ∂base a, ⇑(cutTotal a d μ ω) =ᵐ[spanTime 1] fun t => mass (state a d μ t ω) := by
  have hr := Joint.regularized ha hd μ
  filter_upwards [hr.finite 1,Joint.observed_slices hr.predictable (density_nn a d μ)
    hr.represents 1] with ω hw he
  exact (totalPath_eq hw).trans (he.mono fun _ h => h.total)

lemma cutMass_ae (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ν) :
    ∀ᵐ ω ∂base a, ⇑(cutMass a d μ ν ω) =ᵐ[spanTime 1] fun t => excess a d μ ν t ω := by
  filter_upwards [cutTotal_ae ha hd μ,cutTotal_ae ha hd ν] with ω hu hv
  exact (Lp.coeFn_sub _ _).trans (hu.sub hv)

def diffTotal (U V : Density Ω) (w : Ω) := totalPath 1 U w - totalPath 1 V w

lemma diffTotal_meas (hu : Predictable ℱ U) (hv : Predictable ℱ V) :
    Measurable (diffTotal U V) := (totalPath_meas hu _).sub (totalPath_meas hv _)

lemma limit_total [IsProbabilityMeasure P] {N : Poisson.Noise a P ℱ}
    (h : Segment N μ X U 1) (hi : ∀ᵐ w ∂P, Integrable (panel U w) (strip 1)) :
    ∀ᵐ w ∂P, ⇑(totalPath 1 U w) =ᵐ[spanTime 1] fun t => mass (X t w) := by
  filter_upwards [hi,Measure.ae_ae_of_ae_prod (h.slices le_rfl)] with w hw he
  exact (totalPath_eq hw).trans (he.mono fun _ h => h.total)

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.cutTotal_meas
#print axioms StableHeat.Cut.WindowLimit.cutMass_meas
#print axioms StableHeat.Cut.WindowLimit.cutTotal_ae
#print axioms StableHeat.Cut.WindowLimit.cutMass_ae
#print axioms StableHeat.Cut.WindowLimit.diffTotal_meas
#print axioms StableHeat.Cut.WindowLimit.limit_total

