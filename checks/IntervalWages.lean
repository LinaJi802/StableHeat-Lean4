import checks.ClockCost

noncomputable section
namespace StableHeat.Cut.ShortDip
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Growth.SourceStop (Bounded Endpoint)
open Growth.Sampling.Quadratic (Cutoff)
open ProbabilityTheory Function
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

def intervalWage (a d : ℝ) (μ ν : State) (τ : World → ℝ) (r c : ℝ) :=
  during τ (fun w => τ w+r) (wage a d μ ν 1 c)
open Poisson (toll toll_cont toll_nn)
variable (R : Room a τ r)
include R
variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
local notation "Iₜ" => changeAt a d μ ν τ

local notation "Wᶜ" => intervalWage a d μ ν τ r c
local notation "Vᵣ" => volumeMass a d μ ν τ (fun w => τ w+r)

lemma wage_known_on (d μ ν c) : Poisson.Known (flow a) (intervalWage a d μ ν τ r c) :=
  during_known R.start R.last (wage_known ..)

lemma wage_supported (d μ ν c w) (p : Mark) (hp : p.1 ∉ Ioc (0:ℝ) 1) :
    intervalWage a d μ ν τ r c w p = 0 := by
  unfold intervalWage during
  exact ite_eq_right (fun h => hp (Ioc_subset_Ioc (R.start.mem w).1 (R.finish w) h))

include H

lemma wage_aware_on (c) : Aware a (intervalWage a d μ ν τ r c) :=
  during_aware R.start R.last (aware_wage H c) (wage_known ..)

lemma volume_bound : Budget (P₀) (Vᵣ) (r*m) := by
  obtain ⟨hi,he⟩ := stopped_volume H R.start R.length R.finish
  refine ⟨?_,hi,he.le⟩
  filter_upwards [H.ordered] with w hw
  exact integral_nonneg (fun t => sub_nonneg.mpr (Growth.mass_le (hw t)))

lemma window_budget :
    ∀ᵐ w ∂P₀, Budget (volume.restrict (Ioc (τ w) (τ w+r))) (fun t => Mₜ t w) (Vᵣ w) := by
  filter_upwards [H.ordered,(WindowLimit.full_int H.backed (WindowLimit.cut_view H).joint).prod_left_ae]
    with w hw hi
  have hm : volume.restrict (Ioc (τ w) (τ w+r)) ≤ Joint.spanTime 1 :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc (R.start.mem w).1 (R.finish w))
  exact ⟨ae_of_all _ fun t => sub_nonneg.mpr (Growth.mass_le (hw t)),
    hi.mono_measure hm,le_rfl⟩

omit R in
lemma space_budget :
    ∀ᵐ w ∂P₀, ∀ᵐ t ∂Joint.spanTime 1,
      Budget volume (fun x => |density a d μ t w x-density a d ν t w x|) (Mₜ t w) := by
  have h (η) := Joint.regularized H.ha H.hd η
  filter_upwards [good H.ha H.hd μ,Joint.observed_slices (h μ).predictable
    (density_nn _ _ _) (h μ).represents 1,Joint.observed_slices (h ν).predictable
    (density_nn _ _ _) (h ν).represents 1] with w hw hu hv
  filter_upwards [hu,hv] with t ht ht'
  exact slice_difference ht ht' (hw.ordered_density (zero_lt_one.trans H.ha.1) H.hd.le H.order t)

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.wage_known_on
#print axioms StableHeat.Cut.ShortDip.wage_supported
#print axioms StableHeat.Cut.ShortDip.wage_aware_on
#print axioms StableHeat.Cut.ShortDip.volume_bound
#print axioms StableHeat.Cut.ShortDip.window_budget
#print axioms StableHeat.Cut.ShortDip.space_budget

