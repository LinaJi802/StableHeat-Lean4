import checks.WindowPortmanteau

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

/-- Recover the open-set moment from the explicit factor 2/(εm) in the cutoff law. -/
lemma weighted_cut (H : Couple a d μ ν m) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hr : r ∈ Ioo (0:ℝ) (ε/2)) (hf : ContinuousOn f (Icc 0 (1-ε))) :
    tailMoment (1-ε/2) (good (1-ε) r f) (pathLaw a d μ ν) =
      ENNReal.ofReal ((1-(1-ε/2))*(cutChance a d μ ν m (1-ε) r f*m)) := by
  have v := cut_view H
  have hh : 0 ≤ 1-ε/2 := by linarith [hε.2]
  have hO := (good_open (sub_nonneg.mpr hε.2) hr.1 hf).measurableSet
  have hi : Integrable (terminal (1-ε/2)) ((base a).map (cutMass a d μ ν)) :=
    (integrable_map_measure (terminal_cont _).aestronglyMeasurable
      v.measurable.aemeasurable).mpr (terminal_int v.backed v.joint v.agrees hh)
  change (∫⁻ u in good (1-ε) r f, ENNReal.ofReal (terminal (1-ε/2) u)
    ∂(base a).map (cutMass a d μ ν)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ (terminal_nn _)),
    setIntegral_map hO (terminal_cont _).aestronglyMeasurable v.measurable.aemeasurable,
    integral_congr_ae (ae_restrict_of_ae (terminal_eq v.backed v.joint v.agrees hh)),
    cutChance,cut_identity H hε hr hf,integral_indicator (v.measurable hO),integral_const_mul]
  congr 1
  have hp := H.pos
  have := hε.1
  field_simp
  ring

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.weighted_cut

