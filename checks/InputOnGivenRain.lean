import checks.PowerOfCutGap
import checks.GapIntegralOn

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open SPDE.Dynkin
open Function ProbabilityTheory
open ShortDip (Room)
variable {η l u v K a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p
open Manuscript.Details (cutRoot cutJump cutRoot_pred cutJump_known regular_mass_integral)
open Counting (Rain)
open Poisson (inputPower peak IntegralOn Known)

variable [IsProbabilityMeasure P] (R : Rain a P ℱ) (H : Couple a d μ ν m)
include H

theorem cut_gap_power (ht : T ∈ Icc (0:ℝ) 1) :
    inputPower P a T (gapField R d μ ν) ≤ ENNReal.ofReal (T*m) := by
  let X := fun w => ∫ t, gapPower a d μ ν w t ∂Joint.spanTime T
  have hm : Measurable X :=
    (gap_power_meas a d μ ν).stronglyMeasurable.integral_prod_right'.measurable
  have hn : 0 ≤ᵐ[base a] X := by
    filter_upwards [good H.ha H.hd μ] with w hw
    exact integral_nonneg fun t =>
      integral_nonneg fun x => rpow_nonneg (gap_root_nn H hw t x) _
  obtain ⟨hi,_,he,hf,_⟩ := integrated_gap_power H ht
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (he.trans_eq hf))
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  refine Eq.le (Eq.trans ?_ (R.config_law.lintegral_comp hm.ennreal_ofReal))
  exact lintegral_congr_ae (R.config_law.quasiMeasurePreserving.ae (power_inside H ht))

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.cut_gap_power

