import checks.IntegratedGapPower
import checks.RegularMassIntegral
import checks.DifferenceProcess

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

variable (H : Couple a d μ ν m)
include H

lemma gap_root_nn (h : Good a d μ ω) (t x) : 0 ≤ gapRoot a d μ ν t ω x := by
  have ha := zero_lt_one.trans H.ha.1
  exact sub_nonneg.mpr (Jump.root_mono ha (density_nn ..)
    (h.ordered_density ha H.hd.le H.order ..))

local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a

lemma power_inside_base (ht : T ∈ Icc (0:ℝ) 1) :
    ∀ᵐ w ∂P₀, Budget (Joint.spanTime T) (gapPower a d μ ν w)
      (∫ t, Mₜ t w ∂Joint.spanTime T) := by
  have hj := (WindowLimit.full_int H.backed (WindowLimit.cut_view H).joint).prod_left_ae
  have hm := gap_power_meas a d μ ν
  have he : ∀ᵐ w ∂P₀, Budget (Joint.spanTime T) (gapPower a d μ ν w)
      (∫ t, Mₜ t w ∂Joint.spanTime T) := by
    filter_upwards [gap_power_cost H,hj] with w hw hx
    have hm' := hm.comp (measurable_prodMk_left (x := w))
    have hr : Joint.spanTime T ≤ Joint.spanTime 1 :=
      Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
    have ha : ∀ᵐ t ∂Joint.spanTime T, Budget volume
        (fun x => gapRoot a d μ ν t w x ^ a) (Mₜ t w) := ae_mono hr hw
    have h₁ : Budget (Joint.spanTime T) (fun t => Mₜ t w) (∫ t, Mₜ t w ∂Joint.spanTime T) :=
      ⟨ha.mono fun _ hh => hh.pos,hx.mono_measure hr,le_rfl⟩
    exact h₁.mono (g := gapPower a d μ ν w) hm' (ha.mono fun _ h => integral_nonneg_of_ae h.nn)
      (ha.mono fun _ h => h.le)
  exact he

theorem power_inside (ht : T ∈ Icc (0:ℝ) 1) :
    ∀ᵐ w ∂base a,
      (∫⁻ t, ∫⁻ x, ENNReal.ofReal (|gapRoot a d μ ν t w x|^a) ∂volume ∂Joint.spanTime T)
        = ENNReal.ofReal (∫ t, gapPower a d μ ν w t ∂Joint.spanTime T) := by
  have hr : Joint.spanTime T ≤ Joint.spanTime 1 :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
  filter_upwards [power_inside_base H ht,gap_power_cost H,good H.ha H.hd μ] with w h₂ hw hg
  have ha : ∀ᵐ t ∂Joint.spanTime T, Budget volume
      (fun x => gapRoot a d μ ν t w x ^ a) (excess a d μ ν t w) := ae_mono hr hw
  refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal h₂.int h₂.nn).symm
  refine lintegral_congr_ae ?_
  filter_upwards [ha] with t ht'
  refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal ht'.int ht'.nn).symm
  exact lintegral_congr fun x => congrArg (fun u : ℝ => ENNReal.ofReal (u^a))
    (abs_of_nonneg (gap_root_nn H hg t x))

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.gap_root_nn
#print axioms StableHeat.Cut.Concentration.power_inside

