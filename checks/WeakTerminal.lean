import checks.CommonHeatNoise
import StableHeat.WeakLp.Power

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Joint
variable {a h x y τ T s t r C B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ} {Z : Ω → ℝ}
open SPDE.Dynkin
variable {H : SPDE.Density Ω}

theorem weak_terminal (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ)
    (hH : SPDE.Predictable ℱ H) (hi : inputPower P a τ H < ∞)
    (hz : LocalIntegral N₀ 0 τ (segmentField (linearField H) 0 τ) Z) :
    Budget P (fun w => |Z w|) ((1+4^a/(a-1))*(inputPower P a τ H).toReal^(1/a)) := by
  have hf := linearField_known hH
  have hb : Poisson.Controlled P a τ (linearField H) H := ae_of_all _ fun _ _ => le_rfl
  obtain ⟨I,hI⟩ := controlled_process N₀ ha hτ hH hi hf hb
  obtain ⟨hm,he⟩ := hI.mean ha hτ hH hi hf hb
  have heq := hz.unique (hI.fixed τ ⟨hτ,le_rfl⟩).toLocal hτ
  have hp : Budget P (peak I τ) ((1+4^a/(a-1))*(inputPower P a τ H).toReal^(1/a)) :=
    ⟨ae_of_all _ (peak_nonneg I τ),hm,he⟩
  apply hp.mono (by have hm : Measurable Z := (hz.adapted hτ).mono (ℱ.le τ) le_rfl; fun_prop)
    (ae_of_all _ fun _ => abs_nonneg _)
  filter_upwards [heq,hI.cadlag] with w hw hc
  rw [hw]
  have hb' : BddAbove ((fun t => |I t w|) '' Icc 0 τ) := by
    obtain ⟨C,hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hc
      (isCompact_Icc (a := 0) (b := τ))).exists_norm_le
    refine ⟨C,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    simpa only [max_eq_left ht.1,Real.norm_eq_abs] using hC _ ⟨t,ht,rfl⟩
  exact le_csSup hb' ⟨τ,⟨hτ,le_rfl⟩,rfl⟩

end Details

end Manuscript

#print axioms Manuscript.Details.weak_terminal

