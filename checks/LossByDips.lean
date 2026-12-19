import checks.ActualDipOnOpenWindow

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

open WindowLimit (avg cutMass cutMass_ae cutChance)
open scoped Manuscript.Mesh
open Manuscript.Mesh (Timeline)

def above (D : ℝ → Ω → ℝ) (T : ℝ) (f : ℝ → ℝ) (w : Ω) :=
  ∀ s ∈ Icc (0:ℝ) T, f s ≤ D s w

def loss (a m r : ℝ) := K a*r^(1/a)*m^(1/a-1)

lemma event_loss [IsProbabilityMeasure Q] {A B C : Set Ω} (hA : MeasurableSet A)
    (h : ∀ᵐ w ∂Q, w ∈ A → w ∉ B → w ∈ C) (hc : Q.real C ≤ x) :
    Q.real A-x ≤ Q.real B ∧ Q.real Bᶜ ≤ 1-Q.real A+x := by
  have he : Q.real A ≤ Q.real (B ∪ C) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [h] with w hw h₁
    exact or_iff_not_imp_left.mpr (hw h₁)
  have hf : Q.real Bᶜ ≤ Q.real (Aᶜ ∪ C) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [h] with w hw h₁
    by_cases h₂ : w ∈ A
    · exact Or.inr (hw h₂ h₁)
    exact Or.inl h₂
  have h₁ := he.trans (measureReal_union_le ..)
  have h₂ := hf.trans (measureReal_union_le ..)
  rw [probReal_compl_eq_one_sub hA] at h₂
  constructor <;> linarith
variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
include H

theorem loss_bound (hT : 0 ≤ T) (hr : 0 < r) (ht : T+r ≤ 1)
    (hm : MonotoneOn f (Icc 0 T)) (hf : Continuous f) :
    cutChance a d μ ν m T r f - loss a m r ≤ (Q₀).real {w | above (Mₜ) T f w} ∧
    Likely (Q₀) (1-cutChance a d μ ν m T r f + loss a m r) (above (Mₜ) T f) := by
  let _ := H.prob
  have hv := WindowLimit.cut_view H
  have ho := (WindowLimit.good_open hT hr hf.continuousOn).measurableSet.preimage hv.measurable
  refine event_loss (Q := Q₀) (B := {w | above (Mₜ) T f w}) ho ?_
    (instant_price H hT hr.le ht hm)
  filter_upwards [detect_first_drop H hT hr ht hm hf] with w hw h₁ h₂
  change ¬ ∀ s ∈ Icc (0:ℝ) T, f s ≤ Mₜ s w at h₂
  push Not at h₂
  exact (hw h₁ h₂).2.2

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.event_loss
#print axioms StableHeat.Cut.ShortDip.loss_bound

