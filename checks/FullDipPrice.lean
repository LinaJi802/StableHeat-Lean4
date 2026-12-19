import checks.OscillationAtFirstDrop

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


open Poisson (peak)
variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
local notation "τ₀" => dip a d μ ν T f
local notation "τ₁" => (fun w => debut T f (fun t => excess a d μ ν t w))

local notation "Δᵣ" => fullSwing a d μ ν τ₁ r
local notation "Vᵣ" => volumeMass a d μ ν τ₁ (fun w => τ₁ w+r)
include H

theorem exact_short_price (hT : 0 ≤ T) (hr : 0 ≤ r) (ht : T+r ≤ 1)
    (hm : MonotoneOn f (Icc 0 T)) :
    Integrable (Δᵣ) (P₀) ∧
    (Q₀).real (shortEnd a d μ ν τ₁ r) ≤ (3/m)*(∫ w, Δᵣ w ∂P₀) ∧
    (3/m)*(∫ w, Δᵣ w ∂P₀) ≤ K a/m*(∫ w, Vᵣ w ∂P₀)^(1/a) ∧
    K a/m*(∫ w, Vᵣ w ∂P₀)^(1/a) = K a*r^(1/a)*m^(1/a-1) := by
  have he := dip_exact H hT hm
  have hd : Δᵣ =ᵐ[P₀] fullSwing a d μ ν τ₀ r :=
    he.mono fun _ hw => fullSwing_eq hw.symm
  have hv : Vᵣ =ᵐ[P₀] volumeMass a d μ ν τ₀ (fun w => τ₀ w+r) := by
    filter_upwards [he] with w hw
    simp only [volumeMass,hw]
  have hs : shortEnd a d μ ν τ₁ r =ᵐ[Q₀] shortEnd a d μ ν τ₀ r := by
    apply (WindowLimit.cut_view H).ac.ae_le
    filter_upwards [he] with w hw
    exact shortEnd_eq hw.symm
  rw [integrable_congr hd,measureReal_congr hs,integral_congr_ae hd,integral_congr_ae hv]
  exact short_dip (dip_room _ _ _ _ _ hT hr ht) H

lemma instant_price (hT : 0 ≤ T) (hr : 0 ≤ r) (ht : T+r ≤ 1)
    (hm : MonotoneOn f (Icc 0 T)) :
    (Q₀).real (shortEnd a d μ ν τ₁ r) ≤ K a*r^(1/a)*m^(1/a-1) := by
  obtain ⟨_,hx,hy,hz⟩ := exact_short_price H hT hr ht hm
  exact (hx.trans hy).trans_eq hz

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.exact_short_price
#print axioms StableHeat.Cut.ShortDip.instant_price

