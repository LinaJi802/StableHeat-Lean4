import checks.ForwardFiltration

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

def changeAt (a d : ℝ) (μ ν : State) (τ : World → ℝ) (s : ℝ) (w : World) :=
  excess a d μ ν (τ w+s) w - excess a d μ ν (τ w) w

variable (R : Room a τ r)
include R
variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
local notation "Iₜ" => changeAt a d μ ν τ

lemma change_meas (d μ ν) (hs : s ∈ Icc (0:ℝ) r) :
    Measurable[R.filtration s] (changeAt a d μ ν τ s) := by
  have h := (mass_at R.start d μ ν).mono (R.since hs) le_rfl
  rw [R.read_at hs] at h ⊢
  exact (mass_at (R.advance hs) d μ ν).sub h

include H

lemma change_int (hs : s ∈ Icc (0:ℝ) r) : Integrable (Iₜ s) (P₀) :=
  ((endpoint H).stopped_int (R.advance hs)).sub ((endpoint H).stopped_int R.start)

lemma change_fair (hs : s ∈ Icc (0:ℝ) r) (hA : MeasurableSet[R.filtration s] A) :
    (∫ w in A, Iₜ s w ∂P₀) = ∫ w in A, Iₜ r w ∂P₀ := by
  have hf := R.final_le hs _ hA
  rw [R.read_at hs] at hA
  simp only [changeAt,integral_sub ((endpoint H).stopped_int (R.advance hs)).integrableOn
    ((endpoint H).stopped_int R.start).integrableOn,
    integral_sub ((endpoint H).stopped_int R.last).integrableOn
      ((endpoint H).stopped_int R.start).integrableOn]
  rw [(endpoint H).mean_event (R.advance hs) hA,(endpoint H).mean_event R.last hf]

lemma change_cond (hs : s ∈ Icc (0:ℝ) r) :
    Iₜ s =ᵐ[base a] (base a)[Iₜ r | R.filtration s] :=
  ae_eq_condExp_of_forall_setIntegral_eq (R.filtration.le s)
    (change_int R H ⟨R.length,le_rfl⟩)
    (fun _ _ _ => (change_int R H hs).integrableOn)
    (fun _ hA _ => change_fair R H hs hA) (change_meas R _ _ _ hs).aestronglyMeasurable

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.change_meas
#print axioms StableHeat.Cut.ShortDip.change_int
#print axioms StableHeat.Cut.ShortDip.change_fair
#print axioms StableHeat.Cut.ShortDip.change_cond

