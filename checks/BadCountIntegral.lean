import checks.SecondMomentByRank
import checks.BadEventMass

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}

local notation "S₁" => countS U a d μ B K H
local notation "S₂" => terminalSum U a d μ B K
local notation "S₃" => totalMass U a d μ B K
local notation "P₀" => Randomized.sample a
local notation "ES" => (∫ v, ENNReal.toReal (S₁ v) ∂P₀)
local notation "ESQ" => (∫ v, ENNReal.toReal (S₁ v) ^ 2 ∂P₀)
local notation "ET" => (∫ v, ENNReal.toReal (S₂ v) ∂P₀)
local notation "EM" => (∫ v, ENNReal.toReal (S₃ v) ∂P₀)


variable {V : Set World}

variable (hs : Setup a d μ B K H U)
include hs

lemma bad_integral (hv : MeasurableSet V) :
    let f := fun o : Outcome => flag (o.1 ∈ V) * S₁ o
    (∫⁻ o, f o ∂P₀) ≠ ∞ ∧
    (∫ o in Prod.fst ⁻¹' V, (S₁ o).toReal ∂P₀) = (∫⁻ o, f o ∂P₀).toReal := by
  intro f
  have hm : Measurable f := (mflag (measurable_fst hv)).mul (mcountS _ _ _ _ _ _ hs.hj)
  have ht := (rank_moments hs le_rfl).2.1
  have hh : (∫⁻ o, f o ∂P₀) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((lintegral_mono
      (fun _ => mul_le_of_le_one_left' (flag_le _))).trans ht)
  refine ⟨hh,?_⟩
  rw [← integral_indicator (measurable_fst hv),← integral_toReal hm.aemeasurable (ae_lt_top hm hh)]
  refine integral_congr_ae ?_
  filter_upwards with o
  by_cases he : o.1 ∈ V <;> simp [f,he,flag,Set.indicator]

lemma bad_cauchy (hv : MeasurableSet V) :
    (∫ o in Prod.fst ⁻¹' V, (S₁ o).toReal ∂P₀)^2 ≤ (base a).real V * ESQ := by
  have hh := bad_square a hv (mcountS a d μ B K H hs.hj)
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rank_moments hs le_rfl).2.2
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ht) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow] at he
  rw [(bad_integral hs hv).2,(rank_integrals hs).2.2.2.2.2.1]
  exact he

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.bad_integral
#print axioms StableHeat.Cut.Ranked.bad_cauchy

