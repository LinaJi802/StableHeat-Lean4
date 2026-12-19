import checks.BadCountIntegral
import checks.ExactTurnAtAllRanks
import checks.SimultaneousDisplacement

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


variable {Z : World → ℝ}

variable (hs : Setup a d μ B K H U)
include hs

theorem restrict_count (hj : 2 ≤ U.j) (hr : 2*radius a U.j ≤ r)
    (hf : Concentration.known r Z) (hm : Measurable Z) :
    ES ≤ 2 * ∫ o in Prod.fst ⁻¹' deviation a μ d H Z, (S₁ o).toReal ∂P₀ := by
  have hv := mdeviation a μ d H hm
  have hh := split_given_invariance hs.ha hs.hj hv
    (stable_by_real_ages hs.ha hs.hd.1 U μ B K H) (force_deviation hs hj hr hf)
  obtain ⟨ht,he⟩ := bad_integral hs hv
  have hx := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ∞) ht) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat] at hx
  rw [(rank_integrals hs).2.2.2.2.1,he]
  exact hx

/-- Full chain of real-valued inequalities in the last counting step. -/
theorem deviation_chain (hj : 2 ≤ U.j) (hr : 2*radius a U.j ≤ r)
    (hf : Concentration.known r Z) (hm : Measurable Z)
    (he : C ≤ ∫ v, value U a d μ B K v ∂sample a) :
    let V := deviation a μ d H Z
    let J := ∫ o in Prod.fst ⁻¹' V, (S₁ o).toReal ∂P₀
    lowRate H*C ≤ ES ∧ ES ≤ 2 * J ∧
      2 * J ≤ 2 * √(secondBound a B K H U.H) * √((base a).real V) := by
  intro V J
  obtain ⟨_,hl,_,hu,he',hk⟩ := second_by_ranks hs he
  refine ⟨hl,restrict_count hs hj hr hf hm,?_⟩
  have hh := bad_cauchy hs (mdeviation a μ d H hm)
  have hb := hh.trans (mul_le_mul_of_nonneg_left (hu.trans (he'.trans_le hk)) measureReal_nonneg)
  have hx := Real.le_sqrt_of_sq_le hb
  rw [Real.sqrt_mul measureReal_nonneg,mul_comm] at hx
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hx zero_le_two

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.restrict_count
#print axioms StableHeat.Cut.Ranked.deviation_chain

