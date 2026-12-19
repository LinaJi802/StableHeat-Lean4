import checks.RealRankIntegrals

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

/-- The chain in (4.24) with finite real expectations and the explicit
summable dyadic series. -/
theorem second_by_ranks (hs : Setup a d μ B K H U)
    (he : C ≤ ∫ v, value U a d μ B K v ∂sample a) :
    let R := ∑' i : ℕ, grid i^(B-H.power)
    let L := 2 * rowConstant a B K H U.H
    Summable (fun i : ℕ => grid i^(B-H.power)) ∧
    lowRate H*C ≤ ES ∧ ET = EM ∧
    ESQ ≤ ES + L*R*ET ∧
    ES + L*R*ET = ES + L*R*EM ∧
    ES + L*R*EM ≤ secondBound a B K H U.H := by
  obtain ⟨_,_,_,_,e₁,e₂,e₃,e₄⟩ := rank_integrals hs
  obtain ⟨hu,hv,hw⟩ := rank_moments hs he
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  have hn := hs.toConditions.finite μ
  obtain ⟨hp,_,hr⟩ := ranked_second hs
  rw [paid_sum hs] at hp
  have hm := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn
    (a := ENNReal.ofReal (pairsFactor a B K H U.H))
  have hx := ENNReal.toReal_le_add hp hf hm
  have hy := ENNReal.toReal_le_of_le_ofReal (secondBound_pos _ _ hs.hK ..).le hr
  rw [ENNReal.toReal_add hf hm] at hy
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pairs_nn _ _ hs.hK ..),
    pairsFactor,series,← mul_assoc (2:ℝ)] at hx hy
  dsimp only
  rw [e₁,e₂,e₃,e₄,paid_sum hs]
  exact ⟨grid_power (sub_pos.mpr hs.power),(ENNReal.ofReal_le_iff_le_toReal hf).mp hu,
    rfl,hx,rfl,hy⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.second_by_ranks

