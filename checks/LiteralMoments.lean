import checks.LiteralCount
import checks.DeviationChain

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


local notation "S₂" => terminalSum U a d μ B K
local notation "S₃" => totalMass U a d μ B K
local notation "P₀" => Randomized.sample a
local notation "ES" => (∫ v, literalCount U a d μ B K H v ∂P₀)
local notation "ESQ" => (∫ v, literalCount U a d μ B K H v ^ 2 ∂P₀)
local notation "ET" => (∫ v, ENNReal.toReal (S₂ v) ∂P₀)
local notation "EM" => (∫ v, ENNReal.toReal (S₃ v) ∂P₀)

/-- The chain in (4.24) with finite real expectations and the explicit
summable dyadic series. -/
theorem literal_second (hs : Setup a d μ B K H U)
    (he : C ≤ ∫ v, value U a d μ B K v ∂sample a) :
    let R := ∑' i : ℕ, grid i^(B-H.power)
    let L := 2 * rowConstant a B K H U.H
    Summable (fun i : ℕ => grid i^(B-H.power)) ∧
    lowRate H*C ≤ ES ∧ ET = EM ∧
    ESQ ≤ ES + L*R*ET ∧
    ES + L*R*ET = ES + L*R*EM ∧
    ES + L*R*EM ≤ secondBound a B K H U.H := by
  have hh := literal_count_eq hs.ha hs.hd.1 U μ B K H
  have hh' := integral_congr_ae (hh.mono fun _ h => congrArg (· ^ (2:ℕ)) h)
  dsimp only
  rw [integral_congr_ae hh,hh']
  exact second_by_ranks hs he

variable {Z : World → ℝ}
theorem literal_deviation (hs : Setup a d μ B K H U)
    (hj : 2 ≤ U.j) (hr : 2*radius a U.j ≤ r)
    (hf : Concentration.known r Z) (hm : Measurable Z)
    (he : C ≤ ∫ v, value U a d μ B K v ∂sample a) :
    let V := deviation a μ d H Z
    let J := ∫ o in Prod.fst ⁻¹' V, literalCount U a d μ B K H o ∂P₀
    lowRate H*C ≤ ES ∧ ES ≤ 2 * J ∧
      2 * J ≤ 2 * √(secondBound a B K H U.H) * √((base a).real V) := by
  have hh := literal_count_eq hs.ha hs.hd.1 U μ B K H
  dsimp only
  rw [integral_congr_ae hh,integral_congr_ae (ae_restrict_of_ae hh)]
  exact deviation_chain hs hj hr hf hm he

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.literal_second
#print axioms StableHeat.Cut.Ranked.literal_deviation

