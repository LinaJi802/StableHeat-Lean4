import checks.SummingClasses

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

variable (hs : Setup a d μ B K H U)
include hs

theorem rank_moments (he : C ≤ ∫ v, value U a d μ B K v ∂sample a) :
    let S := countS U a d μ B K H
    let P := Randomized.sample a
    ENNReal.ofReal (lowRate H*C) ≤ (∫⁻ z, S z ∂P) ∧
    (∫⁻ z, S z ∂P) ≤ ENNReal.ofReal (highRate H * (major a (relax U.H)*(K+1))) ∧
    (∫⁻ z, S z ^ 2 ∂P) ≤ ENNReal.ofReal (secondBound a B K H U.H) := by
  obtain ⟨h₁,h₂⟩ := first_by_rank hs
  obtain ⟨l,r⟩ := total_bounds hs he
  obtain ⟨h,h',h''⟩ := ranked_second hs
  dsimp only
  rw [ENNReal.ofReal_mul (lowRate_pos H).le,ENNReal.ofReal_mul (highRate_pos H).le]
  exact ⟨(mul_le_mul_right l _).trans h₁,h₂.trans (mul_le_mul_right r _),
    h.trans (h'.trans_le h'')⟩

local notation "S₁" => countS U a d μ B K H
local notation "S₂" => terminalSum U a d μ B K
local notation "S₃" => totalMass U a d μ B K
local notation "P₀" => Randomized.sample a
local notation "ES" => (∫ v, ENNReal.toReal (S₁ v) ∂P₀)
local notation "ESQ" => (∫ v, ENNReal.toReal (S₁ v) ^ 2 ∂P₀)
local notation "ET" => (∫ v, ENNReal.toReal (S₂ v) ∂P₀)
local notation "EM" => (∫ v, ENNReal.toReal (S₃ v) ∂P₀)

theorem rank_integrals :
    Integrable (fun v => ENNReal.toReal (S₁ v)) P₀ ∧
    Integrable (fun v => ENNReal.toReal (S₁ v) ^ 2) P₀ ∧
    Integrable (fun v => ENNReal.toReal (S₂ v)) P₀ ∧
    Integrable (fun v => ENNReal.toReal (S₃ v)) P₀ ∧
    ES = (∫⁻ v, S₁ v ∂P₀).toReal ∧
    ESQ = (∫⁻ v, S₁ v ^ 2 ∂P₀).toReal ∧
    ET = (∫⁻ v, S₂ v ∂P₀).toReal ∧
    EM = (∫⁻ v, S₃ v ∂P₀).toReal := by
  have hm := mcountS a d μ B K H hs.hj
  have ht := mterminalSum U a d μ B K
  have hu := mtotalMass U a d μ B K
  have hb := rank_moments hs le_rfl
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb.2.1
  have hq := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb.2.2
  have hn := hs.toConditions.finite μ
  have hv : (∫⁻ v, S₂ v ∂P₀) ≠ ∞ := by rw [paid_sum hs]; exact hn
  have hq' : Measurable (fun v => S₁ v ^ 2) := hm.pow_const 2
  simp only [← ENNReal.toReal_pow]
  exact ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf,
    integrable_toReal_of_lintegral_ne_top hq'.aemeasurable hq,
    integrable_toReal_of_lintegral_ne_top ht.aemeasurable hv,hs.toConditions.integrable μ,
    integral_toReal hm.aemeasurable (ae_lt_top hm hf),
    integral_toReal hq'.aemeasurable (ae_lt_top hq' hq),
    integral_toReal ht.aemeasurable (ae_lt_top ht hv),
    integral_toReal hu.aemeasurable (ae_lt_top hu hn)⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.rank_moments
#print axioms StableHeat.Cut.Ranked.rank_integrals

