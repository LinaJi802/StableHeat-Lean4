import checks.GeometricRate

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Levy Cloud
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
variable {U : Rule} {D : Mix.Bounds}

local notation "S₁" => countS U a d μ B K H
local notation "S₂" => terminalSum U a d μ B K
local notation "S₃" => totalMass U a d μ B K
local notation "P₀" => Randomized.sample a
local notation "ES" => (∫ v, ENNReal.toReal (S₁ v) ∂P₀)
local notation "ESQ" => (∫ v, ENNReal.toReal (S₁ v) ^ 2 ∂P₀)
local notation "ET" => (∫ v, ENNReal.toReal (S₂ v) ∂P₀)
local notation "EM" => (∫ v, ENNReal.toReal (S₃ v) ∂P₀)

theorem count_integrals (hs : Setup a d μ B K H U) :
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
  have hb := uniform_moments hs le_rfl
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb.2.1
  have hq := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb.2.2
  have hn := hs.toConditions.finite μ
  have hv : (∫⁻ v, S₂ v ∂P₀) ≠ ∞ := by rw [terminal_mean hs]; exact hn
  have hq' : Measurable (fun v => S₁ v ^ 2) := hm.pow_const 2
  simp only [← ENNReal.toReal_pow]
  exact ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf,
    integrable_toReal_of_lintegral_ne_top hq'.aemeasurable hq,
    integrable_toReal_of_lintegral_ne_top ht.aemeasurable hv,hs.toConditions.integrable μ,
    integral_toReal hm.aemeasurable (ae_lt_top hm hf),
    integral_toReal hq'.aemeasurable (ae_lt_top hq' hq),
    integral_toReal ht.aemeasurable (ae_lt_top ht hv),
    integral_toReal hu.aemeasurable (ae_lt_top hu hn)⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.count_integrals

