import checks.CountIntegrals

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

/-- The chain in (4.24) with finite real expectations and the explicit
summable dyadic series. -/
theorem real_second_moment (hs : Setup a d μ B K H U)
    (he : C ≤ ∫ v, value U a d μ B K v ∂sample a) :
    let R := ∑' i : ℕ, grid i^(B-H.power)
    let L := pairConstant a B K H U.H
    Summable (fun i : ℕ => grid i^(B-H.power)) ∧
    lowRate H*C ≤ ES ∧ ET = EM ∧
    ESQ ≤ ES + L*R*ET ∧
    ES + L*R*ET = ES + L*R*EM ∧
    ES + L*R*EM ≤ secondRate a B K H U.H := by
  obtain ⟨_,_,_,_,e₁,e₂,e₃,e₄⟩ := count_integrals hs
  obtain ⟨hu,hv,hw⟩ := uniform_moments hs he
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  have hn := hs.toConditions.finite μ
  obtain ⟨hp,_,hr⟩ := second_moment hs
  rw [terminal_mean hs] at hp
  have hm := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn
    (a := ENNReal.ofReal (crossRate a B K H U.H))
  have hx := ENNReal.toReal_le_add hp hf hm
  have hy := ENNReal.toReal_le_of_le_ofReal (secondRate_pos _ _ hs.hK ..).le hr
  rw [ENNReal.toReal_add hf hm] at hy
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (crossRate_nn _ _ hs.hK.le ..),
    series_rate] at hx hy
  dsimp only
  rw [e₁,e₂,e₃,e₄,terminal_mean hs]
  exact ⟨grid_power (sub_pos.mpr hs.power),(ENNReal.ofReal_le_iff_le_toReal hf).mp hu,
    rfl,hx,rfl,hy⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.real_second_moment

