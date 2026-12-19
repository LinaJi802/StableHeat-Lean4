import checks.HeatLeftLimit
import checks.Conditional

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}


local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
variable (W : Share H m₀)

local notation "F₁" => spread a L h ξ
local notation "F₂" => spread a (2*L) h ξ
local notation "R₁" => driftRate a T F₁ u v
local notation "R₂" => driftRate a T F₂ u v
local notation "D₁" => reading Y T F₁
local notation "D₂" => reading Y T F₂
local notation "O₁" => readDensity T F₁ v
local notation "O₂" => readDensity T F₂ v
local notation "N₁" => noisePart D₁ R₁

open Sampling Function

omit m in
lemma left_cap {w : Ω} (hx : IsCadlag (fun r => X (max r 0) w))
    (hy : IsCadlag (fun r => Y (max r 0) w)) (hs : 0 < s) :
    Tendsto (fun r => Mₜ r w) (𝓝[<] s)
      (𝓝 (mass (preState X (s,w)) - mass (preState Y (s,w)))) := by
  rw [pre_eq hx hs,pre_eq hy hs]
  exact ((mass_cont.tendsto _).comp (prior_limit hx hs)).sub
    ((mass_cont.tendsto _).comp (prior_limit hy hs))

include W in
lemma uniform_left :
    ∀ᵐ w ∂Q₀, ∃ δ > 0, ∀ s ∈ Ioc (0:ℝ) 1,
      δ ≤ leftLim (fun r => Mₜ r w) s ∧ δ ≤ Mₜ s w := by
  let _ := W.prob
  filter_upwards [W.backed.uniform_positive,Share.ae H.high.cadlag,Share.ae H.low.cadlag]
    with w ⟨δ,hd,hm⟩ hx hy
  refine ⟨δ,hd,fun s hs => ⟨?_,hm s (Ioc_subset_Icc_self hs)⟩⟩
  have ht := left_cap hx hy hs.1
  rw [leftLim_eq_of_tendsto ht]
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (le_mem_nhds hs.1)] with r hr hr'
  exact hm r ⟨hr',le_trans (le_of_lt hr) hs.2⟩

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.left_cap
#print axioms StableHeat.Growth.Dyadic.uniform_left

