import checks.MovingHeatScreen
import checks.BeforeMark
import checks.PinnedLaw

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



lemma moving_heat {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {U : ι → State} {g : ι → ℝ} (hf : Data f) (hc : UniformContinuous f)
    (hu : Tendsto U l (𝓝 μ)) (hv : Tendsto g l (𝓝 s)) :
    Tendsto (fun n => eval (U n) (Heat.P (g n) f)) l (𝓝 (eval μ (Heat.P s f))) := by
  simp_rw [smooth_measure hf]
  obtain ⟨C,hC⟩ := hf.bound
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * (mass μ+1))
    (Eventually.of_forall fun i => (smooth_obs_meas hf (U i) (g i)).aestronglyMeasurable) ?_
    (integrable_const _) (Eventually.of_forall fun z => ?_)
  · filter_upwards [((mass_cont.tendsto _).comp hu).eventually
      (ge_mem_nhds (show mass μ < mass μ + 1 by linarith))] with i hi
    exact Eventually.of_forall fun z => (center_bound hf hC _ _).trans
      (mul_le_mul_of_nonneg_left hi ((abs_nonneg _).trans (hC 0)))
  exact Cut.moving_obs hu (hv.sqrt.mul_const z).neg hf hc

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
lemma screen_left {w : Ω} (hy : IsCadlag (fun r => Y (max r 0) w))
    (hL : 0 < L) (hh : 0 < h) (hs : 0 < s) :
    leftLim (fun r => D₁ r w) s =
      observe (preState Y (s,w)) (F₁ (T-s)) := by
  rw [pre_eq hy hs]
  have ht : Tendsto (fun r => T-r) (𝓝[<] s) (𝓝 (T-s)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).const_sub _
  apply leftLim_eq_of_tendsto
  exact (moving_heat (screenTest_data a hL hh ξ) (screen_uc hh a L ξ)
    (prior_limit hy hs) ht).neg.rexp

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.moving_heat
#print axioms StableHeat.Growth.Dyadic.screen_left

