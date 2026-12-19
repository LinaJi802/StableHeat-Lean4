import checks.ScreenSignal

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

lemma profile_data (hh : 0 < h) (a ξ T s) : Data (profile a h ξ T s) := by
  have he : spread a 1 h ξ (T-s) = profile a h ξ T s := by
    rw [spread_profile]; simp
  rw [← he]
  exact (screenTest_data a zero_lt_one hh ξ).propagate _

lemma profile_formula (hh : 0 < h) (a T s y) :
    profile a h 0 T s y =
      h^(-p a) * Heat.P (T-s) (fun z => exp (-z^2/(32*h))) y := by
  have he : window (1/32) h 0 = fun z => exp (-z^2/(32*h)) := by
    funext z
    rw [window,sub_zero,div_pow,sq_sqrt hh.le]
    ring_nf
  rw [profile,he]

omit m in
lemma screen_reading (s) (w : Ω) :
    D₁ s w = exp (-L * eval (Y s w) (profile a h ξ T s)) := by
  rw [reading,spread_profile,observe,eval_scale,neg_mul]

omit m in
lemma screen_terminal (w : Ω) : D₁ T w = bg Y a L T h ξ w := by
  rw [reading,sub_self,spread,P_zero]
  rfl

omit m in
lemma terminal_formula (Y : Path Ω) (a L ξ J j) (w) :
    bg Y a L (epoch J j) (grid j) ξ w =
      exp (-L * scaleBackground Y a ξ J j w) := by
  unfold bg observe scaleBackground screenTest
  rw [eval_scale,neg_mul,mul_assoc]

omit [IsProbabilityMeasure P] in
lemma screen_start (H : Twin N μ η X Y u v) :
    ∀ᵐ w ∂Q₀, D₁ 0 w = observe η (Heat.P T (screenTest a L h ξ)) := by
  filter_upwards [Share.ae H.low.initial] with w hw
  rw [reading,sub_zero,hw,spread]

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.profile_data
#print axioms StableHeat.Growth.Dyadic.profile_formula
#print axioms StableHeat.Growth.Dyadic.screen_reading
#print axioms StableHeat.Growth.Dyadic.screen_terminal
#print axioms StableHeat.Growth.Dyadic.terminal_formula
#print axioms StableHeat.Growth.Dyadic.screen_start

