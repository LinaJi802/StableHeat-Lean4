import StableHeat.Roll.Effort

/-! The total loss of the raised weight under a single small-gap or large-penalty condition. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {J : Ω × ℝ → ℝ}


namespace Switch
variable (U : Switch H s t δ L r F B K)
local notation "m₀" => margin δ F X Y s
local notation "J₇" => cost a (7/8) δ F u u'
local notation "J₄" => cost a (1/2) δ F u u'
local notation "B₇" => roll B (7/8) 1 L r s J₇ m₀
local notation "B₄" => roll B (1/2) 2 L r s J₇ m₀
local notation "K₇" => due K J₇ J₇ 1 L s
local notation "K₄" => due K J₄ J₇ 2 L s
include U


lemma loss (hn : 0 ≤ n) (hl : L = level n)
    (h : ∀ᵐ w ∂clock P s t, size δ F u u' w ≤ exp (59/50*n)*r ∨ J₇ w ≤ K w)
    (hi : Budget (clock P s t) (fun w => holding B δ 1 F F u u' w * K w) C) :
    (∫ w, holding B₇ δ (7/8) F F u u' w * K₇ w ∂clock P s t) ≤
      2*exp (n/3)*C + 52*exp (-n/200)*expected P B δ 1 F F X Y s := by
  subst L
  have hu := (hi.scale (show 0 ≤ 2*exp (n/3) by positivity)).add
    (U.bound4.scale (show 0 ≤ 52*exp (-n/200) by positivity))
  refine (integral_mono_ae U.main.budget.int hu.int ?_).trans hu.le
  filter_upwards [U.conditions,U.meter.nn,U.old.debit,U.reserve,h] with w hw hj hk hi hc
  have hh := chip_loss hw.1 hw.2.1 hn hj hk hi (r := r)
    (fun he => hc.imp_left fun hx => hx.trans (mul_le_mul_of_nonneg_left he (exp_pos _).le))
      (accumulated s (cost a (7/8) δ F u u') w)
  have he : due K (cost a (7/8) δ F u u') (cost a (7/8) δ F u u') 1 (level n) s w =
      K w + drag (level n) (accumulated s (cost a (7/8) δ F u u') w) * cost a (7/8) δ F u u' w := by
    unfold due reprieve leak
    ring
  rw [he,rolled,ready,rolled]
  linarith only [mul_le_mul_of_nonneg_left hh hw.2.2]

lemma early (hn : 0 ≤ n) (hl : L = level n)
    (h : ∀ᵐ w ∂clock P s t, size δ F u u' w ≤ exp (59/50*n)*r ∨ J₇ w ≤ K w)
    (hi : Budget (clock P s t) (fun w => holding B δ 1 F F u u' w * K w)
      ((exp (-n))^(9/25:ℝ)*C))
    (he : C ≤ D) (hu : expected P B δ 1 F F X Y s ≤ D) :
    (∫ w, holding B₇ δ (7/8) F F u u' w * K₇ w ∂clock P s t) ≤
      54 * exp (-n/200)*D := by
  have hD := (U.old.exp_nn ⟨le_rfl,U.old.le⟩).trans hu
  have hh := U.loss hn hl h hi
  rw [← mul_assoc (2*_) _ C] at hh
  refine hh.trans ?_
  rw [mul_assoc 2,← exp_mul,← exp_add]
  have hc := mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (show n/3 + -n * (9/25) ≤ -n/200 by linarith)) hD
  linarith only [hc,mul_le_mul_of_nonneg_left he (exp_pos (n/3 + -n*(9/25))).le,
    mul_le_mul_of_nonneg_left hu (exp_pos (-n/200)).le]

end Switch
end StableHeat.Growth
