import StableHeat.Capital.Log

/-! The second-moment condition of Lemma 4.1 implies the Gaussian window condition. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}


def second (μ η : State) (m₀ R : ℝ) : Prop :=
  Integrable (fun y => y^2) ((μ : Measure ℝ) - (η : Measure ℝ)) ∧
    (∫ y, y^2 ∂((μ : Measure ℝ) - (η : Measure ℝ))) ≤ R*m₀

lemma second_near (h : second μ η m₀ R) (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ))
    (he : mass μ-mass η = m₀) :
    m₀/exp (2*R) ≤ difference μ η (window 2 1 0) := by
  let q := (μ : Measure ℝ) - (η : Measure ℝ)
  have hq : (∫ _ : ℝ, (1:ℝ) ∂q) = m₀ := by
    rw [← difference_integral ho (BB.const (1:ℝ)),difference,eval_one,eval_one,he]
  have hi := window_data (by norm_num : (0:ℝ) ≤ 2) 1 0
  have hh := (integrable_const (μ := q) (1:ℝ)).const_mul (1+2*R)
  rw [difference_integral ho hi.toBB,div_le_iff₀' (exp_pos _),← integral_const_mul]
  have hw := h.1.const_mul 2
  refine le_trans ?_ (integral_mono (hh.sub hw)
    ((hi.integrable (μ := q)).const_mul (exp (2*R))) ?_)
  · rw [integral_sub' hh hw,integral_const_mul,integral_const_mul,hq]
    linarith only [h.2]
  · intro y
    simp only [Pi.sub_apply,window,sub_zero,sqrt_one,div_one,← exp_add]
    linarith only [add_one_le_exp (2*R + -2*y^2)]

namespace Share
variable (q₀ : Share H m₀)
include q₀

lemma prepared (hr : 0 < R) (h : second μ η m₀ R)
    (he : eval η (window (1/32) 1 0) ≤ R) :
    Launch H (max R (exp (2*R))) 0 1 0 m₀ 1 := by
  refine ⟨lt_max_of_lt_left hr,le_rfl,by norm_num,Stake.oneStake _ _ _,?_⟩
  filter_upwards [H.high.initial,H.low.initial,H.order] with ω hu hv ho
  have hh := ho 0 ⟨le_rfl,zero_le_one⟩
  rw [hu,hv] at hh
  rw [hu,hv]
  intro _
  constructor
  · rw [one_rpow,mul_one,q₀.init]; linarith [q₀.positive]
  · rw [one_rpow,mul_one]
    exact (div_le_div_of_nonneg_left q₀.positive.le (exp_pos _) (le_max_right _ _)).trans
      (second_near h hh q₀.init)
  · rw [one_rpow,mul_one]; exact he.trans (le_max_left _ _)

end Share
end StableHeat.Growth
