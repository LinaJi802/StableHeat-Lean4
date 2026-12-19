import checks.PointError
import StableHeat.Scarce.Limit
import StableHeat.Randomized.Score

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ}

open Selection
open Mix (pulse pulse_pos Bounds grid grid_pos grid_le)
variable {ε k B C : ℝ}
local notation "ρ₀" => ρ a (Lambda a)


lemma difference (a d : ℝ) (μ : State) (hL : 0 ≤ L) (t x) :
    flat a d μ L t x = average a d μ L t x - average a d μ (2*L) t x := by
  have h := test_int a d μ t x (mul_nonneg two_pos.le hL)
  rw [average,average,← integral_sub (test_int a d μ t x hL) h]
  simp only [flat,flicker,mul_assoc]

lemma flat_gap (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hT : T ∈ Ioc (0:ℝ) 1) (hL : 0 ≤ L) (x : ℝ) :
    flat a d μ L T x ≤ transform (diracTest a L T x) μ - transform (infiniteTest a T x) μ +
      mixed a d * (4 * L * Form.Z) := by
  have hL' := mul_nonneg two_pos.le hL
  have h : transform (infiniteTest a T x) μ ≤ transform (diracTest a (2*L) T x) μ := by
    apply exp_le_exp.mpr
    exact neg_le_neg (integral_mono (dirac_data ha hL' hT.1 _).integrable
      (infinite_data ha hT.1 _).integrable (fun y => dirac_le_infinite ha hL' hT.1 y x))
  have h₁ := (point_error ha hd μ hT.1 hL x).1
  have h₂ := (point_error ha hd μ hT.1 hL' x).2
  have hs : √T ≤ 1 := (Real.sqrt_le_one.mpr hT.2)
  have hz := Form.Z_pos
  have hm := mixed_pos ha hd
  have h₃ := mul_le_of_le_one_right (show 0 ≤ mixed a d * (4 * L * Form.Z) by positivity) hs
  rw [difference a d μ hL]
  linarith only [h,h₁,h₂,h₃]

/-- The error is O(d^(2-a)) at each fixed resolution. -/
def residual (a ε d : ℝ) := mixed a d * (4 * pulse a ε * Form.Z)

lemma residual_limit (ha : a ∈ Ioo (1:ℝ) 2) (ε) :
    Tendsto (residual a ε) (𝓝[>] 0) (𝓝 0) := by
  have hr := sub_pos.mpr ha.2
  have ht : Tendsto (fun d : ℝ => d^(2-a)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ContinuousWithinAt,id_eq,zero_rpow hr.ne'] using!
      (continuousAt_id.rpow_const (x := (0:ℝ)) (Or.inr hr.le)).continuousWithinAt
        (s := Ioi 0)
  simpa only [residual,mixed,mul_zero,zero_mul] using!
    (((ht.const_mul (cAlpha a)).mul_const (1/(2-a)+1/(a-1))).mul_const
      (4 * pulse a ε * Form.Z))

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.flat_gap
#print axioms StableHeat.Cut.Laplace.residual_limit

