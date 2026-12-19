import checks.Excursion
import checks.TerminalTransport
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Tangent

/-- Tangent extension of the entropy used before (4.4), with cutoff exp b. -/
def trunc (b x : ℝ) : ℝ :=
  if x ≤ exp b then x * log x else (b+1)*x - exp b

@[simp] lemma zero (b) : trunc b 0 = 0 := by
  simp [trunc,(exp_pos b).le]

lemma tangent (b : ℝ) :
    HasDerivAt (fun x : ℝ => x * log x) (b+1) (exp b) ∧
      ∀ x ≥ exp b, trunc b x = exp b * log (exp b) + (b+1)*(x-exp b) := by
  constructor
  · simpa only [log_exp] using Real.hasDerivAt_mul_log (exp_pos b).ne'
  intro x hx
  rw [log_exp,trunc]
  split
  · rename_i h
    rw [h.antisymm hx,log_exp]; ring
  ring

lemma upper (b) (hx : 0 ≤ x) :
    trunc b x ≤ x * min (b+1) (log x) := by
  unfold trunc
  split
  · rename_i h
    rcases hx.eq_or_lt with hz|hz
    · simp [← hz]
    rw [min_eq_right ((log_le_iff_le_exp hz).mpr h |>.trans (le_add_of_nonneg_right zero_le_one))]
  simpa only [capped,div_one,mul_one] using cap_tangent (le_refl (b+1)) zero_lt_one hx

lemma support (hk : k ≤ b) (hx : 0 ≤ x) :
    (k+1)*x-exp k ≤ trunc b x := by
  have rule {z : ℝ} (hz : 0 ≤ z) : (k+1)*z-exp k ≤ z*log z := by
    have ht := cap_tangent (le_refl (k+1)) zero_lt_one hz
    simp only [capped,mul_one,div_one] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hz)
  unfold trunc
  split
  · exact rule hx
  rename_i h
  have ha := rule (exp_pos b).le
  rw [log_exp] at ha
  linarith only [ha,mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr (le_of_not_ge h))]

lemma lower (hb : 0 ≤ b) (hx : 0 ≤ x) :
    -1/exp 1 ≤ trunc b x := by
  simpa only [neg_add_cancel,zero_mul,zero_sub,exp_neg,neg_div,one_div]
    using support ((neg_nonpos.mpr zero_le_one).trans hb) hx

end Tangent

end StableHeat.Growth

#print axioms StableHeat.Growth.Tangent.tangent
#print axioms StableHeat.Growth.Tangent.upper
#print axioms StableHeat.Growth.Tangent.support
#print axioms StableHeat.Growth.Tangent.lower

