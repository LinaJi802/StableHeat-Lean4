import checks.TangentTruncation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Tangent

lemma continuous (b : ℝ) : Continuous (trunc b) := by
  refine Real.continuous_mul_log.if_le
    (show Continuous (fun x : ℝ => (b+1)*x-exp b) by fun_prop)
    continuous_id continuous_const ?_
  intro x hx
  change x = exp b at hx
  rw [hx,log_exp]
  ring

lemma contact (b : ℝ) (hx : 0 < x) :
    ∃ k ≤ b, trunc b x = (k+1)*x - exp k := by
  unfold trunc
  split
  · rename_i h
    refine ⟨log x,(log_le_iff_le_exp hx).mpr h,?_⟩
    rw [exp_log hx]; ring
  exact ⟨b,le_rfl,rfl⟩

lemma convex (b : ℝ) : ConvexOn ℝ (Ici (0:ℝ)) (trunc b) := by
  refine ⟨convex_Ici 0,?_⟩
  intro x hx y hy a c ha hc he
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  simp only [smul_eq_mul]
  rcases (add_nonneg (mul_nonneg ha hx) (mul_nonneg hc hy)).eq_or_lt with hz|hz
  · have h₀ : a*x = 0 := by linarith [mul_nonneg ha hx,mul_nonneg hc hy]
    have h₁ : c*y = 0 := by linarith [h₀]
    rw [← hz]
    rcases mul_eq_zero.mp h₀ with h|h <;>
      rcases mul_eq_zero.mp h₁ with j|j <;> simp [h,j]
  obtain ⟨k,hk,ht⟩ := contact b hz
  rw [ht]
  linarith only [mul_le_mul_of_nonneg_left (support hk hx) ha,
    mul_le_mul_of_nonneg_left (support hk hy) hc,congrArg (fun z => z * exp k) he]

lemma after (hk : k ≤ b) (hx : exp k ≤ x) :
    k*x ≤ trunc b x := by linarith only [hx,support hk ((exp_pos k).le.trans hx)]

lemma abs_bound (hb : 0 ≤ b) (hx : 0 ≤ x) :
    |trunc b x| ≤ (b+1)*x + 1/exp 1 := by
  have hi := (upper b hx).trans (mul_le_mul_of_nonneg_left (min_le_left ..) hx)
  have hn := mul_nonneg (add_nonneg hb zero_le_one) hx
  have he : 0 ≤ 1 / exp 1 := by positivity
  have hl := lower hb hx
  rw [neg_div] at hl
  exact abs_le.mpr ⟨by linarith only [hl,hn],by linarith only [hi,he]⟩

end Tangent

end StableHeat.Growth

#print axioms StableHeat.Growth.Tangent.continuous
#print axioms StableHeat.Growth.Tangent.convex
#print axioms StableHeat.Growth.Tangent.after
#print axioms StableHeat.Growth.Tangent.abs_bound

