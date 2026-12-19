import checks.LocalWeight

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {M B K m : ℝ} {φ : ℝ → ℝ}
namespace Patch
variable (U : Patch a h M D r x f g)
include U

lemma penalty_le {A : ℝ → ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (hv : Data V) (hA : Measurable A) (hn : ∀ y, 0 ≤ A y)
    (hi : Data (fun y => V y * A y)) (hc : ∀ y, (V y)^a * A y ≤ B) :
    (∫ q, scaledField a V f g A (penalty b D) q ∂marks a) ≤
      M * (B*M + B*M^a*quadConstant a) := by
  have he := penalty_weighted U.scene U.alpha hb hv U.dpos hA hn hi
  have ht : (∫ q, scaledField a V f g A (penalty b D) q ∂marks a) =
      ∫ y, A y * bySite a V f g (penalty b D) y := by
    simpa only [weighted,one_mul] using weighted_eq he 1
  have hQ := quadConstant_nn a
  have hM := U.nonneg
  have hB := (mul_nonneg (rpow_nonneg (hv.nn 0) a) (hn 0)).trans (hc 0)
  rw [ht]
  refine U.mean_le (weighted_integral he) (by positivity) ?_
  filter_upwards [penalty_ae U.scene U.alpha hb hv U.dpos,U.scene.order] with y hy hg
  obtain ⟨h₁,h₂⟩ := U.major V A (hn y) hg hv (hc y)
  refine (mul_le_mul_of_nonneg_left hy.2 (hn y)).trans ?_
  rw [ceiling,mul_add,← mul_assoc,mul_add (f y),← mul_assoc (f y) _ (quadConstant a)]
  exact add_le_add h₂ (mul_le_mul_of_nonneg_right h₁ hQ)

lemma ratio_lower {A : ℝ → ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (hv : Data V) (hA : Measurable A) (hn : ∀ y, 0 ≤ A y)
    (hi : Data (fun y => V y * A y)) (hc : ∀ y, (V y)^a * A y ≤ B) :
    -(M * (B*M + B*M^a*quadConstant a)) ≤
      ∫ q, ratioJump a b D V f g A q ∂marks a := by
  have hj := penalty_regular U.scene U.alpha hb hv U.dpos
  have he := penalty_weighted U.scene U.alpha hb hv U.dpos hA hn hi
  have ht : 0 ≤ ∫ q, field a V f g (penalty b D) q ∂marks a :=
    integral_nonneg_of_ae ((ordered_marks U.scene a).mono fun q hq =>
      (penalty_bound hb.2 U.dpos (bg_nn U.scene hv a _)
        (dx_nn U.scene U.alpha hv hq.1) hq.2.le hb.1).1)
  unfold regular at hj
  rw [ratioJump_eq,integral_sub' (hj.const_mul _) he,integral_const_mul]
  linarith only [mul_nonneg (ratio_nn U.scene hv U.dpos hn) ht,U.penalty_le hb hv hA hn hi hc]

end Patch

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Patch.penalty_le
#print axioms StableHeat.Growth.Sampling.Patch.ratio_lower

