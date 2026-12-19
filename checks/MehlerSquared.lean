import checks.Propagator
import StableHeat.Gap.MehlerKernel

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form
variable {a b c d q r l t s T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {U V : GaussianSpace}

lemma ratio_heat (q b x y) : ratio q b x y = exp (x^2/2) / Z * K b (q*y-x) := by
  have hZ := Z_pos
  rw [ratio,K,sub_eq_add_neg,exp_add,neg_div]
  field_simp

lemma ratio_meas (q b x) : Measurable (ratio q b x) := by
  unfold ratio
  fun_prop

lemma twice_variance (he : q^2 + b = 1) : q^2*b+b = 1-(q^2)^2 := by
  linear_combination (q^2+1)*he

theorem ratio_twice (hb : 0 < b) (he : q^2 + b = 1) (hq : 0 ≤ q) (x z) :
    (∫ y, ratio q b x y * ratio q b z y ∂m) = ratio (q^2) (1-(q^2)^2) z x := by
  have hh := P_scale_space (fun y => K b (y-z)) (sq_nonneg q) b (q*x)
  rw [sqrt_sq hq,P_K (by positivity) hb,twice_variance he,← mul_assoc,← sq] at hh
  have h (z) : ratio q b z = fun y => exp (z^2/2)/Z * K b (q*y-z) :=
    funext fun y => ratio_heat q b z y
  rw [ratio_int hb he (ratio_meas ..),avg,h,P_scale,hh,ratio_heat]

theorem ratio_square (hb : 0 < b) (he : q^2 + b = 1) (hq : 0 ≤ q) (z) :
    normSq (ratio q b z) = ratio (q^2) (1-(q^2)^2) z z := by
  simpa only [normSq,sq] using ratio_twice hb he hq z z

end StableHeat.Gap

#print axioms StableHeat.Gap.ratio_heat
#print axioms StableHeat.Gap.ratio_twice
#print axioms StableHeat.Gap.ratio_square

