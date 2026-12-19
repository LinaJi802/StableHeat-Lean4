import checks.GapOptional
import checks.ClockMarks

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


lemma physical_mark (a x y V z : ℝ) (hD : 0 < D) :
    let v := y^(1/a)*z*V
    let l := (x^(1/a)-y^(1/a))*z*V/D
    let w := (1-exp (-(D*l)))/(exp D-1)
    v = base a y V*z ∧ l = offset a x y V/D*z ∧ w = boost D (offset a x y V) z := by
  dsimp only
  unfold base offset root boost
  refine ⟨by ring,by ring,?_⟩
  rw [mul_div_cancel₀ _ hD.ne']
  ring_nf

lemma two_costs (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V)
    (hD : 0 < D) (hr : 0 ≤ r) :
    J a D r V f g =
      (∫ q, exp (-(bg a V g q.1*q.2)) *
        (boost D (dx a V f g q.1) q.2)^2 / (1+boost D (dx a V f g q.1) q.2) ∂dI a r) ∧
    Istar a D r V f g = r * ∫ y, (((f y)^(1/a)-(g y)^(1/a))*V y/D)^a := by
  constructor
  · rw [← full_cost S ha hv hD,← full_integral hr]
    apply integral_congr_ae
    filter_upwards with q
    rw [field,density,quadratic,← mul_div_assoc]
  rw [Istar]
  refine congrArg (r * ·) (integral_congr_ae (ae_of_all _ fun y => ?_))
  rw [star,dx,offset,mul_comm (V y)]
  rfl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.physical_mark
#print axioms StableHeat.Growth.Sampling.two_costs

