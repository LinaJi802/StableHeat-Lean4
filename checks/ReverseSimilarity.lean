import checks.SimilarityEquation

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


theorem moving_heat_chain (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) (hd : 0 < δ)
    (hh : 0 < h) (hr : h < T-s) (x y) :
    let θ := log ((T-s)/h)
    let ξ := coord (T-s) x y
    let W := enlarged a b δ
    let B := fun z => moving a b δ (log ((T-z)/h)) (T-z) x
    let A := (T-s)^(-p a-1)*(move a (W θ) ξ - deriv (fun v => W v ξ) θ)
    deriv (fun z => B z y) s + (1/2)*deriv (deriv (B s)) y = A ∧ A = B s y ^ a := by
  have ht := Real.log_pos ((one_lt_div hh).mpr hr)
  have hr' := hh.trans hr
  have he := (enlarged_equation ha hb.le hd ht (coord (T-s) x y)).deriv
  have hu := (enlarged_data ha hb hd (log ((T-s)/h))).nn (coord (T-s) x y)
  dsimp only
  rw [moving_heat ha hb.le hd hh hr,he,sub_sub_cancel]
  dsimp only [moving]
  rw [power_zoom ha.1 hr' hu,rpow_sub_one hr'.ne']
  exact ⟨rfl,rfl⟩

theorem moving_laplace (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hb : 0 < b) (hd : 0 < δ) (hr : 0 < r) (t x) :
    hValue (infiniteTest a r x) (moving a b δ t r x) g =
      exp (-bar a r x g (fun y => enlarged a b δ t y - StableHeat.F a y)) := by
  have h₁ := S.low.integral (zoom_data (enlarged_data ha hb hd t) hr a x).toBB
  have h₂ := S.low.integral (infinite_data ha hr x).toBB
  rw [hValue,bar,pair,pair,pair,moving,← integral_sub h₁ h₂]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [zoom,infiniteTest,coord]
  ring

theorem rate_formula (a C b t) :
    lossRate a C b t = (8/9)*p a*C*b^(1/p a)*exp t /
      (1+C*b^(1/p a)*(exp t-1)) := by
  unfold lossRate ceilingRate denom
  ring

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.moving_heat_chain
#print axioms StableHeat.Growth.Sampling.moving_laplace
#print axioms StableHeat.Growth.Sampling.rate_formula

