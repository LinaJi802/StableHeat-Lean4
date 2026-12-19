import checks.MovingEvaluation

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def magnify (a : ℝ) (f : ℝ → ℝ) (t x : ℝ) :=
  exp (p a*t)*functionV a f (exp t-1) (exp (t/2)*x)

theorem magnify_time (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (ht : 0 < t) (x : ℝ) :
    let U := functionV a f (exp t-1)
    let y := exp (t/2)*x
    HasDerivAt (fun s => magnify a f s x)
      (p a*magnify a f t x + exp (p a*t) *
        (((1/2)*lap U y - U y^a)*exp t + deriv U y * (y/2))) t := by
  have hq : 0 < exp t-1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  have H := (Smoothing.absorption hf ha).2
  have h₁ := (hasDerivAt_exp t).sub_const 1
  have h₂ : HasDerivAt (fun s => exp (s/2)*x) (exp (t/2)*x/2) t :=
    ((((hasDerivAt_id' t).div_const 2).exp).mul_const x).congr_deriv (by ring)
  have he := along_curve (U := functionV a f) h₁ h₂ (H.dt _ hq _) (by
    filter_upwards [h₁.continuousAt.eventually (lt_mem_nhds hq)] with s hs
    exact H.dx _ hs) (joint_slope ha hf hq _)
  refine ((((hasDerivAt_id' t).const_mul (p a)).exp).mul he).congr_deriv ?_
  dsimp only [magnify,Heat.reaction]
  ring

lemma magnify_space (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (ht : 0 < t) :
    let U := functionV a f (exp t-1)
    deriv (magnify a f t) = fun x =>
      exp (p a*t) * (deriv U (exp (t/2)*x)*exp (t/2)) := by
  have hq : 0 < exp t-1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  have H := (Smoothing.absorption hf ha).2
  funext x
  have he := ((H.dx _ hq _).hasDerivAt.comp x
    ((hasDerivAt_id' x).const_mul (exp (t/2)))).const_mul (exp (p a*t))
  rw [mul_one] at he
  exact he.deriv

lemma magnify_laplace (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (ht : 0 < t) (x : ℝ) :
    let U := functionV a f (exp t-1)
    lap (magnify a f t) x = exp (p a*t) * lap U (exp (t/2)*x)*exp t := by
  have hq : 0 < exp t-1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  have H := (Smoothing.absorption hf ha).2
  have he := (((H.dxx _ hq _).hasDerivAt.comp x
    ((hasDerivAt_id' x).const_mul (exp (t/2)))).mul_const (exp (t/2))).const_mul (exp (p a*t))
  dsimp only [lap]
  rw [magnify_space ha hf ht]
  refine he.deriv.trans ?_
  have hh : exp (t/2) * exp (t/2) = exp t := by rw [← exp_add,add_halves]
  linear_combination exp (p a*t)*deriv (deriv (functionV a f (exp t-1))) (exp (t/2)*x)*hh

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.magnify_time
#print axioms StableHeat.Growth.Sampling.magnify_space
#print axioms StableHeat.Growth.Sampling.magnify_laplace

