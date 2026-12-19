import checks.ScaledStates

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


/-- Heat equation with backward absorption at every interior point. -/
lemma cone_derivative (ha : a ∈ Ioo (1:ℝ) 2) (hs : s < T) (x y : ℝ) :
    HasDerivAt (fun v => cone a T x v y)
      (cone a T x s y ^ a - (1/2) * lap (cone a T x s) y) s := by
  have hr := sub_pos.mpr hs
  have hf := (spectral.1 a ha).smooth
  have he := time_zoom (hf.differentiable (by norm_num)) hr a x y
  have hu := heat_zoom hf hr a x y
  have hn := ((spectral.1 a ha).positive (coord (T-s) x y)).le
  rw [profile_move ha,damp,show 1/p a = a-1 by simp [p],← rpow_split ha.1 hn] at hu
  change HasDerivAt (fun v => zoom a (T-v) x (StableHeat.F a) y)
    ((zoom a (T-s) x (StableHeat.F a) y)^a -
      (1/2) * deriv (deriv (zoom a (T-s) x (StableHeat.F a))) y) s
  rw [power_zoom ha.1 hr hn,← hu,rpow_neg hr.le,rpow_add_one hr.ne']
  have hh := rpow_pos_of_pos hr (p a)
  convert he.deriv.symm ▸ he using 1
  field_simp
  ring

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.cone_derivative

