import checks.SpatialEntropy

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! f₀ need not be bounded. The quantity F^α f₀² has Gaussian
decay with rate 1/(2p), sufficient for the marked square integral. -/
variable {A : ℝ → ℝ}

lemma square_decay (ha : a ∈ Ioo (1:ℝ) 2) (C y : ℝ) :
    (StableHeat.F a y)^a * (spatial a C y)^2 ≤
    C^2*((γ a)^p a)^(a-2)*exp (-(y^2)/(2*p a)) := by
  have hp := zero_lt_one.trans (one_lt_p ha)
  have hg := gamma_pos ha
  have hF := (spectral.1 a ha).positive y
  have h₁ := rpow_le_rpow_of_nonpos (by positivity) ((spectral.1 a ha).lower_bound y)
    (sub_nonpos.mpr ha.2.le)
  rw [mul_rpow (by positivity) (by positivity),← exp_mul] at h₁
  have h₂ : (StableHeat.F a y)^a * (spatial a C y)^2 =
      C^2 * (StableHeat.F a y)^(a-2) * (bell y)^2 := by
    rw [spatial,div_pow,mul_pow,rpow_sub hF,rpow_two]
    ring
  rw [h₂]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (sq_nonneg C)) (sq_nonneg (bell y))).trans_eq ?_
  rw [bell,sq (exp _),← exp_add,mul_assoc,mul_assoc,← exp_add,mul_assoc]
  have he : -(y^2)/(2*p a) = -(y^2)/2*(a-2)+(-(y^2)/4+ -(y^2)/4) := by
    nth_rw 1 [show -(y^2)/(2*p a) = (-(y^2)/2)*(1/p a) by ring]
    rw [p_recip]
    ring
  rw [he]

lemma square_profile (ha : a ∈ Ioo (1:ℝ) 2) (C) :
    Data (fun y => (StableHeat.F a y)^a * (spatial a C y)^2) := by
  have hp := zero_lt_one.trans (one_lt_p ha)
  have hg := gamma_pos ha
  have hn (y) := mul_nonneg (rpow_nonneg ((spectral.1 a ha).positive y).le a)
    (sq_nonneg (spatial a C y))
  refine ⟨BB.of_nonneg (((Both.F_bb ha).meas.pow_const a).mul
    ((spatial_smooth ha C).continuous.measurable.pow_const 2)) hn
    (C := C^2*((γ a)^p a)^(a-2)) ?_,hn⟩
  intro y
  exact (square_decay ha C y).trans (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y))
      (by positivity))))

lemma square_zoom (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (x C) :
    Data (fun y => (infiniteTest a r x y)^a * (centered r x (spatial a C) y)^2) := by
  let T := fun y => (StableHeat.F a y)^a * (spatial a C y)^2
  have hh : Data (fun y => T (coord r x y)) := by
    have hT := square_profile ha C
    obtain ⟨K,hK⟩ := hT.bound
    exact ⟨⟨hT.meas.comp (show Measurable (coord r x) by unfold coord; fun_prop),K,
      fun _ => hK _⟩,fun _ => hT.nn _⟩
  have he : (fun y => (infiniteTest a r x y)^a * (centered r x (spatial a C) y)^2) =
      fun y => (r^(-p a))^a * T (coord r x y) := by
    funext y
    rw [infiniteTest,mul_rpow (by positivity) ((spectral.1 a ha).positive _).le,mul_assoc]
    rfl
  rw [he]
  exact hh.scale (by positivity)

lemma star_weight (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) (hA : Measurable A) (hn : ∀ y, 0 ≤ A y)
    (hi : Data (fun y => (V y)^a * A y)) :
    Integrable (fun y => A y * star a D V f g y) := by
  have hk := ((excess_int S hi).1.div_const (D^a))
  refine hk.mono' (hA.aestronglyMeasurable.mul (star_int S ha hv hD).aestronglyMeasurable) ?_
  filter_upwards [S.order] with y hy
  have hp := dx_nn S ha hv hy
  have hn' : 0 ≤ star a D V f g y := rpow_nonneg (div_nonneg hp hD.le) a
  rw [Real.norm_of_nonneg (mul_nonneg (hn y) hn'),star,div_rpow hp hD.le,← mul_div_assoc,
    excess,mul_left_comm,mul_comm ((V y)^a)]
  refine div_le_div_of_nonneg_right ?_ (rpow_nonneg hD.le _)
  exact (mul_le_mul_of_nonneg_left (dx_bound ha.1 (S.low.nn y) hy (hv.nn y)) (hn y)).trans_eq
    (by ring)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.square_decay
#print axioms StableHeat.Growth.Sampling.square_profile
#print axioms StableHeat.Growth.Sampling.square_zoom
#print axioms StableHeat.Growth.Sampling.star_weight

