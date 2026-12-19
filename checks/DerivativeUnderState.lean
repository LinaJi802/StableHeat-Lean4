import checks.VariationInitial
import checks.Tilt

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}

theorem Input.obs_derivative (H : Input a L f) (hL : 0 < L) (ht : 0 < t)
    (μ : State) (x : ℝ) :
    HasDerivAt (fun l => obs μ x (Y a l f t)) (obs μ x (B a L f t)) L := by
  let F := fun l => center x (Y a l f t)
  let G := fun l => center x (B a l f t)
  have hi (l) (hl : 0 < l) : Input a l f := ⟨H.ha,hl.le,H.hf⟩
  have hm (l) (hl : 0 < l) : Data (F l) :=
    center_data ⟨(hi l hl).bb ht,(hi l hl).nn ht⟩ x
  have hg : Data (G L) :=
    center_data ⟨H.B_trajectory.bb _ ht,fun y => (H.B_bounds ht y).1⟩ x
  have hs : Ioi (0:ℝ) ∈ 𝓝 L := lt_mem_nhds hL
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (μ := (μ : Measure ℝ)) hs (mem_of_superset hs
      (fun l hl => (hm l hl).meas.aestronglyMeasurable))
    (hm L hL).integrable hg.meas.aestronglyMeasurable
    (ae_of_all _ fun y l hl => ?_) (integrable_const (Form.Z/√t))
    (ae_of_all _ fun y l hl => (hi l hl).differentiate_by_series hl ht (y-x))).2
  have hb := (hi l hl).B_bounds ht (y-x)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ G l y from hb.1)]
  exact hb.2.trans (K_bound ht _)

lemma laplace_bd {m u q : ℝ} (hL : 0 < L) (hm : L/2 < m)
    (hu : 0 ≤ u) (hq : q ∈ Ioc (0:ℝ) 1) :
    ‖-(u * exp (-(m*u)) * q)‖ ≤ 2/L := by
  have h := mul_nonneg hu (exp_pos (-(m*u))).le
  rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h hq.1.le)]
  refine (mul_le_of_le_one_right h hq.2).trans ((le_div_iff₀ hL).mpr ?_)
  have he := (bump_bd (mul_nonneg ((half_pos hL).le.trans hm.le) hu)).2
  unfold bump at he
  nlinarith [mul_le_mul_of_nonneg_right hm.le h]

end StableHeat.Mix

#print axioms StableHeat.Mix.Input.obs_derivative
#print axioms StableHeat.Mix.laplace_bd

