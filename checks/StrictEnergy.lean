import checks.StrictLower

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}
open Both Geometric
variable {k B H₀ ε ξ δ : ℝ}

lemma strict_near_far (ha : 1 < a) (hf : Slice f) (hg : Slice g) (he : 0 ≤ ε) :
    (∫ y, Both.energy a f g y) ≤ ε*(Both.cap a*Both.sum f g) +
      ∫ y in farLocations ε f g, Both.density a f g y := by
  have hm : MeasurableSet (farLocations ε f g) :=
    measurableSet_lt (measurable_const.mul (hf.meas.add hg.meas))
      (continuous_abs.measurable.comp (hf.meas.sub hg.meas))
  have hi := (density_budget ha hf hg).scale he
  have hj := (density_budget ha hf hg).int.indicator hm
  rw [← integral_indicator hm]
  refine (integral_mono (energy_integrable ha hf hg) (hi.int.add hj) (fun y => ?_)).trans ?_
  · simp only [Pi.add_apply]
    by_cases hd : y ∈ farLocations ε f g
    · rw [indicator_of_mem hd]
      exact (energy_le ha hf hg y).trans (le_add_of_nonneg_left
        (mul_nonneg he (density_nn _ hf hg _)))
    rw [indicator_of_notMem hd,add_zero]
    have hu : |f y-g y| ≤ ε*(f y+g y) := le_of_not_gt hd
    unfold Both.energy
    split
    · rw [Both.density,mul_left_comm ε]
      exact mul_le_mul_of_nonneg_left ((Jump.coeff_le ha (hf.nn _) (hg.nn _)).trans hu)
        (rpow_nonneg (K1_pos y).le _)
    exact mul_nonneg he (density_nn _ hf hg _)
  rw [integral_add' hi.int hj]
  exact add_le_add hi.le le_rfl

lemma strict_energy_bound (ha : a ∈ Ioo (1:ℝ) 2) (hf : Slice f) (hg : Slice g)
    (he : 0 ≤ ε) (hb : 0 < b) (hm : b ≤ minor f g) :
    Wj a f g ≤ ε*Both.cap a*Both.sum f g^(2-a) +
      (2*b)^(1-a)*(∫ y in farLocations ε f g, Both.density a f g y) := by
  have h₁ := hm.trans (min_le_left _ _)
  have h₂ := hm.trans (min_le_right _ _)
  have ht : 2*b ≤ Both.sum f g := by rw [Both.sum]; linarith
  have hp := (by positivity : 0 < 2*b).trans_le ht
  refine (mul_le_mul_of_nonneg_left (strict_near_far ha.1 hf hg he)
    (rpow_nonneg hp.le (1-a))).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_nonpos (by positivity) ht (sub_nonpos.mpr ha.1.le))
    (integral_nonneg (density_nn _ hf hg)))
  rw [show 2-a = 1-a+1 by ring,rpow_add_one hp.ne']
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.strict_near_far
#print axioms Manuscript.Details.strict_energy_bound
