import checks.WindowTails

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Pathwise inequalities for each localized, discounted ratio. A
decreasing drift suffices for Fatou at the end of the window. -/
open Classical
variable {Y L' j g : ℝ → ℝ} {u M : ℝ}

def testedReduction (C L M T u : ℝ) (Y L' j g : ℝ → ℝ) (t : ℝ) :=
  if gate L T M Y L' u then
    fluctuation (u-L) (min u t) (reduced C (u-L) j L') (reducedDrift C (u-L) j L' g)
  else 0

lemma reduced_bound (hu : l/2+L ≤ u)
    (hg : ∀ᵐ v ∂volume.restrict (Ioc (l/2) T), g v ≤ C*(1+j v)*exp (L' v))
    (ht : t ≤ T) (he : gate L T M Y L' u) :
    reduced C (u-L) j L' (max (u-L) (min u t)) ≤
      exp M + testedReduction C L M T u Y L' j g t := by
  have hs : Ioc (u-L) (min u t) ⊆ Ioc (l/2) T :=
    Ioc_subset_Ioc (by linarith) ((min_le_right _ _).trans ht)
  have hi : (∫ v in Ioc (u-L) (min u t), reducedDrift C (u-L) j L' g v) ≤ 0 :=
    integral_nonpos_of_ae ((ae_restrict_of_ae_restrict_of_subset hs hg).mono fun _ hv =>
      reduction_drift hv _)
  rw [testedReduction,ite_eq_left he,fluctuation,reduction_start]
  linarith only [hi,exp_le_exp.mpr he.2.2]

lemma reduced_nonnegative (hu : l/2+L ≤ u)
    (hg : ∀ᵐ v ∂volume.restrict (Ioc (l/2) T), g v ≤ C*(1+j v)*exp (L' v)) (ht : t ≤ T) (Y M) :
    0 ≤ exp M + testedReduction C L M T u Y L' j g t := by
  by_cases he : gate L T M Y L' u
  · exact le_trans (mul_nonneg (exp_pos _).le (exp_pos _).le) (reduced_bound hu hg ht he)
  rw [testedReduction,ite_eq_right he,add_zero]
  exact (exp_pos _).le

lemma account_upper (hu : l/2+L ≤ u)
    (hg : ∀ᵐ v ∂volume.restrict (Ioc (l/2) T), g v ≤ C*(1+j v)*exp (L' v))
    (hL : 0 ≤ L) (hc : 0 ≤ C) (hb : 1 < b) (Y M a) :
    account a b L M T u Y L' j ≤
      exp (C*price a b) * (exp M + testedReduction C L M T u Y L' j g T) := by
  unfold account
  split
  next he =>
    have ht := reduced_bound hu hg le_rfl he.1
    rw [min_eq_left he.2.1.le,max_eq_right (sub_le_self _ hL)] at ht
    exact (reduction_end hc (price_pos hb _) he.2.2 L').trans
      (mul_le_mul_of_nonneg_left ht (exp_pos _).le)
  exact mul_nonneg (exp_pos _).le (reduced_nonnegative hu hg le_rfl _ _)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.reduced_bound
#print axioms StableHeat.Growth.Sampling.reduced_nonnegative
#print axioms StableHeat.Growth.Sampling.account_upper

