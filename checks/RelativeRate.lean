import checks.SurchargeWeight

/-! Integrate the extra intensity first in the stable mark, then in
space. Normalization by the full spread removes the singular factor. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


theorem surcharge_bound (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hw : Data W) (h : ∀ y, V y ≤ W y)
    (he : D = spread V f g) (hD : 0 < D) (hc : ∀ y, W y ^ (a-1) - V y ^ (a-1) ≤ C) :
    Integrable (surcharge a D V W f g) (marks a) ∧
      (∫ q, surcharge a D V W f g q ∂marks a) ∈ Icc 0 C := by
  obtain ⟨hi,heq,hu⟩ := linear_surcharge_mean S ha hv hw h he hD hc
  have hn : ∀ᵐ q ∂marks a,
      surcharge a D V W f g q ∈ Icc 0 (linearSurcharge a D V W f g q) := by
    filter_upwards [ordered_marks S a] with q hq
    exact extra_major hD (dx_nn S ha hv hq.1)
      (mul_le_mul_of_nonneg_right (h q.1) (root_nonneg a (S.low.nn q.1))) hq.2.le
  have hj : Integrable (surcharge a D V W f g) (marks a) := by
    apply hi.mono' (surcharge_meas S hv hw a D).aestronglyMeasurable
    filter_upwards [hn] with q hq
    rw [Real.norm_of_nonneg hq.1]
    exact hq.2
  exact ⟨hj,integral_nonneg_of_ae (hn.mono fun _ h => h.1),
    (integral_mono_ae hj hi (hn.mono fun _ h => h.2)).trans (heq.le.trans hu)⟩

def levyTest (v _x z : ℝ) := κ (v*z)

lemma levy_int (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V) :
    regular a V f g levyTest ∧ (∫ q, field a V f g levyTest q ∂marks a) = pair g (source a V) := by
  have hp := zero_le_one.trans ha.1.le
  have he (y) : bySite a V f g levyTest y = g y * source a V y :=
    (Levy.laplace ha (bg_nn S hv a y)).trans (bg_power S ha hv y)
  have hi : regular a V f g levyTest := by
    refine of_bound (mark_field S hv a ?_) (S.low.integral (power_data hv hp).toBB) ?_
    · unfold levyTest κ; fun_prop
    filter_upwards with y
    refine ⟨?_,?_,(he y).le⟩
    · simp only [field,levyTest]
      exact Ito.κ_int ha (bg_nn S hv a y)
    simp only [field,levyTest]
    exact ae_of_all _ fun z => κ_nn (bg a V g y*z)
  refine ⟨hi,?_⟩
  rw [marks,integral_prod _ hi,pair]
  change (∫ y, bySite a V f g levyTest y) = ∫ y, g y*source a V y
  exact integral_congr_ae (ae_of_all _ he)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.surcharge_bound
#print axioms StableHeat.Growth.Sampling.levy_int
