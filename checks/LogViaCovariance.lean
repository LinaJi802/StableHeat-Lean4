import checks.DriftViaCovariance
import checks.LogSpatialDrift

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


variable {K : ℝ}

theorem Confining.covariance_damping (H : Confining a C K)
    (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) (hu : D ≤ 1) :
    let φ := spatial a C
    let m := ratio a D r x f g φ
    let c := (K+ratioConstant a)*(1+J a D r (infiniteTest a r x) f g)
    1 ≤ m ∧ piDrift a b D r x f g φ / m ≤ c - 1/4*log m ∧
      piDrift a b D r x f g φ ≤ c*m := by
  have hd := (gpi_by_covariance S ha hb hr he hD hu H.positive.le).2
  obtain ⟨h₁,h₂⟩ := H.normalized S ha hr he hD
  let m := ratio a D r x f g (spatial a C)
  let j := J a D r (infiniteTest a r x) f g
  let c := (K+ratioConstant a)*(1+j)
  have hm : 0 < m := zero_lt_one.trans_le h₁
  have hj : 0 ≤ j := J_nn S ha (infinite_data ha hr x) hD hr.le
  have h₃ : K ≤ K*((1+j)*m) :=
    le_mul_of_one_le_right H.constant.le (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right hj) h₁)
  have he' : piDrift a b D r x f g (spatial a C) / m ≤ c - 1/4*log m := by
    rw [div_le_iff₀ hm]
    unfold c m j at *
    linarith only [hd,h₂,h₃]
  exact ⟨h₁,he',(div_le_iff₀ hm).mp (he'.trans
    (sub_le_self _ (mul_nonneg (by norm_num) (log_nonneg h₁))))⟩

theorem Confining.log_by_covariance (H : Confining a C K)
    (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) (hu : D ≤ 1) :
    let φ := spatial a C
    let m := ratio a D r x f g φ
    0 ≤ log m ∧ logPiDrift a b D r x f g φ ≤
      (K+ratioConstant a)*(1+J a D r (infiniteTest a r x) f g) - 1/4*log m := by
  have h₁ := H.covariance_damping S ha hb hr he hD hu
  have h₂ := (H.moments S ha hb hr he hD).2.2.2.1
  exact ⟨log_nonneg h₁.1,(sub_le_self _ (mul_nonneg hr.le h₂)).trans h₁.2.1⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Confining.covariance_damping
#print axioms StableHeat.Growth.Sampling.Confining.log_by_covariance

