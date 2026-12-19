import checks.TangentEstimate

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The two consequences of (4.12) used in Steps 3 and 5:
coercivity for the logarithm and a linear upper bound for the ratio. -/

structure Confining (a C K : ℝ) : Prop where
  positive : 0 < C
  constant : 0 < K
  lower : ∀ y, exp (y^2/8) ≤ spatial a C y
  force : ∀ y, genF a (spatial a C) y ≤ K - (1/4)*spatial a C y*log (spatial a C y)

theorem confining (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ C K, Confining a C K := by
  obtain ⟨C,hC,K,hK,h⟩ := spatial_test ha
  exact ⟨C,K,hC,hK,fun y => (h y).1,fun y => (h y).2.2⟩

namespace Confining
variable {K : ℝ} (H : Confining a C K)
include H

lemma one (y) : 1 ≤ spatial a C y :=
  (one_le_exp_iff.mpr (by positivity : 0 ≤ y^2/8)).trans (H.lower y)

lemma normalized (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) :
    let φ := spatial a C
    let m := ratio a D r x f g φ
    1 ≤ m ∧ ratio a D r x f g (genF a φ) ≤ K - 1/4*m*log m := by
  have hv := infinite_data ha hr x
  have ht := spatial_data ha H.positive.le hr x
  exact ⟨weighted_one S hv he hD ht (fun y => H.one _),
    weighted_entropy S hv he hD ht (gen_integrable S ha hr H.positive.le x)
      (fun y => H.one _) (fun y => H.force _)⟩

theorem damping (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) (hu : D ≤ 1) :
    let φ := spatial a C
    let m := ratio a D r x f g φ
    let c := (K+ratioConstant a)*(1+J a D r (infiniteTest a r x) f g)
    1 ≤ m ∧ piDrift a b D r x f g φ / m ≤ c - 1/4*log m ∧
      piDrift a b D r x f g φ ≤ c*m := by
  have hd := (gpi S ha hb hr he hD hu H.positive.le).2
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

end Confining

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.confining
#print axioms StableHeat.Growth.Sampling.Confining.normalized
#print axioms StableHeat.Growth.Sampling.Confining.damping

