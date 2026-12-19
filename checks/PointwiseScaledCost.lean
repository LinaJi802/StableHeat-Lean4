import checks.PositiveCost


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

lemma quadratic_mono (hw : 0 ≤ w) (hy : w ≤ y) : quadratic w ≤ quadratic y := by
  have hp := hw.trans hy
  rw [quadratic,quadratic,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ hw hy 2,mul_le_mul_of_nonneg_left hy (mul_nonneg hw hp)]

lemma scaled_rate (ha : a ∈ Ioo (1:ℝ) 2) (hD : 0 < D) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    costRate a D v x ≤ costFactor a * (x/D)^a := by
  have hc := div_nonneg hx hD.le
  rw [←scaled_quad ha hc]
  refine integral_mono_ae (density_int ha hD hv hx) (scaled_quad_int ha hc) ?_
  filter_upwards [Levy.ae_pos a] with z hz
  have hh := boost_bound hD hx hz.le
  exact (mul_le_of_le_one_left (quad_nn hh.1)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv hz.le)))).trans (quadratic_mono hh.1 hh.2)

lemma costFactor_bound (ha : a ∈ Ioo (1:ℝ) 2) : costFactor a ∈ Ioc 0 16 := by
  have he := scaled_quad ha zero_le_one
  rw [one_rpow,mul_one] at he
  refine ⟨costFactor_pos ha,he.symm.le.trans ?_⟩
  have hi := integral_mono_ae (scaled_quad_int ha zero_le_one)
    ((Ito.κ_int ha zero_le_one).const_mul 16) ((Levy.ae_pos a).mono fun _ hz =>
      (quad_cost (mul_nonneg zero_le_one hz.le)).1.trans (Ito.cost_κ (mul_nonneg zero_le_one hz.le)))
  simp only [κ] at hi
  rw [integral_const_mul, Levy.laplace ha zero_le_one,one_rpow,mul_one] at hi
  exact hi

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.quadratic_mono
#print axioms StableHeat.Growth.Sampling.scaled_rate
#print axioms StableHeat.Growth.Sampling.costFactor_bound

