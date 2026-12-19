import StableHeat.Transform.Uniform

/-! The probability tilted by the density at a point. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}


def weightAt (a ε : ℝ) (u : Density Ω) (t x : ℝ) (ω : Ω) := tilt a ε (u t ω x)
def total (P : Measure Ω) (a ε : ℝ) (u : Density Ω) (t x : ℝ) :=
  ∫ ω, weightAt a ε u t x ω ∂P
def biased (P : Measure Ω) (a ε : ℝ) (u : Density Ω) (t x : ℝ) :=
  P.withDensity fun ω => ENNReal.ofReal (weightAt a ε u t x ω / total P a ε u t x)
def variableZ (X : Path Ω) (t x : ℝ) (f : ℝ → ℝ) (ω : Ω) := Z (X t ω) x f

lemma amount_zero (P : Measure Ω) (X : Path Ω) (a ε) (u : Density Ω) (t x) :
    amount P a ε u X t x zero = total P a ε u t x := by
  simp [amount,weightedZ,total,weightAt]

structure Spot {a : ℝ} {P : Measure Ω} {ℱ : Filtration ℝ m}
    (N : Noise a P ℱ) (μ : State) (X : Path Ω) (u : Density Ω) (ε t x : ℝ) : Prop where
  S : Solution N μ X u
  ha : a ∈ Ioo (1:ℝ) 2
  hd : DensityPoint P X u t x
  ht : t ∈ Icc (1:ℝ) 2
  hx : |x| ≤ 1
  he : ε ∈ Ioc (0:ℝ) 1
  pos : 0 < total P a ε u t x

namespace Constants
variable (K : Constants a μ R)

lemma total_bounds (S : Solution N μ X u) (hd : DensityPoint P X u t x)
    (ht : t ∈ Icc (1:ℝ) 2) (hx : |x| ≤ 1) (hε : ε ∈ Ioc (0:ℝ) 1) :
    total P a ε u t x ∈ Icc (ε^ρ a (Lambda a)*K.lo) (ε^ρ a (Lambda a)*K.hi) := by
  rw [← amount_zero P X]
  exact K.normal S hd ht hx hε

include K in
lemma spot (S : Solution N μ X u) (hd : DensityPoint P X u t x)
    (ht : t ∈ Icc (1:ℝ) 2) (hx : |x| ≤ 1) (hε : ε ∈ Ioc (0:ℝ) 1) :
    Spot N μ X u ε t x :=
  ⟨S,K.ha,hd,ht,hx,hε,(mul_pos (rpow_pos_of_pos hε.1 _) K.hlo).trans_le
    (K.total_bounds S hd ht hx hε).1⟩

end Constants

namespace Spot
variable (H : Spot N μ X u ε t x)
include H

omit [IsProbabilityMeasure P] in
lemma bound (ω) : weightAt a ε u t x ω ∈ Icc (0:ℝ) 1 :=
  tilt_bd _ H.he.1 (H.S.nonneg _ _ _)
omit [IsProbabilityMeasure P] in
lemma weight_meas : Measurable (weightAt a ε u t x) := by
  have hm := H.S.predictable.sample t x
  unfold weightAt tilt bump; fun_prop
lemma weight_int : Integrable (weightAt a ε u t x) P :=
  Integrable.of_bound H.weight_meas.aestronglyMeasurable 1 (.of_forall fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (H.bound ω).1]; exact (H.bound _).2)
omit [IsProbabilityMeasure P] in
lemma density (ω) :
    0 ≤ weightAt a ε u t x ω / total P a ε u t x := div_nonneg (H.bound _).1 H.pos.le

lemma prob : IsProbabilityMeasure (biased P a ε u t x) := by
  constructor
  rw [biased,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (H.weight_int.div_const _) (ae_of_all _ H.density),
    integral_div]
  change ENNReal.ofReal (total P a ε u t x / total P a ε u t x) = 1
  rw [div_self H.pos.ne',ENNReal.ofReal_one]

omit [IsProbabilityMeasure P] in
lemma expect (F : Ω → ℝ) :
    (∫ ω, F ω ∂biased P a ε u t x) =
    (∫ ω, weightAt a ε u t x ω * F ω ∂P) / total P a ε u t x := by
  rw [biased,integral_withDensity_eq_integral_toReal_smul
    (H.weight_meas.div_const _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with ω
  rw [smul_eq_mul,ENNReal.toReal_ofReal (H.density ω),div_mul_eq_mul_div]

lemma event {A : Set Ω} (hA : MeasurableSet A) :
    (biased P a ε u t x).real A =
      (∫ ω in A, weightAt a ε u t x ω ∂P) / total P a ε u t x := by
  have hp := H.prob
  have he := H.expect (A.indicator (fun _ => 1))
  rw [integral_indicator hA,setIntegral_const,smul_eq_mul,mul_one] at he
  rw [he,← integral_indicator hA]
  congr 1
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hw : ω ∈ A <;> simp [hw]

lemma back {A : Set Ω} (hA : MeasurableSet A) :
    (biased P a ε u t x).real A * total P a ε u t x ≤ P.real A := by
  rw [H.event hA,div_mul_cancel₀ _ H.pos.ne']
  have he := integral_mono H.weight_int.integrableOn (integrable_const (1:ℝ))
    (fun ω => (H.bound ω).2) (μ := P.restrict A)
  simpa using he

lemma variable_int (hf : Data f) :
    Integrable (variableZ X t x f) (biased P a ε u t x) := by
  have hp := H.prob
  exact Integrable.of_bound (regular_Z H.S H.hd.1.le hf x).aestronglyMeasurable 1
    (.of_forall fun ω => transform_bound (center_data hf x).nn _)

omit [IsProbabilityMeasure P] in
lemma Z_expect (f) :
    (∫ ω, variableZ X t x f ω ∂biased P a ε u t x) =
      amount P a ε u X t x f / total P a ε u t x :=
  H.expect _

omit [IsProbabilityMeasure P] in
lemma Z_product (hf : Data f) (hg : Data g) :
    (∫ ω, variableZ X t x f ω * variableZ X t x g ω ∂biased P a ε u t x) =
      amount P a ε u X t x (fun y => g y + f y) / total P a ε u t x := by
  rw [← H.Z_expect]
  apply integral_congr_ae
  filter_upwards with ω
  rw [variableZ,variableZ,variableZ,Z_add _ _ hg hf,mul_comm]

end Spot
end StableHeat.Mix
