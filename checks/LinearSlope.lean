import checks.SpatialBound

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE (Field lap Test mollify smoothen Lap eta eta_one eta_limit eta_test)
variable {U V : SpaceTime}

lemma control_mul (hu : Controlled u) (hv : Controlled v) :
    Controlled (fun t x => u t x * v t x) := by
  refine ⟨hu.meas.mul hv.meas,fun T hT => ?_⟩
  obtain ⟨A,hA,ha⟩ := hu.bound T hT
  obtain ⟨B,hB,hb⟩ := hv.bound T hT
  refine ⟨A*B,by positivity,fun t ht x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha _ ht x) (hb _ ht x) (abs_nonneg _) hA

lemma control_const (c : ℝ) : Controlled (fun _ _ => c) :=
  ⟨measurable_const,fun _ _ => ⟨|c|,abs_nonneg _,fun _ _ _ => le_rfl⟩⟩

lemma control_add (hu : Controlled u) (hv : Controlled v) :
    Controlled (fun t x => u t x + v t x) := by
  refine ⟨hu.meas.add hv.meas,fun T hT => ?_⟩
  obtain ⟨A,hA,ha⟩ := hu.bound T hT
  obtain ⟨B,hB,hb⟩ := hv.bound T hT
  exact ⟨A+B,by positivity,fun t ht x =>
    (abs_add_le _ _).trans (add_le_add (ha _ ht x) (hb _ ht x))⟩

def linearSlope (a : ℝ) (u v U V : SpaceTime) (t x : ℝ) :=
  a * u t x ^ (a-1) * ((a-1) * (v t x / u t x) * U t x + V t x)

lemma linear_deriv (hd : SpatialDerivative u U) (he : SpatialDerivative v V)
    (h : 0 < u t x) (a) :
    HasDerivAt (linearSource a u v t) (linearSlope a u v U V t x) x := by
  have hp := (hasDerivAt_rpow_const (p := a-1) (Or.inl h.ne')).comp x (hd.dx t x)
  apply ((hp.const_mul a).mul (he.dx t x)).congr_deriv
  simp only [Function.comp_apply,linearSlope,rpow_sub_one h.ne']
  ring

end StableHeat.Mix

#print axioms StableHeat.Mix.control_mul
#print axioms StableHeat.Mix.linear_deriv

