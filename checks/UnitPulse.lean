import checks.FeeRate

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {R R' : Ω × ℝ → ℝ} {Φ Ψ : Ω → ℝ}

/-- A convenient way to write a pure time drift on the product clock. -/
def unitPulse (q : ℝ × ℝ) : ℝ :=
  (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) q.1 * κ (1*q.2)

def allocate (R : Ω × ℝ → ℝ) (q : Ω × Mark) := R (q.1,q.2.1) * unitPulse q.2.2

lemma unitPulse_int (ha : a ∈ Ioo (1:ℝ) 2) : Integrable unitPulse (marks a) := by
  have hu : IntegrableOn (fun _ => (1:ℝ)) (Ioc (0:ℝ) 1) volume :=
    integrableOn_const (by finiteness)
  have hv := Ito.κ_int (x := 1) ha zero_le_one
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr hu).mul_prod hv

lemma unitPulse_one (ha : a ∈ Ioo (1:ℝ) 2) : ∫ y, unitPulse y ∂marks a = 1 := by
  rw [marks,integral_prod _ (unitPulse_int ha)]
  simp only [unitPulse,integral_const_mul,κ,Levy.laplace ha zero_le_one,one_rpow,
    mul_one,integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioc_of_le zero_le_one,sub_zero]

lemma allocate_int (ha : a ∈ Ioo (1:ℝ) 2) (hi : Integrable R (clock Q s t)) :
    Integrable (allocate R) (roll Q a s t) :=
  (roll_fubini _ _ _ _ _).mp (hi.mul_prod (unitPulse_int ha))

lemma allocate_mark (h : Earlier ℱ X₀) :
    MarkReal ℱ (allocate (fun q => X₀ q.2 q.1)) := by
  let _ := pred ℱ
  have hm : Measurable unitPulse :=
    ((measurable_const.indicator measurableSet_Ioc).comp measurable_fst).mul
      ((show Continuous κ by unfold κ; fun_prop).measurable.comp
        (measurable_const.mul measurable_snd))
  exact h.mark.mul (H := fun q => unitPulse q.2.2) (hm.comp measurable_snd)

omit m in
lemma pace_allocate (ha : a ∈ Ioo (1:ℝ) 2) (R : Ω × ℝ → ℝ) :
    pace a (allocate R) = R := by
  funext q
  simp only [pace,panel,allocate,integral_const_mul,unitPulse_one ha,mul_one]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.unitPulse_one
#print axioms StableHeat.Growth.Sampling.Quadratic.allocate_int
#print axioms StableHeat.Growth.Sampling.Quadratic.allocate_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.pace_allocate

