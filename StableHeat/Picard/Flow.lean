import StableHeat.Picard.Good
import StableHeat.End.Recover

/-! Heat flow of a finite measure in weak and density form. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

def atom (x : ℝ) : State := ⟨Measure.dirac x, inferInstance⟩
def diffuse (t : ℝ) (μ : State) : Measure ℝ :=
  if 0 < t then volume.withDensity (heat μ t) else μ

@[simp] lemma eval_atom (x f) : eval (atom x) f = f x := integral_dirac _ _
@[simp] lemma M_atom (t x y) : M t x (atom y) = heatTest t x y := eval_atom y _
lemma matom : Measurable atom := Measure.measurable_dirac.subtype_mk

lemma diffuse_total (t μ) : diffuse t μ univ = ENNReal.ofReal (mass μ) := by
  rw [diffuse]
  split
  · rename_i ht
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,heat_total μ ht]
  · simp [mass,← FiniteMeasure.ennreal_mass]

instance (t μ) : IsFiniteMeasure (diffuse t μ) :=
  ⟨by rw [diffuse_total]; exact ENNReal.ofReal_lt_top⟩

lemma diffuse_dual (μ : State) (ht : 0 ≤ t) (hf : BB f) :
    (∫ x, f x ∂diffuse t μ) = eval μ (P t f) := by
  rcases ht.eq_or_lt with rfl|h
  · simp [diffuse,eval]
  · rw [diffuse,ite_eq_left h,integral_withDensity_eq_integral_toReal_smul
      (mheat μ measurable_const measurable_id') (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← Physical.state_dual μ h hf]
    simp only [heat,ENNReal.toReal_ofReal (M_nn h _ _),smul_eq_mul,mul_comm]

lemma diffuse_mono (h : (μ : Measure ℝ) ≤ ν) (t) : diffuse t μ ≤ diffuse t ν := by
  refine Measure.le_iff.mpr fun A hA => ?_
  simp only [diffuse]
  split_ifs
  · rw [withDensity_apply _ hA,withDensity_apply _ hA]
    exact lintegral_mono fun x => heat_mono h t x
  · exact h A

variable {S : Type*} [MeasurableSpace S] {r : S → ℝ} {m : S → State}

lemma mdiffuse (ht : Measurable r) (hm : Measurable m) :
    Measurable fun x => diffuse (r x) (m x) := by
  refine Measurable.ite (measurableSet_lt measurable_const ht) ?_
    (measurable_subtypeVal.comp hm)
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp_rw [withDensity_apply _ hA]
  exact Measurable.lintegral_prod_right (f := fun x => heat (m x) (r x))
    (Physical.mM (hm.comp measurable_fst) (ht.comp measurable_fst) measurable_snd).ennreal_ofReal
end StableHeat.Cut
