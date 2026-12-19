import checks.ChangingPairLaw
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Function
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}


variable {B : ℝ}


variable {J n : ℕ}
local notation "p₀" => StableHeat.p

/-- Translate by minus the location of the selected jump. -/
def recenter (x : ℝ) (μ : State) := μ.map (fun y => y-x)

lemma recenter_mass (x : ℝ) (μ : State) : (recenter x μ).mass = μ.mass := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass,recenter,
    FiniteMeasure.toMeasure_map,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ]

lemma recenter_ne (hμ : μ ≠ 0) (x : ℝ) : recenter x μ ≠ 0 :=
  (FiniteMeasure.mass_ne_zero_iff _).mp
    ((recenter_mass x μ).symm ▸ (FiniteMeasure.mass_ne_zero_iff μ).mpr hμ)

lemma shift_prob (x : ℝ) (hμ : μ ≠ 0) :
    (recenter x μ).normalize =
      (μ.normalize.prod (diracProba x)).map (fun z => z.1 - z.2) := by
  apply Subtype.ext
  change ((recenter x μ).normalize : Measure ℝ) =
    ((μ.normalize.prod (diracProba x)).map (fun z => z.1-z.2) : Measure ℝ)
  rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ (recenter_ne hμ x),
    recenter_mass,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  change μ.mass⁻¹ • (recenter x μ : Measure ℝ) =
    Measure.map (fun z : ℝ × ℝ => z.1-z.2) ((μ.normalize : Measure ℝ).prod (Measure.dirac x))
  rw [Measure.prod_dirac,Measure.map_map (by fun_prop) (by fun_prop),
    FiniteMeasure.toMeasure_normalize_eq_of_ne_zero μ hμ,Measure.map_smul _ (by fun_prop)]
  rfl

lemma recenter_place (x w : ℝ) (μ : State) :
    recenter x (place μ x w) = place (recenter x μ) 0 w := by
  apply FiniteMeasure.toMeasure_injective
  rw [recenter,FiniteMeasure.toMeasure_map,place_raw,place_raw,Measure.map_add _ _ (by fun_prop),
    Measure.map_smul _ (by fun_prop),Measure.map_dirac,sub_self]
  rfl

lemma recenter_eval (x : ℝ) (μ : State) (hf : Measurable f) :
    eval (recenter x μ) f = Mix.obs μ x f := by
  rw [SPDE.eval,recenter,FiniteMeasure.toMeasure_map,integral_map (by fun_prop)
    hf.aestronglyMeasurable]
  rfl

end StableHeat.Cut

#print axioms StableHeat.Cut.recenter_mass
#print axioms StableHeat.Cut.recenter_ne
#print axioms StableHeat.Cut.shift_prob
#print axioms StableHeat.Cut.recenter_place
#print axioms StableHeat.Cut.recenter_eval

