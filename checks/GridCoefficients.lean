import checks.L1Extension

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}

lemma average_congr (he : f =ᵐ[volume] g) (h r) :
    average f h r = average g h r := by
  ext j
  exact congrArg (· / h^2) (integral_congr_ae (ae_restrict_of_ae
    ((measurePreserving_sub_right volume r).quasiMeasurePreserving.ae he)))

lemma grid_congr (he : f =ᵐ[volume] g) (T l r) :
    grid T l r f = grid T l r g := by
  unfold grid approx
  rw [average_congr he]

def coefficient (T h : ℝ) (r : ℝ × ℝ) (j : ℤ × ℤ) : Lone T →ₗ[ℝ] ℝ where
  toFun X := average (extend X) h r j
  map_add' X Y := by
    rw [average_congr (extend_add X Y)]
    have hi (Z : Lone T) : Integrable (fun z => extend Z (z-r)) :=
      (measurePreserving_sub_right volume r).integrable_comp_of_integrable (extend_int Z)
    rw [average,integral_add (hi X).integrableOn (hi Y).integrableOn,add_div]
    rfl
  map_smul' c X := by
    rw [average_congr (extend_smul c X),average,integral_const_mul,mul_div_assoc]
    rfl

def unitBlock (T h : ℝ) (j : ℤ × ℤ) : Lone T :=
  pack T ((cell h j).indicator (fun _ => 1))

lemma strip_le (T) : strip T ≤ (volume : Measure (ℝ × ℝ)) := by
  rw [← band_measure]
  exact Measure.restrict_le_self

lemma unitBlock_ae (T h j) :
    ⇑(unitBlock T h j) =ᵐ[strip T] (cell h j).indicator (fun _ => 1) := by
  have hi : Integrable ((cell h j).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff (cell_meas _ _)).mpr (integrableOn_const (cell_finite h j).ne)
  exact pack_coe (hi.mono_measure (strip_le T))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.average_congr
#print axioms Manuscript.Mesh.grid_congr
#print axioms Manuscript.Mesh.strip_le
#print axioms Manuscript.Mesh.unitBlock_ae

