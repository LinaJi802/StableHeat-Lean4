import checks.TimeSlab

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

def row (h : ℝ) (k : ℤ) := Ioc (((k:ℝ)-1)*h) ((k:ℝ)*h)
def cell (h : ℝ) (j : ℤ × ℤ) := row h j.1 ×ˢ row h j.2
def index (h : ℝ) (z : ℝ × ℝ) : ℤ × ℤ := (⌈z.1/h⌉,⌈z.2/h⌉)
def covered (h : ℝ) (S : Finset (ℤ × ℤ)) := {z | index h z ∈ S}

lemma row_meas (h k) : MeasurableSet (row h k) := measurableSet_Ioc
lemma cell_meas (h j) : MeasurableSet (cell h j) := (row_meas _ _).prod (row_meas _ _)
lemma index_meas (h) : Measurable (index h) := by unfold index; fun_prop

lemma covered_meas (h S) : MeasurableSet (covered h S) :=
  index_meas h (S.measurableSet)

lemma row_iff (hh : 0 < h) : x ∈ row h k ↔ ⌈x/h⌉ = k := by
  change ((k:ℝ) - 1) * h < x ∧ x ≤ k * h ↔ _
  rw [← lt_div_iff₀ hh,← div_le_iff₀ hh]
  exact (Int.ceil_eq_iff).symm

lemma cell_iff (hh : 0 < h) : z ∈ cell h j ↔ index h z = j := by
  simp only [cell,mem_prod,row_iff hh,index,Prod.ext_iff]

lemma row_volume (h : ℝ) (k : ℤ) : volume (row h k) = ENNReal.ofReal h := by
  rw [row,Real.volume_Ioc,sub_mul,one_mul,sub_sub_cancel]

lemma cell_volume (hh : 0 < h) (j) :
    volume (cell h j) = ENNReal.ofReal (h^2) := by
  rw [cell,Measure.volume_eq_prod,Measure.prod_prod,row_volume h,row_volume h,
    pow_two,ENNReal.ofReal_mul hh.le]

lemma cell_finite (h j) : volume (cell h j) < ∞ := by
  rw [cell,Measure.volume_eq_prod,Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top

lemma cell_disjoint (hh : 0 < h) (he : i ≠ j) : Disjoint (cell h i) (cell h j) :=
  disjoint_left.mpr fun _ hi hj => he (((cell_iff hh).mp hi).symm.trans ((cell_iff hh).mp hj))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.covered_meas
#print axioms Manuscript.Mesh.row_iff
#print axioms Manuscript.Mesh.cell_iff
#print axioms Manuscript.Mesh.cell_volume
#print axioms Manuscript.Mesh.cell_disjoint

