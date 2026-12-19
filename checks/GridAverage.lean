import checks.DyadicCover
import checks.GridShifts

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

def average (f : ℝ × ℝ → ℝ) (h : ℝ) (r : ℝ × ℝ) (j : ℤ × ℤ) :=
  (∫ q in cell h j, f (q-r)) / h^2

def blocks (h : ℝ) (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℝ) (z : ℝ × ℝ) :=
  if index h z ∈ S then b (index h z) else 0

def approx (h : ℝ) (S : Finset (ℤ × ℤ)) (r : ℝ × ℝ) (f : ℝ × ℝ → ℝ) :=
  blocks h S (average f h r)

lemma blocks_sum (hh : 0 < h) (S) (b : ℤ × ℤ → ℝ) :
    blocks h S b = ∑ j ∈ S, (cell h j).indicator (fun _ => b j) := by
  classical
  ext z
  rw [Finset.sum_apply]
  simp only [blocks,indicator_apply,cell_iff hh,Finset.sum_ite_eq]

lemma blocks_meas (h S) (b : ℤ × ℤ → ℝ) : Measurable (blocks h S b) :=
  Measurable.ite (covered_meas h S)
    ((measurable_of_countable b).comp (index_meas h)) measurable_const

lemma blocks_int (hh : 0 < h) (S) (b : ℤ × ℤ → ℝ) : Integrable (blocks h S b) := by
  rw [blocks_sum hh]
  refine integrable_finsetSum' S fun j _ => ?_
  exact
    (integrable_indicator_iff (cell_meas _ _)).mpr
      (integrableOn_const (cell_finite h j).ne)

lemma average_sub (hf : Integrable f) (hg : Integrable g) (h r j) :
    average (fun z => f z - g z) h r j = average f h r j - average g h r j := by
  have hp := measurePreserving_sub_right (volume : Measure (ℝ × ℝ)) r
  have hi : Integrable (fun z => f (z-r)) := hp.integrable_comp_of_integrable hf
  have hj : Integrable (fun z => g (z-r)) := hp.integrable_comp_of_integrable hg
  rw [average,integral_sub hi.integrableOn hj.integrableOn,sub_div]
  rfl

lemma approx_sub (hf : Integrable f) (hg : Integrable g) (h S r z) :
    approx h S r (fun z => f z - g z) z = approx h S r f z - approx h S r g z := by
  simp only [approx,blocks,average_sub hf hg]
  split <;> simp

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.blocks_sum
#print axioms Manuscript.Mesh.blocks_meas
#print axioms Manuscript.Mesh.blocks_int
#print axioms Manuscript.Mesh.average_sub
#print axioms Manuscript.Mesh.approx_sub

