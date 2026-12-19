import checks.WeightedCells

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
variable {δ : ℝ} {F : Ω → Lone T}
open SPDE.Dynkin Levy
variable {φ : ℝ → ℝ} {w : ℝ}
open Poisson
variable {A B H V : SPDE.Density Ω} {G : Ω → Lone T}
  {Y : Ω → ℝ} {N : Noise a P ℱ} {I J : ℝ → Ω → ℝ}
variable {D₁ D₂ D₃ : Poisson.Field Ω} {b L : ℝ}
variable {p : StableHeat.Mark} {K : ℝ → Ω → ℝ}

def multiplier (a : ℝ) (l : ℕ) (j : ℤ × ℤ) (X : Joint.Lone T) :=
  root a (cellValue l j X)

lemma multiplier_cont (ha : 0 < a) (T l j) :
    Continuous (multiplier a l j : Joint.Lone T → ℝ) :=
  (cellValue_cont T l j).rpow_const fun _ => Or.inr (by positivity)

lemma multiplier_known (a) (hp : PastField ℱ F) (hj : j ∈ cells T l) :
    Measurable[ℱ (left (step l) j)] (fun w => multiplier a l j (F w)) :=
  (cellValue_meas hp hj).pow_const _

lemma indexed_cell (l j φ t p) :
    cellSegment l j φ t p =
      if index (step l) (p.1,p.2.1) = j then
        (if p.1 ∈ Ioc (0:ℝ) t then φ p.2.1*p.2.2 else 0) else 0 := by
  classical
  simp only [cellSegment,oneCell,spatialCell,indicator_apply,cell_iff (step_pos l)]
  split_ifs <;> simp_all

omit m in
theorem finite_expansion (ha : 0 < a) (F : Ω → Joint.Lone T) (l φ t w p) :
    segmentField (tested a φ (historyAverage l F)) 0 t w p =
      ∑ j ∈ cells T l, multiplier a l j (F w) * cellSegment l j φ t p := by
  classical
  simp only [indexed_cell,mul_ite,mul_zero,Finset.sum_ite_eq]
  unfold segmentField tested linearField amplitude weightedRoot cutRoot historyAverage
    blocks multiplier root
  split_ifs <;> simp_all [Real.zero_rpow (by positivity : a⁻¹ ≠ 0),mul_comm,mul_assoc]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.multiplier_cont
#print axioms Manuscript.Mesh.multiplier_known
#print axioms Manuscript.Mesh.indexed_cell
#print axioms Manuscript.Mesh.finite_expansion

