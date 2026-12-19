import checks.CellExpansion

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
variable [IsProbabilityMeasure P]

lemma weighted_read (N : Noise a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c) (hj : j ∈ cells T l) (ht : t ∈ Icc (0:ℝ) T)
    (hx : Measurable[ℱ (left (step l) j)] Y) :
    LocalIntegral N 0 t (fun w p => Y w * cellSegment l j φ t p)
      (fun w => Y w * readCell a l j φ t (N.N w)) := by
  obtain ⟨I,hi⟩ := cell_process N ha hφ hb l j (ht.1.trans ht.2)
  exact (weighted_cell ha hφ hb hj ht hi hx).congr
    ((cell_read ha hφ hb hj ht hi).mono fun w hw => congrArg (Y w * ·) hw)

theorem grid_read (ha : a ∈ Ioo (1:ℝ) 2) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c)
    (hp : PastField ℱ F) (ht : t ∈ Icc (0:ℝ) T)
    (hi : IntegralOn N (tested a φ (historyAverage l F)) T I) :
    I t =ᵐ[P] fun w => ∑ j ∈ cells T l,
      multiplier a l j (F w) * readCell a l j φ t (N.N w) := by
  apply (hi.fixed t ht).toLocal.unique _ ht.1
  rw [show segmentField (tested a φ (historyAverage l F)) 0 t =
      (fun w p => ∑ j ∈ cells T l, multiplier a l j (F w) * cellSegment l j φ t p) from
    funext fun w => funext fun p => finite_expansion (zero_lt_one.trans ha.1) _ _ _ _ w p]
  exact local_sum (cells T l)
    (fun j w p => multiplier a l j (F w) * cellSegment l j φ t p)
    (fun j w => multiplier a l j (F w) * readCell a l j φ t (N.N w))
    fun j hj => weighted_read N ha hφ hb hj ht (multiplier_known a hp hj)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.weighted_read
#print axioms Manuscript.Mesh.grid_read

