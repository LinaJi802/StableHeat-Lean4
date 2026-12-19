import checks.CellPath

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
variable {ν : Measure StableHeat.Mark}

abbrev VectorPaths (T : ℝ) (l : ℕ) := ↥(cells T l) → Timeline T

def cellVector (a T : ℝ) (l : ℕ) (φ : ℝ → ℝ) (ν : Measure StableHeat.Mark) :
    VectorPaths T l := fun j => cellPath a T l j.val φ ν

lemma cellVector_meas (a T l) (hφ : Measurable φ) :
    Measurable (cellVector a T l φ) :=
  Measurable.of_eval fun j => cellPath_meas a T l j.val hφ

def assembled (a T : ℝ) (l : ℕ) (z : Lone T × VectorPaths T l) : Timeline T :=
  ∑ j : ↥(cells T l), multiplier a l j.val z.1 • z.2 j

theorem assembled_cont (ha : 0 < a) (T l) : Continuous (assembled a T l) :=
  continuous_finsetSum _ fun j _ => ((multiplier_cont ha T l j.val).comp continuous_fst).smul
    ((continuous_apply j).comp continuous_snd)

lemma assembled_coe (a T l) (z : Lone T × VectorPaths T l) :
    ⇑(assembled a T l z) =ᵐ[spanTime T] fun t =>
      ∑ j : ↥(cells T l), multiplier a l j.val z.1 * (z.2 j) t := by
  refine (Lp.coeFn_finsetSum Finset.univ
    (fun j : ↥(cells T l) => multiplier a l j.val z.1 • z.2 j)).trans ?_
  filter_upwards [ae_all_iff.mpr (fun j : ↥(cells T l) =>
    Lp.coeFn_smul (multiplier a l j.val z.1) (z.2 j))] with t ht
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => ht j

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.cellVector_meas
#print axioms Manuscript.Mesh.assembled_cont
#print axioms Manuscript.Mesh.assembled_coe

