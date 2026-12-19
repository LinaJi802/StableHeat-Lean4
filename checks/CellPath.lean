import checks.ReadTrajectory
import checks.TimeL1

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s r t T x y v B C L : ℝ} {N : Noise a P ℱ} {f : StableHeat.Mark → ℝ}
  {F G H : Poisson.Field Ω} {X U V W Y Z : Ω → ℝ} {A D : Set Ω} {b : Prop}
  {I : ℝ → Ω → ℝ}
open Counting
variable {p : StableHeat.Mark} {k : ℕ → ℕ} {n : ℕ} {c d : ℝ}
  {E : ℕ → ℝ} {φ : ℝ → ℝ} {j : ℤ × ℤ} {l : ℕ}
variable {u v : ℝ → ℝ} {Z : ℝ → Ω → ℝ} {W : Ω → ℝ → ℝ} {q : ℤ}

def cellPath (a T : ℝ) (l : ℕ) (j : ℤ × ℤ) (φ : ℝ → ℝ) (ν : Measure StableHeat.Mark) :=
  timePack T (cellTrajectory a T l j φ ν)

lemma cellPath_meas (a T l j) (hφ : Measurable φ) :
    Measurable (cellPath a T l j φ) :=
  timePack_meas T (cellTrajectory_meas a T l j hφ)

variable [IsProbabilityMeasure P]

theorem cellPath_eq (ha : a ∈ Ioo (1:ℝ) 2)
    (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c) (hj : j ∈ cells T l)
    (hT : 0 ≤ T) (hi : IntegralOn N (fun _ => oneCell l j φ) T I) :
    ∀ᵐ w ∂P, ⇑(cellPath a T l j φ (N.N w)) =ᵐ[Joint.spanTime T] fun t => I t w := by
  filter_upwards [hi.cadlag,cell_trajectory ha hφ hb hj hT hi] with w hc hw
  have he : cellTrajectory a T l j φ (N.N w) =ᵐ[Joint.spanTime T] fun t => I t w :=
    (ae_restrict_mem measurableSet_Ioc).mono hw
  exact (timePack_coe ((cadlag_mem (u := fun r => I r w) hc T).congr he.symm)).trans he

lemma cellPath_limit (N : Noise a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c) (hj : j ∈ cells T l) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ᵐ t ∂Joint.spanTime T, Tendsto
      (fun n => readCell a l j φ (rightGrid T n t) (N.N w)) atTop
      (𝓝 (cellPath a T l j φ (N.N w) t)) := by
  obtain ⟨I,hi⟩ := cell_process N ha hφ hb l j hT
  have he := on_rightGrid (P := P) (D := fun w t => I t w = readCell a l j φ t (N.N w))
    hT (fun _ ht => cell_read ha hφ hb hj ht hi)
  filter_upwards [hi.cadlag,he,cellPath_eq ha hφ hb hj hT hi] with w hc hw hw'
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hw'] with t ht ht'
  rw [ht']
  exact (rightGrid_cadlag (u := fun r => I r w) hc ht).congr' (Eventually.of_forall (hw t))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.cellPath_meas
#print axioms Manuscript.Mesh.cellPath_eq
#print axioms Manuscript.Mesh.cellPath_limit

