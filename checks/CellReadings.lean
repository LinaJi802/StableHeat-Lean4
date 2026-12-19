import checks.CellPower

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
variable [IsProbabilityMeasure P]

lemma cell_input (ha : a ∈ Ioo (1:ℝ) 2) (hφ : Measurable φ)
    (hb : ∀ y, |φ y| ≤ c) (hs : s ≤ left (step l) j) (ht : t ∈ Icc (0:ℝ) T)
    (hi : IntegralOn N (fun _ => oneCell l j φ) T I) : MarkInput a s t (cellSegment l j φ t) := by
  obtain ⟨_,hh⟩ := (hi.fixed t ht).toLocal.field.finite.exists
  exact ⟨cellSegment_meas hφ _ _ _,compact_slab ha hφ hb hs t,hh⟩

def selection (a : ℝ) (f : StableHeat.Mark → ℝ) : ℕ → ℕ := by
  classical
  exact if h : ∃ k, Reads a f k then Classical.choose h else id

lemma selected_reader (hr : ∃ k, Reads a f k) : Reads a f (selection a f) := by
  rw [selection,dite_eq_left hr]
  exact Classical.choose_spec hr

def readCell (a : ℝ) (l : ℕ) (j : ℤ × ℤ) (φ : ℝ → ℝ) (t : ℝ) :=
  markReader a (cellSegment l j φ t) (selection a (cellSegment l j φ t))

lemma readCell_meas (a l j) (hφ : Measurable φ) (t) :
    Measurable (readCell a l j φ t) :=
  markReader_meas _ _ (cellSegment_meas hφ _ _ _)

theorem cell_read (ha : a ∈ Ioo (1:ℝ) 2) (hφ : Measurable φ)
    (hb : ∀ y, |φ y| ≤ c) (hj : j ∈ cells T l) (ht : t ∈ Icc (0:ℝ) T)
    (hi : IntegralOn N (fun _ => oneCell l j φ) T I) :
    I t =ᵐ[P] readCell a l j φ t ∘ N.N := by
  have h := cell_input ha hφ hb (left_nn hj) ht hi
  have he : LocalIntegral N 0 t (fun _ => cellSegment l j φ t) (I t) :=
    (hi.fixed t ht).toLocal
  exact (selected_reader (shared_reader h le_rfl ht.1 he)).value h le_rfl ht.1 he

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.cell_input
#print axioms Manuscript.Mesh.selected_reader
#print axioms Manuscript.Mesh.readCell_meas
#print axioms Manuscript.Mesh.cell_read

