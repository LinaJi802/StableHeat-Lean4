import checks.CellReadings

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

lemma before_cell (ht : t ≤ left (step l) j) (φ : ℝ → ℝ) : cellSegment l j φ t = 0 := by
  ext p
  by_contra he
  obtain ⟨hx,hy⟩ := cellSegment_nonzero he
  exact (not_lt.mpr (hx.2.trans ht)) hy.1.1

lemma weighted_cell (ha : a ∈ Ioo (1:ℝ) 2) (hφ : Measurable φ)
    (hb : ∀ y, |φ y| ≤ c) (hj : j ∈ cells T l) (ht : t ∈ Icc (0:ℝ) T)
    (hi : IntegralOn N (fun _ => oneCell l j φ) T I)
    (hx : Measurable[ℱ (left (step l) j)] X) :
    LocalIntegral N 0 t (fun w p => X w * cellSegment l j φ t p) (fun w => X w * I t w) := by
  have he : LocalIntegral N 0 t (fun _ => cellSegment l j φ t) (I t) :=
    (hi.fixed t ht).toLocal
  rcases le_total t (left (step l) j) with h|h
  · rw [before_cell h] at he ⊢
    simp only [Pi.zero_apply,mul_zero]
    refine (LocalIntegral.zero N 0 t).congr ?_
    filter_upwards [he.unique (LocalIntegral.zero N 0 t) ht.1] with w hw
    rw [hw,mul_zero]
  obtain ⟨k,hr⟩ := shared_reader (cell_input ha hφ hb (left_nn hj) ht hi) le_rfl ht.1 he
  have hd := cell_input ha hφ hb le_rfl ht hi
  have hs := left_nn hj
  exact ((hr.multiply hd N hs h hx).earlier le_rfl hs h).congr
    ((hr.value (cell_input ha hφ hb hs ht hi) le_rfl ht.1 he).mono
      fun w hw => congrArg (X w * ·) hw.symm)

omit [IsProbabilityMeasure P] in
lemma local_sum {ι : Type*} (S : Finset ι) (G : ι → Poisson.Field Ω) (Y : ι → Ω → ℝ)
    (hi : ∀ i ∈ S, LocalIntegral N s t (G i) (Y i)) :
    LocalIntegral N s t (fun w p => ∑ i ∈ S, G i w p) (fun w => ∑ i ∈ S, Y i w) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using LocalIntegral.zero N s t
  | insert i S h ih =>
    simp only [Finset.sum_insert h]
    exact (hi i (Finset.mem_insert_self _ _)).add (ih fun _ hj => hi _ (Finset.mem_insert_of_mem hj))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.before_cell
#print axioms Manuscript.Mesh.weighted_cell
#print axioms Manuscript.Mesh.local_sum

