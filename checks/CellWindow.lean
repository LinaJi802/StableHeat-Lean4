import checks.FiniteMarkBox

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

lemma cellSegment_nonzero (hp : cellSegment l j φ t p ≠ 0) :
    p.1 ∈ Ioc 0 t ∧ (p.1,p.2.1) ∈ cell (step l) j := by
  by_cases ht : p.1 ∈ Ioc 0 t
  · refine ⟨ht,by_contradiction fun hx => hp ?_⟩
    rw [cellSegment,ite_eq_left ht,oneCell,spatialCell,indicator_of_notMem hx,zero_mul]
  exact False.elim (hp (ite_eq_right ht))

lemma compact_nonzero (hp : compactMarks n (cellSegment l j φ t) p ≠ 0) :
    p ∈ cellBox l j n ∧ p.1 ∈ Ioc 0 t := by
  by_cases hx : p ∈ {p : StableHeat.Mark | p.2.2 ∈ markWindow n}
  · rw [compactMarks,indicator_of_mem hx] at hp
    obtain ⟨h₁,h₂⟩ := cellSegment_nonzero hp
    exact ⟨⟨h₂.1,h₂.2,hx⟩,h₁⟩
  exact False.elim (hp (indicator_of_notMem hx _))

lemma compact_bound (hb : ∀ y, |φ y| ≤ c) (l j t n p) :
    |compactMarks n (cellSegment l j φ t) p| ≤ c * (step n)⁻¹ := by
  have hc := (abs_nonneg _).trans (hb 0)
  have hs := step_pos n
  by_cases hh : compactMarks n (cellSegment l j φ t) p = 0
  · rw [hh,abs_zero]; positivity
  obtain ⟨⟨ht,hx,hr⟩,hm⟩ := compact_nonzero hh
  have hz : (p.1,p.2.1) ∈ cell (step l) j := ⟨ht,hx⟩
  rw [compactMarks,indicator_of_mem
    (show p ∈ {p : StableHeat.Mark | p.2.2 ∈ markWindow n} from hr),cellSegment,
    ite_eq_left hm,oneCell,spatialCell,indicator_of_mem hz,abs_mul,
    abs_of_nonneg (hs.le.trans hr.1)]
  exact mul_le_mul (hb _) hr.2 (hs.le.trans hr.1) hc

theorem compact_slab (ha : a ∈ Ioo (1:ℝ) 2) (hφ : Measurable φ)
    (hb : ∀ y, |φ y| ≤ c) (hs : s ≤ left (step l) j) (t n) :
    Slab a s t (compactMarks n (cellSegment l j φ t)) := by
  refine ⟨compactMarks_meas (cellSegment_meas hφ _ _ _) _,⟨_,compact_bound hb _ _ _ _⟩,
    fun p hp => ?_,lt_of_le_of_lt (measure_mono ?_) (cellBox_finite ha l j n)⟩
  · by_contra hx
    obtain ⟨h₁,h₂⟩ := compact_nonzero hx
    exact hp ⟨hs.trans_lt h₁.1.1,h₂.2⟩
  exact fun _ hp => (compact_nonzero hp).1

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.cellSegment_nonzero
#print axioms Manuscript.Mesh.compact_nonzero
#print axioms Manuscript.Mesh.compact_bound
#print axioms Manuscript.Mesh.compact_slab

