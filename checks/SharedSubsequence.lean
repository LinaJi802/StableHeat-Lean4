import checks.CompactPayments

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

def markReader (a : ℝ) (f : StableHeat.Mark → ℝ) (k : ℕ → ℕ)
    (ν : Measure StableHeat.Mark) := liminf (fun n => paid a (compactMarks (k n) f) ν) atTop

lemma markReader_meas (a k) (hm : Measurable f) : Measurable (markReader a f k) :=
  Measurable.liminf (fun _ => paid_meas _ (compactMarks_meas hm _))

theorem compact_subsequence (h : MarkInput a s t f) (hs : 0 ≤ s) (ht : s ≤ t)
    (hx : LocalIntegral N s t (fun _ => f) X) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᵐ w ∂P, Tendsto (fun n => paid a (compactMarks (k n) f) (N.N w)) atTop (𝓝 (X w)) := by
  obtain ⟨D,Z,U,he,hf,hy⟩ := hx.approx
  exact Poisson.Elementary.close he (fun n => elementary_step N hs ht (h.compact n)) ht
    hf (ae_of_all _ fun _ => h.charge) hx.field hy

def Reads (a : ℝ) (f : StableHeat.Mark → ℝ) (k : ℕ → ℕ) : Prop :=
  Tendsto k atTop atTop ∧ ∀ᵐ ν ∂Counting.shared a,
    Tendsto (fun n => paid a (compactMarks (k n) f) ν) atTop (𝓝 (markReader a f k ν))

lemma shared_reader (h : MarkInput a s t f) (hs : 0 ≤ s) (ht : s ≤ t)
    (hx : LocalIntegral N s t (fun _ => f) X) :
    ∃ k, Reads a f k := by
  obtain ⟨k,hk,he⟩ := compact_subsequence h hs ht hx
  refine ⟨k,hk,?_⟩
  rw [← noise_shared N,ae_map_iff (noise_meas N).aemeasurable
    (measurableSet_tendsto_fun (fun n => paid_meas a (h.compact (k n)).meas)
      (markReader_meas a k h.meas))]
  filter_upwards [he] with w hw
  have hh : markReader a f k (N.N w) = X w := hw.liminf_eq
  rw [hh]
  exact hw

theorem exists_reader (h : MarkInput a s t f) (hs : 0 ≤ s) (ht : s ≤ t)
    (hu : ∀ p, p.1 ∉ Ioc s t → f p = 0) : ∃ k, Reads a f k := by
  obtain ⟨_,hx⟩ := h.integral (Cloud.noise a) hs ht hu
  exact shared_reader h hs ht hx

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.markReader_meas
#print axioms Manuscript.Mesh.compact_subsequence
#print axioms Manuscript.Mesh.shared_reader
#print axioms Manuscript.Mesh.exists_reader

