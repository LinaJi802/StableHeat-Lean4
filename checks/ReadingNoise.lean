import checks.SharedSubsequence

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

lemma Reads.convergence (hr : Reads a f k) (N : Noise a P ℱ) (hm : Measurable f) :
    ∀ᵐ w ∂P, Tendsto (fun n => paid a (compactMarks (k n) f) (N.N w)) atTop
      (𝓝 (markReader a f k (N.N w))) := by
  have he := hr.2
  rw [← noise_shared N,ae_map_iff (noise_meas N).aemeasurable
    (measurableSet_tendsto_fun (fun n => paid_meas a (compactMarks_meas hm (k n)))
      (markReader_meas a k hm))] at he
  exact he

theorem Reads.integral (hr : Reads a f k) (h : MarkInput a s t f) (N : Noise a P ℱ)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    LocalIntegral N s t (fun _ => f) (markReader a f k ∘ N.N) := by
  refine ⟨⟨h.meas.comp measurable_snd,ae_of_all _ fun _ => h.cost⟩,
    (fun n _ => compactMarks (k n) f),(fun n => N.step (compactMarks (k n) f)),_,
    (fun n => elementary_step N hs ht (h.compact (k n))),
    ae_of_all _ (fun _ => h.charge.comp hr.1),hr.convergence N h.meas⟩

theorem Reads.value (hr : Reads a f k) (h : MarkInput a s t f) (hs : 0 ≤ s) (ht : s ≤ t)
    (hx : LocalIntegral N s t (fun _ => f) X) :
    X =ᵐ[P] markReader a f k ∘ N.N :=
  hx.unique (hr.integral h N hs ht) ht

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Reads.convergence
#print axioms Manuscript.Mesh.Reads.integral
#print axioms Manuscript.Mesh.Reads.value

