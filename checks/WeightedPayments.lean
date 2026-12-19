import checks.SimpleWeights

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

theorem Reads.multiply (hr : Reads a f k) (h : MarkInput a s t f)
    (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t) (hm : Measurable[ℱ s] X) :
    LocalIntegral N s t (fun w p => X w * f p) (fun w => X w * markReader a f k (N.N w)) := by
  obtain ⟨Y,hy,hf,hb,hl⟩ := finite_weights hm
  choose V hv using fun n => weighted_step N hs ht (h.compact (k n)) (hy n) (hf n)
  have he := hm.mono (ℱ.le _) le_rfl
  refine ⟨⟨(he.comp measurable_fst).mul (h.meas.comp measurable_snd),
      ae_of_all _ fun w => h.constant _⟩,
    (fun n w p => Y n w * compactMarks (k n) f p),
    (fun n w => Y n w * N.step (compactMarks (k n) f) w),V,hv,?_,?_⟩
  · exact ae_of_all _ fun w => h.limit hr.1 (hl w) (fun n => hb n w)
      (le_add_of_nonneg_right (abs_nonneg _))
  exact (hr.convergence N h.meas).mono fun w hw => (hl w).mul hw

theorem factor_out (h : MarkInput a s t f) (hs : 0 ≤ s) (ht : s ≤ t)
    (hm : Measurable[ℱ s] X) (hi : LocalIntegral N s t (fun _ => f) Y) :
    LocalIntegral N s t (fun w p => X w*f p) (fun w => X w*Y w) := by
  obtain ⟨_,hr⟩ := shared_reader h hs ht hi
  exact (hr.multiply h N hs ht hm).congr
    ((hr.value h hs ht hi).mono fun w hw => congrArg (X w * ·) hw.symm)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Reads.multiply
#print axioms Manuscript.Mesh.factor_out

