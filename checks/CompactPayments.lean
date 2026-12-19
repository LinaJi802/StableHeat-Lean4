import checks.MarkDomination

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

def paid (a : ℝ) (f : StableHeat.Mark → ℝ) (ν : Measure StableHeat.Mark) :=
  Counting.read f ν - ∫ p, f p ∂StableHeat.intensity a

lemma paid_meas (a) (hm : Measurable f) : Measurable (paid a f) :=
  (Counting.mread hm).sub measurable_const

lemma paid_step (N : Noise a P ℱ) (f : StableHeat.Mark → ℝ) (w : Ω) :
    paid a f (N.N w) = N.step f w := rfl

lemma elementary_step (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t) (hf : Slab a s t f) :
    Poisson.Elementary N False t s (fun _ => f) (N.step f)
      (fun _ => action (StableHeat.intensity a) f) := by
  simpa only [add_zero] using Poisson.Elementary.cons (N := N) (positive := False)
    hs ht le_rfl hf (fun h => h.elim) (.zero _)

lemma MarkInput.charge (h : MarkInput a s t f) :
    Tendsto (fun n => ∫ p, toll (compactMarks n f p - f p) ∂StableHeat.intensity a)
      atTop (𝓝 0) := by
  simpa only [id_eq,one_mul] using
    h.limit tendsto_id (tendsto_const_nhds (x := (1:ℝ)))
      (B := |1|) (fun _ => le_rfl) le_rfl

lemma MarkInput.integral [IsProbabilityMeasure P] (h : MarkInput a s t f)
    (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t) (hu : ∀ p, p.1 ∉ Ioc s t → f p = 0) :
    ∃ X, LocalIntegral N s t (fun _ => f) X := by
  have hk : Known ℱ (fun _ => f) := h.meas.comp (predict_mark ℱ)
  obtain ⟨X,hx,_⟩ := hk.compensated N hs ht
    (ae_of_all _ (fun _ => (smallLarge_int h.meas).mpr h.cost)) (fun _ => hu)
  exact ⟨X,hx.toLocal⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.paid_meas
#print axioms Manuscript.Mesh.paid_step
#print axioms Manuscript.Mesh.elementary_step
#print axioms Manuscript.Mesh.MarkInput.charge
#print axioms Manuscript.Mesh.MarkInput.integral

