import checks.SignedApproximation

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
variable [IsProbabilityMeasure P]
variable {ε : ℝ} {D₀ : ℕ → Poisson.Field Ω} {I₀ U₀ : ℕ → Ω → ℝ}

theorem dense_squares (hs : 0 ≤ s) (ht : s ≤ t)
    (hm : Known ℱ F) (hi : MemLp (uncurry F) 2 (P.prod (StableHeat.intensity a)))
    (hu : ∀ w p, p.1 ∉ Ioc s t → F w p = 0) (hε : 0 < ε) :
    ∃ (G : Poisson.Field Ω) (hg : Plan a ℱ t s G),
      dist (hi.toLp _) ((plan_memLp hg P).toLp _) ^ 2 < ε := by
  have hk : Known ℱ (fun w p => signSquare (F w p)) := by
    let _ := predict ℱ
    exact signSquare_cont.measurable.comp hm
  obtain ⟨G,hg,he⟩ := hk.dense hs ht (square_integrable hi)
    (fun w p hp => by simp [signSquare,hu w p hp])
    (ENNReal.ofReal_pos.mpr (half_pos hε))
  have hh := hg.comp signRoot_cont signRoot_zero
  exact ⟨_,hh,small_square_distance hi (hg.int P) (plan_memLp hh P) he⟩

theorem simple_sequence (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hm : Known ℱ F) (hi : MemLp (uncurry F) 2 (P.prod (StableHeat.intensity a)))
    (hu : ∀ w p, p.1 ∉ Ioc s t → F w p = 0) :
    ∃ (D₀ : ℕ → Poisson.Field Ω) (I₀ U₀ : ℕ → Ω → ℝ), ∀ n : ℕ, ∃ h : Poisson.Elementary N False t s (D₀ n) (I₀ n) (U₀ n),
      dist (hi.toLp _) ((plan_memLp h.plan P).toLp _) ^ 2 < step n := by
  choose D₀ hd he using fun n => dense_squares hs ht hm hi hu (step_pos n)
  choose I₀ U₀ hh using fun n => (hd n).realize N
  exact ⟨D₀,I₀,U₀,fun n => ⟨hh n,he n⟩⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.dense_squares
#print axioms Manuscript.Mesh.simple_sequence

