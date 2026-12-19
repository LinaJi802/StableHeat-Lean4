import checks.ReadingNoise
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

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

lemma finite_weights (hm : Measurable[ℱ s] X) :
    ∃ Y : ℕ → Ω → ℝ, (∀ n, Measurable[ℱ s] (Y n)) ∧
      (∀ n, (Set.range (Y n)).Finite) ∧ (∀ n w, |Y n w| ≤ |X w| + |X w|) ∧
      (∀ w, Tendsto (fun n => Y n w) atTop (𝓝 (X w))) := by
  let _ := ℱ s
  let S := SimpleFunc.approxOn X hm univ 0 (mem_univ _)
  refine ⟨fun n => ⇑(S n),fun n => (S n).measurable,fun n => (S n).finite_range,?_,?_⟩
  · intro n w
    simpa only [Real.norm_eq_abs] using
      SimpleFunc.norm_approxOn_zero_le hm (mem_univ 0) w n
  · intro w
    exact SimpleFunc.tendsto_approxOn hm _ (subset_closure (mem_univ _))

lemma choose_step (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t) (hf : Slab a s t f)
    (hm : Measurable[ℱ s] X) (S : Finset ℝ) :
    ∃ V, Poisson.Elementary N False t s
      (fun w p => if X w ∈ S then X w * f p else 0)
      (fun w => if X w ∈ S then X w * N.step f w else 0) V := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,ite_false]
    exact ⟨_,.zero _⟩
  | @insert v S _ ih =>
    obtain ⟨V,hv⟩ := ih
    have hx : MeasurableSet[ℱ s] {w | X w = v} := hm (measurableSet_singleton v)
    have h := Poisson.Elementary.branch _ hx (elementary_step N hs ht (hf.mul v)) hv
    refine ⟨({w | X w = v} : Set Ω).piecewise
      (fun _ => action (StableHeat.intensity a) (fun p => v * f p)) V,?_⟩
    convert h using 1
    · ext w p
      by_cases h' : X w = v <;> simp [h',piecewise]
    · ext w
      by_cases h' : X w = v <;> simp [h',piecewise,Noise.step_scale]

lemma weighted_step (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t) (hf : Slab a s t f)
    (hm : Measurable[ℱ s] X) (hr : (Set.range X).Finite) :
    ∃ V, Poisson.Elementary N False t s (fun w p => X w * f p)
      (fun w => X w * N.step f w) V := by
  classical
  simpa only [Finite.mem_toFinset,Set.mem_range_self,ite_true] using
    choose_step N hs ht hf hm hr.toFinset

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.finite_weights
#print axioms Manuscript.Mesh.choose_step
#print axioms Manuscript.Mesh.weighted_step

