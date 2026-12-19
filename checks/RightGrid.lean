import checks.IntegralExpansion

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

def rightBin (T : ℝ) (n : ℕ) (q : ℤ) := min T (max 0 (((q:ℝ)+1)*step n))

def rightGrid (T : ℝ) (n : ℕ) (t : ℝ) := rightBin T n ⌈t / step n⌉

lemma rightBin_mem (hT : 0 ≤ T) (n q) : rightBin T n q ∈ Icc (0:ℝ) T :=
  ⟨le_min hT (le_max_left _ _),min_le_left _ _⟩

lemma rightGrid_after (ht : t ∈ Ioo (0:ℝ) T) (n) : t < rightGrid T n t := by
  refine lt_min ht.2 (lt_max_of_lt_right ?_)
  refine (div_lt_iff₀ (step_pos _)).mp ?_
  exact (Int.le_ceil _).trans_lt (lt_add_one _)

lemma rightGrid_close (ht : 0 ≤ t) (T n) :
    rightGrid T n t ≤ t + 2*step n := by
  have hp := step_pos n
  refine (min_le_right _ _).trans (max_le (by positivity) ?_)
  have he := (lt_div_iff₀ hp).mp
    ((Int.ceil_lt_add_one (t / step n)).trans_eq
      (show t / step n + 1 = (t+step n)/step n from by field_simp))
  linarith

lemma rightGrid_limit (ht : t ∈ Ioo (0:ℝ) T) : Tendsto (fun n => rightGrid T n t)
    atTop (𝓝[>] t) := by
  have he := ((step_limit.const_mul 2).const_add t)
  rw [mul_zero,add_zero] at he
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (rightGrid_after ht)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun n => (rightGrid_after ht n).le) (rightGrid_close ht.1.le T)

lemma rightGrid_cadlag (hc : IsCadlag (fun s => u (max s 0))) (ht : t ∈ Ioc (0:ℝ) T) :
    Tendsto (fun n => u (rightGrid T n t)) atTop (𝓝 (u t)) := by
  rcases ht.2.eq_or_lt with hh|hh
  · subst T
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have hm := rightGrid_after (show t ∈ Ioo (0:ℝ) (t+1) from ⟨ht.1,lt_add_one _⟩) n
    exact congrArg u (min_eq_left (lt_min_iff.mp hm).2.le).symm
  have he := (hc.isRightContinuous t).tendsto.comp (rightGrid_limit ⟨ht.1,hh⟩)
  rw [max_eq_left ht.1.le] at he
  exact he.congr' (Eventually.of_forall fun n =>
    congrArg u (max_eq_left (rightBin_mem (ht.1.le.trans ht.2) n _).1))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.rightBin_mem
#print axioms Manuscript.Mesh.rightGrid_after
#print axioms Manuscript.Mesh.rightGrid_close
#print axioms Manuscript.Mesh.rightGrid_limit
#print axioms Manuscript.Mesh.rightGrid_cadlag

