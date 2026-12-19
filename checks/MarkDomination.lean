import checks.CompactMarks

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

lemma toll_bounded_factor (h : |x| ≤ B) (y : ℝ) :
    toll (x*y) ≤ (B^2+B)*(4*toll y) := by
  have he : toll (x*y) = toll (|x| * y) := by simp only [toll,abs_mul,abs_abs]
  rw [he]
  exact (toll_scaled (abs_nonneg x) y).trans (mul_le_mul_of_nonneg_right
    (add_le_add (pow_le_pow_left₀ (abs_nonneg _) h _) h)
    (mul_nonneg (by norm_num) (toll_nn _)))

lemma MarkInput.constant (h : MarkInput a s t f) (c : ℝ) :
    Integrable (fun p => toll (c*f p)) (StableHeat.intensity a) := by
  refine ((h.cost.const_mul 4).const_mul (|c|^2+|c|)).mono'
    (toll_cont.measurable.comp (measurable_const.mul h.meas)).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (toll_nn _)]
  exact toll_bounded_factor le_rfl _

lemma mark_domination (hx : |x| ≤ B) (hy : |y| ≤ B) (f : StableHeat.Mark → ℝ)
    (n : ℕ) (p : StableHeat.Mark) :
    toll (x*compactMarks n f p - y*f p) ≤ ((2*B)^2+2*B)*(4*toll (f p)) := by
  unfold compactMarks
  by_cases hp : p ∈ {p : StableHeat.Mark | p.2.2 ∈ markWindow n}
  · rw [indicator_of_mem hp,← sub_mul]
    exact toll_bounded_factor ((abs_sub _ _).trans ((add_le_add hx hy).trans_eq (two_mul B).symm)) _
  rw [indicator_of_notMem hp,mul_zero,zero_sub,← neg_mul]
  exact toll_bounded_factor (by rw [abs_neg]; linarith [abs_nonneg x]) _

lemma MarkInput.limit (h : MarkInput a s t f) (hk : Tendsto k atTop atTop)
    (he : Tendsto E atTop (𝓝 c)) (hb : ∀ n, |E n| ≤ B) (hc : |c| ≤ B) :
    Tendsto (fun n => ∫ p, toll (E n*compactMarks (k n) f p - c*f p) ∂StableHeat.intensity a)
      atTop (𝓝 0) := by
  rw [← integral_zero StableHeat.Mark ℝ (μ := StableHeat.intensity a)]
  refine tendsto_integral_of_dominated_convergence
    (fun p => ((2*B)^2+2*B)*(4*toll (f p))) ?_
    ((h.cost.const_mul 4).const_mul _) ?_ ?_
  · intro n
    exact (toll_cont.measurable.comp
      ((measurable_const.mul (h.compact _).meas).sub
        (measurable_const.mul h.meas))).aestronglyMeasurable
  · exact fun n => ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (toll_nn _)]
      exact mark_domination (hb _) hc _ _ _
  filter_upwards [mark_eventually a f] with p hp
  have hu := toll_cont.continuousAt.tendsto.comp
    ((he.mul_const (f p)).sub_const (c*f p))
  rw [sub_self,show toll 0 = 0 by simp [toll]] at hu
  exact hu.congr' ((hk.eventually hp).mono fun n hn => by simp only [hn,comp_apply])

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.toll_bounded_factor
#print axioms Manuscript.Mesh.MarkInput.constant
#print axioms Manuscript.Mesh.mark_domination
#print axioms Manuscript.Mesh.MarkInput.limit

