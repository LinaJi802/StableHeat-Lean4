import checks.MarkedAmounts

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {R : Ω × Mark → ℝ≥0∞}

variable {w : Ω} {p : Mark} {ν : Measure Mark}

namespace FiniteTotal
variable (h : FiniteTotal N J T w)
include h

lemma right (ht : t ≤ T) :
    Tendsto (fun r => collected N J r w) (𝓝[Icc t T] t) (𝓝 (collected N J t w)) := by
  have hu := before_right h.int t
  have hv := continuousWithinAt_Ioi_iff_Ici.mp hu
  rw [← h.increment ht]
  refine (hv.tendsto.mono_left (nhdsWithin_mono _ Icc_subset_Ici_self)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact h.increment hr.2

lemma left (ht : t ≤ T) :
    Tendsto (fun r => collected N J r w) (𝓝[<] t) (𝓝 (oldCollected N J t w)) := by
  rw [← h.previous ht]
  apply (before_left h.int t).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact h.increment ((le_of_lt hr).trans ht)

lemma leap (ht : t ∈ Ioc 0 T) :
    collected N J t w - oldCollected N J t w =
      ∫ p in Cloud.level t, J (w,p) ∂N.N w := by
  rw [← h.increment ht.2,← h.previous ht.2,before_diff h.int,
    Measure.restrict_restrict_of_subset (show Cloud.level t ⊆ markSpan 0 T by
      intro p hp
      change p.1 ∈ Ioc 0 T
      exact (show p.1 = t from hp).symm ▸ ht)]

lemma single (hs : SimpleMarks (N.N w)) (ht : p.1 ∈ Ioc 0 T) (hp : N.N w {p} ≠ 0) :
    collected N J p.1 w - oldCollected N J p.1 w = J (w,p) := by
  rw [h.leap ht,hs.level_eq hp,integral_dirac]

lemma noPoint (ht : t ∈ Ioc 0 T) (hn : N.N w (Cloud.level t) = 0) :
    collected N J t w = oldCollected N J t w :=
  sub_eq_zero.mp ((h.leap ht).trans (setIntegral_measure_zero _ hn))

end FiniteTotal

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.FiniteTotal.right
#print axioms StableHeat.Growth.Sampling.Quadratic.FiniteTotal.left
#print axioms StableHeat.Growth.Sampling.Quadratic.FiniteTotal.single
#print axioms StableHeat.Growth.Sampling.Quadratic.FiniteTotal.noPoint

