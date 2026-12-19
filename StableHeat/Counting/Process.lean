import StableHeat.Cloud.Past
import StableHeat.Laws.Determining
import Mathlib.Probability.Independence.InfinitePi

/-! The count-based definition of an adapted Poisson random measure with independent future increments. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}

/-- The Poisson law viewed as a law of extended nonnegative counts. -/
def poisson (r : ℝ≥0∞) := (poissonMeasure r.toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)

instance poisson_prob (r) : IsProbabilityMeasure (poisson r) :=
  ⟨by rw [poisson,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]⟩

def after (s : ℝ) := {p : Mark | s < p.1}
lemma after_meas (s) : MeasurableSet (after s) := measurableSet_lt measurable_const measurable_fst

def later (s : ℝ) (ν : Measure Mark) := ν.restrict (after s)
lemma later_meas (s) : Measurable (later s) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [later,Measure.restrict_apply hB]
  exact Measure.measurable_coe (hB.inter (after_meas _))

/-- An ordinary random measure on the positive-time, positive-size part of
the mark space. Disjoint counts are independent. The entire future random
measure is independent of the current sigma-field. -/
structure Rain (a : ℝ) (P : Measure Ω) (ℱ : Filtration ℝ m) where
  N : Ω → Measure Mark
  usual : ℱ.IsRightContinuous
  complete : ℱ.IsComplete P
  measurable : Measurable N
  support : ∀ᵐ ω ∂P, ∀ᵐ p ∂N ω, 0 < p.1 ∧ 0 < p.2.2
  adapted : ∀ {t : ℝ}, 0 ≤ t → ∀ B : Set Mark, MeasurableSet B →
    (∀ p ∈ B, p.1 ∈ Ioc 0 t) → Measurable[ℱ t] (fun ω => N ω B)
  counts : ∀ B : Set Mark, MeasurableSet B → intensity a B < ∞ →
    P.map (fun ω => N ω B) = poisson (intensity a B)
  disjoint : ∀ {ι : Type} [Fintype ι] (B : ι → Set Mark), (∀ i, MeasurableSet (B i)) →
    (∀ i, intensity a (B i) < ∞) → Pairwise (Disjoint on B) →
    iIndepFun (fun i ω => N ω (B i)) P
  future : ∀ s ≥ 0, Indep (ℱ s) (MeasurableSpace.comap (later s ∘ N) inferInstance) P

lemma cloud_meas : Measurable (Cloud.N : Cloud.World → Measure Mark) :=
  Measure.measurable_of_measurable_coe _ fun _ hB => Cloud.mN_eval hB

def shared (a : ℝ) := (Cloud.base a).map Cloud.N

instance shared_prob (a) : IsProbabilityMeasure (shared a) :=
  ⟨by rw [shared,Measure.map_apply cloud_meas MeasurableSet.univ,preimage_univ,measure_univ]⟩

end StableHeat.Counting

