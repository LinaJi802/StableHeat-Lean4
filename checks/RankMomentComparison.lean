import checks.RankedNonnegative

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}

def liftValue (a : ℝ) (X : Outcome → ℝ) (o : Draw a) := X (forget (sample a) o)

def LiftBound (a : ℝ) (j k : ℕ) (X Y : Outcome → ℝ) (C : ℝ) :=
  ∀ {A}, Trace a j k A → (∫⁻ o in A, ENNReal.ofReal (X o) ∂sample a) ≤
    ENNReal.ofReal C * ∫⁻ o in A, ENNReal.ofReal (Y o) ∂sample a

theorem real_pair (h : AtRanks a j I (amount f) (amount g₀) (ENNReal.ofReal C)) (i k) :
    LiftBound a j k (valued a j i k I f) (valued a j i k I g₀) C := by
  intro A hA
  simp only [valued_real]
  exact h hA

theorem real_success
    (h : AtRanks a U.j I (successes U a d μ B K H) (amount g₀) (ENNReal.ofReal C)) (i k) :
    LiftBound a U.j k (unitEvent (positions a U.j i k I ∩ joined U a d μ B K H i k))
      (valued a U.j i k I g₀) C := by
  intro A hA
  simp only [success_real,valued_real]
  exact h hA

lemma full_trace (a j k) : Trace a j k univ :=
  ⟨MeasurableSet.univ,fun _ _ _ => Iff.rfl⟩

lemma LiftBound.integrable (h : LiftBound a j k X Y C)
    (hm : Measurable X) (hn : 0 ≤ᵐ[sample a] X) (hi : Integrable Y (sample a)) :
    Integrable X (sample a) := by
  have he := h (full_trace a j k)
  rw [Measure.restrict_univ] at he
  refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr (he.trans_lt ?_)⟩
  have hb : 0 ≤ᵐ[sample a] fun o => |Y o| := ae_of_all _ fun _ => abs_nonneg _
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (lintegral_mono ?_)
    ((hasFiniteIntegral_iff_ofReal hb).mp hi.abs.2))
  exact fun _ => ENNReal.ofReal_le_ofReal (le_abs_self _)

lemma LiftBound.real_le (h : LiftBound a j k X Y C) (hc : 0 ≤ C)
    (hx : 0 ≤ᵐ[sample a] X) (hy : 0 ≤ᵐ[sample a] Y)
    (hi : Integrable X (sample a)) (hj : Integrable Y (sample a)) (he : Trace a j k A) :
    (∫ o in A, X o ∂sample a) ≤ C * ∫ o in A, Y o ∂sample a := by
  have hh := h he
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_restrict_of_ae hx),
    ← ofReal_integral_eq_lintegral_ofReal hj.integrableOn (ae_restrict_of_ae hy),
    ← ENNReal.ofReal_mul hc] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (integral_nonneg_of_ae
    (ae_restrict_of_ae hy)))).mp hh

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.real_pair
#print axioms StableHeat.Cut.Ranked.real_success
#print axioms StableHeat.Cut.Ranked.LiftBound.integrable
#print axioms StableHeat.Cut.Ranked.LiftBound.real_le

