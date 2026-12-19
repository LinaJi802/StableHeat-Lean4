import checks.GreedyStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
def MeanScore {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Measure Mark)
    (F : Cutoff.Construction) (a η L : ℝ) (H : Levels) (J : ℕ) (D : Set State) (d : ℝ)
    (μ : State) :=
  ∫⁻ z in area, (∫⁻ w, ENNReal.ofReal (score F a η L H J D d μ (N w) z.1 z.2) ∂P) ∂spaceTime

def Observed (F : Cutoff.Construction) (a B K η L : ℝ) (H : Levels) (J : ℕ) (D : Set State)
    (d : ℝ) (μ : State) (n : Measure Mark) (u : Coins) (r : ℝ) : Prop :=
  (∀ i, u i ∈ Ioo (0:ℝ) 1) ∧ ∃ S A, ListOfPoints a J n S ∧ Chosen F a B K η L H J D d μ n u S A ∧
    r = ∑ p ∈ A, massAt F a d μ J n p

/-- The random variable V is identified with the finite sum over the
greedily accepted points. Independent uniform coins have the infinite
product law. In particular the levels and constants are independent of
the choice of the filtered probability space. -/
def Expected (F : Cutoff.Construction) (a B K η L : ℝ) (H : Levels) (J : ℕ) (D : Set State)
    (d : ℝ) (μ : State) (b c : ℝ) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}, IsNoise a P 𝓕 N →
    ENNReal.ofReal (b * Scales.grid J ^ rho a) ≤ MeanScore P N F a η L H J D d μ ∧
    ∃ V : Ω × Coins → ℝ, Integrable V (P.prod coins) ∧ c ≤ (∫ v, V v ∂P.prod coins) ∧
      ∀ᵐ v ∂P.prod coins, Observed F a B K η L H J D d μ (N v.1) v.2 (V v)

end Marks

end Manuscript

#print axioms Manuscript.Marks.MeanScore
#print axioms Manuscript.Marks.Observed
#print axioms Manuscript.Marks.Expected

