import checks.OrderedStatement
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Ordered
open StableHeat

variable {a : ℝ} {μ η : State} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X Y : Path Ω} {v w : Density Ω} {T : ℝ≥0}

theorem interval_iff (R : HalfLine.Rain a P 𝓕) :
    OnInterval a P 𝓕 R.N μ X v T ↔ Statement.EquationOn T R μ X v := by
  constructor
  · rintro ⟨had,hc,hn,hp,hr,he⟩
    exact ⟨had,hc,hn,hp,hr,fun φ hf t ht => (integral_iff R).mp (he φ hf.1 hf.2 t ht)⟩
  intro h
  exact ⟨h.adapted,h.cadlag,h.nonneg,h.predictable,h.represents,
    fun φ hf hk t ht => (integral_iff R).mpr (h.equation φ ⟨hf,hk⟩ t ht)⟩

theorem restrict [IsProbabilityMeasure P] (hn : IsNoise a P 𝓕 N) (ha : a ∈ Ioo (1:ℝ) 2)
    (h : Solution a P 𝓕 N μ X v) (T : ℝ≥0) : OnInterval a P 𝓕 N μ X v T :=
  (interval_iff (bundle hn)).mpr
    (Statement.restricted_equation ha ((solution_iff (bundle hn) ha).mp h) T)

theorem pair_iff (R : HalfLine.Rain a P 𝓕) :
    Pair a P 𝓕 R.N μ η X Y v w ↔ Statement.OrderedPair R μ η X Y v w := by
  rw [Pair,interval_iff,interval_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.high,h.low,h.order⟩⟩

theorem amount_eq (μ : State) : amount μ = ∫ _ : ℝ, (1:ℝ) ∂(μ : Measure ℝ) :=
  (SPDE.eval_one μ).symm

end Ordered

end Manuscript

#print axioms Manuscript.Ordered.interval_iff
#print axioms Manuscript.Ordered.restrict
#print axioms Manuscript.Ordered.pair_iff
#print axioms Manuscript.Ordered.amount_eq

