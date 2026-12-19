import checks.PointDistribution
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

variable {a s τ b c C J η h x y : ℝ} {μ : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω}
  {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {𝓖 : Filtration ℝ≥0 m'} {N' : Ω' → Measure Mark} {Y : Path Ω'} {u₀ : Density Ω'}

lemma heatMeasure_meas (h x : ℝ) :
    Measurable (fun ν : State => heatMeasure (ν : Measure ℝ) h x) := by
  unfold heatMeasure
  change Measurable (fun ν : State => ∫ y, Statement.kernel h (x-y) ∂(ν : Measure ℝ))
  simp only [Statement.kernel_sub]
  exact Physical.mM measurable_id' measurable_const measurable_const

theorem lemma25 : Lemma25.{u} := by
  intro a ha μ τ hτ
  obtain ⟨Ω,m,P,hP,𝓕,N,X,v,hn,S⟩ := existence a ha μ
  obtain ⟨C,hC,hb⟩ := Statement.small_density ((solution_iff (bundle hn) ha).mp S) ha hτ
  refine ⟨C,hC,?_⟩
  intro Ω' m' Q hQ 𝓖 N' Y u₀ hn' S'
  filter_upwards [point_distribution ha hn S hn' S',hb] with z he hz ht b hp
  have hh := (he.comp measurable_snd).measure_mem_eq (measurableSet_Ioc (a := 0) (b := b))
  exact (congrArg ENNReal.toReal hh).symm.trans_le (hz ht b hp)

theorem uniform_small (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) (hτ : 0 < τ) :
  ∃ C > 0,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω},
    IsNoise a P 𝓕 N → Solution a P 𝓕 N μ X v →
    ∀ s ≥ τ, ∀ h > 0, ∀ b ∈ Ioc (0:ℝ) (h^gamma a), ∀ x,
      P.real {w | smooth X s h x w ∈ Ioc (b/2) b} ≤
        C*(h^rho a*(1+log (h^gamma a/b))^(Λ a+1/2)) := by
  obtain ⟨Ω,m,P,hP,𝓕,N,X,v,hn,S⟩ := existence a ha μ
  obtain ⟨C,hC,hb⟩ := Statement.very_small ((solution_iff (bundle hn) ha).mp S) ha hτ
  refine ⟨C,hC,?_⟩
  intro Ω' m' Q hQ 𝓖 N' Y u₀ hn' S' s hs h hh b h₁ x
  have he := (state_distribution ha hn S hn' S' s.toNNReal).comp (heatMeasure_meas h x)
  have he' := he.measure_mem_eq (measurableSet_Ioc (a := b/2) (b := b))
  exact (congrArg ENNReal.toReal he').symm.trans_le (hb s hs h hh b h₁ x)

end Manuscript

#print axioms Manuscript.lemma25
#print axioms Manuscript.uniform_small

