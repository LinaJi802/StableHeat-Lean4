import checks.MassExpectation
import checks.CreditSum
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

open Selection.Randomized
variable {a d B K β b c η L x v z R : ℝ} {J i : ℕ} {μ ν : State}
  {U : Selection.Rule} {p q : Mark} {S A : Finset Mark}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}
variable {n : Measure Mark} {u : Marks.Coins}

theorem observed (hs : Conditions a d B K U) (hn : IsNoise a P 𝓕 N) (μ : State) :
    ∀ᵐ w ∂P, ∀ u : Marks.Coins, (∀ i, u i ∈ Ioo (0:ℝ) 1) →
      Observed (build a) a B K U.η U.L (levels U.H) U.j U.K d μ (N w) u
        (value U a d μ B K ((bundle hn).extend.config w,u)) := by
  let R := (bundle hn).extend
  have h := R.config_law.quasiMeasurePreserving
  have ha := zero_lt_one.trans hs.ha.1
  filter_upwards [h.ae (candidates hs.ha U.j),h.ae (endpoints ha U.j),
    h.ae (Cut.good hs.ha hs.hd.1 μ),R.reads] with w h₁ h₂ h₃ h₄ u hu
  obtain ⟨S,hc⟩ := h₁
  refine ⟨hu,S,selected U a d μ B K (R.config w) u S,?_,?_,?_⟩
  · exact list_complete (n := N w) ha hc h₂ h₄
  · exact chosen (n := N w) hs h₃ hc u
  exact value_eq (n := N w) hs hc hu μ

theorem observed_joint (hs : Conditions a d B K U) (hn : IsNoise a P 𝓕 N) (μ : State) :
    ∀ᵐ v ∂P.prod Marks.coins,
      Observed (build a) a B K U.η U.L (levels U.H) U.j U.K d μ (N v.1) v.2
        (value U a d μ B K ((bundle hn).extend.config v.1,v.2)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (observed hs hn μ),
    Measure.quasiMeasurePreserving_snd.ae
      (show ∀ᵐ u ∂Marks.coins, ∀ i, u i ∈ Ioo (0:ℝ) 1 from in_range)] with v hv hu
  exact hv _ hu

end Marks

end Manuscript

#print axioms Manuscript.Marks.observed
#print axioms Manuscript.Marks.observed_joint

