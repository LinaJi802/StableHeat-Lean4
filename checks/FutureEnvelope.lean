import checks.FutureLaw
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

open Ordered
variable {a d B K β b c η L x v z R : ℝ} {J i : ℕ} {μ ν : State}
  {U : Selection.Rule} {p q : Mark} {S A : Finset Mark}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}
variable {r w cStar : ℝ} {X₀ Y₀ : State}

theorem future (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (ho : (Y₀ : Measure ℝ) ≤ X₀)
    (hq : IsProbabilityMeasure (Cut.biased a d X₀ Y₀ r))
    (he : Growth.Likely (Cut.biased a d X₀ Y₀ r) (1/5)
      (Growth.LowerPath (Cut.excess a d X₀ Y₀) J β cStar)) :
    Future.{u} (build a) a d β cStar J X₀ Y₀ r := by
  intro Ω m P hP 𝓕 N hn
  let X := (build a).process N X₀ d
  let Y := (build a).process N Y₀ d
  let Q := sizeBias P X Y r
  let E := Growth.LowerPath (Cut.excess a d X₀ Y₀) J β cStar
  let f := (bundle hn).extend.config
  let good := fun w => ∀ s ∈ Icc (0:ℝ) (1-Scales.grid J),
    cStar*(Scales.grid J+s)^β ≤ difference X Y s w
  have hp := future_law hn d X₀ Y₀ r
  have hQ : IsProbabilityMeasure Q := by
    constructor
    have eq := hp.measure_preimage (MeasurableSet.univ.nullMeasurableSet)
    rw [preimage_univ,hq.measure_univ] at eq
    exact eq
  have hg : good = E ∘ f := by
    funext w
    apply propext
    exact ⟨fun hg s hs => (hg s hs).trans_eq (future_difference hn d _ _ hs.1 w),
      fun hg s hs => (hg s hs).trans_eq (future_difference hn d _ _ hs.1 w).symm⟩
  have hb : Growth.Likely Q (1/5) good := by
    rw [hg]
    exact (ENNReal.toReal_mono (measure_ne_top _ _)
      (hp.measure_preimage_le {w | ¬E w})).trans he
  have H := regular ha hn d hd
  exact ⟨(H X₀).1,(H Y₀).1,(H Y₀).2 X₀ ho,hQ,hb,(by norm_num : (4:ℝ)/5 ≤ 1-1/5).trans hb.lower⟩

end Marks

end Manuscript

#print axioms Manuscript.Marks.future

