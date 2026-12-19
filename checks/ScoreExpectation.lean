import checks.ReadAccepted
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

theorem mean_eq (U : Selection.Rule) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hn : IsNoise a P 𝓕 N) (μ : State) :
    MeanScore P N (build a) a U.η U.L (levels U.H) U.j U.K d μ = scoreMean U a d μ := by
  have h := (bundle hn).extend.config_law
  change _ = ∫⁻ z in area, projected U a d μ z ∂spaceTime
  unfold MeanScore
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet area from box_meas)] with z hz
  have ht : 0 < z.1 := zero_lt_one.trans_le (box_time hz).1
  have hm : Measurable (fun ω => ENNReal.ofReal (rating U a d μ ω z.1 z.2)) :=
    (mrating U a d μ measurable_id' measurable_const measurable_const).ennreal_ofReal
  refine Eq.trans (lintegral_congr_ae ?_) (h.lintegral_comp hm)
  filter_upwards [h.quasiMeasurePreserving.ae (Cut.good ha hd μ)] with w hw
  exact congrArg ENNReal.ofReal (score_eq U (zero_lt_one.trans ha.1) hd (n := N w) hw ht _)

theorem integral_preserved {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {p : Measure E} {q : Measure G} {f : E → G} {g : G → ℝ}
    (h : MeasurePreserving f p q) (hi : Integrable g q) :
    Integrable (g ∘ f) p ∧ (∫ w, (g ∘ f) w ∂p) = ∫ w, g w ∂q := by
  refine ⟨(h.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  have hg : AEStronglyMeasurable g (p.map f) := h.map_eq.symm ▸ hi.aestronglyMeasurable
  exact (integral_map h.measurable.aemeasurable hg).symm.trans (by rw [h.map_eq])

end Marks

end Manuscript

#print axioms Manuscript.Marks.mean_eq
#print axioms Manuscript.Marks.integral_preserved

