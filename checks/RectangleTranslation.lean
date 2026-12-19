import checks.TranslationBudget

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ}
variable {x y h c C : ℝ} {B D : ℝ → ℝ → ℝ} {W U : ℝ × ℝ → ℝ}
  {e z q : ℝ × ℝ} {L : Set (ℝ × ℝ)}

def overlapSet (D : Set (ℝ × ℝ)) (T : ℝ) (e : ℝ × ℝ) :=
  {z ∈ D | z.1 ∈ Icc 0 T ∧ (z+e).1 ∈ Icc 0 T}

lemma overlapSet_meas (hl : MeasurableSet L) (T e) :
    MeasurableSet (overlapSet L T e) :=
  hl.inter ((measurable_fst measurableSet_Icc).inter
    ((measurable_fst.add measurable_const) measurableSet_Icc))

lemma shiftCost_mono {D' : Set (ℝ × ℝ)} (ha : 1 < a) (h : L ⊆ D') (hD : volume D' < ∞)
    (T E e) (hE : 0 ≤ E) :
    shiftCost a T L E e ≤ shiftCost a T D' E e := by
  have hp := zero_lt_one.trans ha
  have hq := sub_nonneg.mpr ((div_le_one hp).mpr ha.le)
  have hc := noiseConstant_pos ha
  have hn : 0 ≤ kernelNorm a (translatedDifference (windowK T) e) := ENNReal.toReal_nonneg
  unfold shiftCost
  gcongr
  exact hD.ne

variable [IsProbabilityMeasure P]

lemma expected_occupation (hu : SPDE.Predictable ℱ u)
    (hn : ∀ t w y, 0 ≤ u t w y) (hf : flowPower P T u < ∞) :
    (flowPower P T u).toReal =
       ∫ w, ∫ r in Ioc (0:ℝ) T, ∫ y, u r w y ∂volume ∂volume ∂P := by
  let F := uncurry (Joint.panel u)
  have hi : 0 ≤ᵐ[P.prod (strip T)] F :=
    ae_of_all _ fun p => hn p.2.1 p.1 p.2.2
  have h : Integrable F (P.prod (strip T)) :=
    ⟨(Joint.mpanel hu).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hi).mpr ((field_occupation P T hu).trans_lt hf)⟩
  refine Eq.trans (congrArg ENNReal.toReal (field_occupation P T hu).symm) ?_
  refine Eq.trans (integral_eq_lintegral_of_nonneg_ae hi h.aestronglyMeasurable).symm ?_
  rw [integral_prod _ h]
  exact integral_congr_ae (h.prod_right_ae.mono fun _ hw => integral_prod _ hw)

lemma expected_flowPower (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) (T : ℝ) :
    (flowPower P T (R.field d μ)).toReal =
       ∫ w, ∫ r in Ioc (0:ℝ) T, ∫ y, R.field d μ r w y ∂volume ∂volume ∂P :=
  expected_occupation (R.field_pred d μ) (R.regular ha hd μ).nonneg
    ((Manuscript.Details.power_after_stopping R ha hd μ T).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))

theorem rectangle_translation (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) (hT : 0 ≤ T)
    (hl : MeasurableSet L) (hl' : volume L < ∞) (e) :
    (∫ w, ∫ z in overlapSet L T e,
      |translatedDifference (noisyPart μ (R.field d μ) w) e z| ∂volume ∂P) ≤
    noiseConstant a * (volume.real L)^(1-1/a) *
      (∫ w, ∫ r in Ioc (0:ℝ) T, ∫ y, R.field d μ r w y ∂volume ∂volume ∂P)^(1/a) *
      kernelNorm a (translatedDifference (windowK T) e) := by
  have hs : overlapSet L T e ⊆ L := fun _ h => h.1
  have hm := overlapSet_meas hl T e
  have hb := translation_budget R ha hd μ hT ((measure_mono hs).trans_lt hl')
    (e := e) ((ae_restrict_mem hm).mono fun _ h => ⟨h.2.1.2,h.2.2.2⟩)
  have : IsFiniteMeasure (volume.restrict (overlapSet L T e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hs).trans_lt hl'⟩
  rw [← expected_flowPower R ha hd μ T]
  exact (integral_prod_symm _ hb.int).symm.le.trans <|
    hb.le.trans (shiftCost_mono ha.1 hs hl' _ _ _ ENNReal.toReal_nonneg)

end Details

end Manuscript

#print axioms Manuscript.Details.overlapSet_meas
#print axioms Manuscript.Details.shiftCost_mono
#print axioms Manuscript.Details.expected_flowPower
#print axioms Manuscript.Details.rectangle_translation

