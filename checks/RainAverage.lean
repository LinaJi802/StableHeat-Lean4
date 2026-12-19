import checks.RainFactor

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint Cloud
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} [IsProbabilityMeasure P]

variable {A : Set Ω} {D : Set (Measure StableHeat.Mark)} {Z : World → ℝ}


def rebuild (a : ℝ) (Z : World → ℝ) (q : Measure StableHeat.Mark × Measure StableHeat.Mark) :=
  Z (bins a (q.1+q.2))

def rainAverage (R : Rain a P ℱ) (s : ℝ) (Z : World → ℝ) (b : Measure StableHeat.Mark) :=
  ∫ c, rebuild a Z (b,c) ∂P.map (Counting.later s ∘ R.N)

lemma rebuild_meas (a) (hm : Measurable Z) : Measurable (rebuild a Z) :=
  hm.comp ((mbins a).comp maddMeasures)

lemma average_meas (R : Rain a P ℱ) (s) (hm : Measurable Z) :
    Measurable (rainAverage R s Z) :=
  (rebuild_meas a hm).stronglyMeasurable.integral_prod_right'.measurable

lemma average_set (R : Rain a P ℱ) (hs : 0 ≤ s) (hm : Measurable Z)
    (hi : Integrable Z (base a)) (hA : MeasurableSet[ℱ s] A) :
    IntegrableOn (rainAverage R s Z ∘ (early s ∘ R.N)) A P ∧
    (∫ w in A, Z (R.config w) ∂P) =
    ∫ w in A, rainAverage R s Z (early s (R.N w)) ∂P := by
  let X := early s ∘ R.N
  let Y := Counting.later s ∘ R.N
  let V := fun w => (X w,Y w)
  have he : Z ∘ R.config =ᵐ[P.restrict A] rebuild a Z ∘ V := by
    refine ae_restrict_of_ae ?_
    filter_upwards [R.split s] with w hw
    simp only [comp_apply,V,X,Y,rebuild,hw,Rain.config]
  have hv := rain_factor R hs hA
  have hj : Integrable (rebuild a Z) (((P.restrict A).map X).prod (P.map Y)) :=
    (hv.integrable_comp (rebuild_meas a hm).aestronglyMeasurable).mp
      ((R.config_law.integrable_comp_of_integrable hi).integrableOn.congr he)
  have hx := (R.early_meas hs).mono (ℱ.le s) le_rfl
  have hg := (average_meas R s hm).aestronglyMeasurable (μ := (P.restrict A).map X)
  constructor
  · exact (integrable_map_measure hg hx.aemeasurable).mp hj.integral_prod_left
  refine (integral_congr_ae he).trans ?_
  change (∫ w in A, rebuild a Z (V w) ∂P) = ∫ w in A, rainAverage R s Z (X w) ∂P
  have hc := integral_map (μ := P.restrict A) hv.measurable.aemeasurable
    (rebuild_meas a hm).aestronglyMeasurable
  rw [hv.map_eq,integral_prod _ hj] at hc
  exact hc.symm.trans (integral_map hx.aemeasurable hg)

end Details

end Manuscript

#print axioms Manuscript.Details.rebuild_meas
#print axioms Manuscript.Details.average_meas
#print axioms Manuscript.Details.average_set

