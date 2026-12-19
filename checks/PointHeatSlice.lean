import checks.PointHeatFourth

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

lemma outside_unit (ht : t ∈ Ioc (0:ℝ) 1) (hx : (t,x) ∈ (box 1)ᶜ) : 1 ≤ x^4 := by
  have hu : 1 ≤ |x| := by
    by_contra! h
    have hb := abs_lt.mp h
    apply hx
    simp only [box,Nat.cast_one,Set.mem_prod,mem_Ioc]
    exact ⟨⟨(neg_one_lt_zero.trans ht.1),ht.2⟩,hb.1,hb.2.le⟩
  simpa only [Even.pow_abs (by decide : Even 4)] using one_le_pow₀ (n := 4) hu

def unitRemainder :=
  (box 1)ᶜ.indicator (fun z : ℝ × ℝ => SPDE.M z.1 z.2 pointInitial)

lemma unit_rem_meas : Measurable unitRemainder :=
  (Physical.mM measurable_const measurable_fst measurable_snd).indicator (box_meas _).compl

lemma unit_rem_nn (ht : 0 < t) (x) : 0 ≤ unitRemainder (t,x) :=
  by
    by_cases h : (t,x) ∈ (box 1)ᶜ
    · simp only [unitRemainder,indicator_of_mem h,point_heat]
      exact (Heat.K_pos ht _).le
    exact (indicator_of_notMem h _).symm.le

theorem unit_slice (ht : t ∈ Ioc (0:ℝ) T) (hT : T ≤ 1) :
    Budget volume (fun x => unitRemainder (t,x)) (3*T^2) := by
  refine ((point_fourth_budget ht.1).bigger (by nlinarith [ht.1,ht.2] : 3*t^2 ≤ 3*T^2)).mono
    (unit_rem_meas.comp (measurable_const.prodMk measurable_id))
    (ae_of_all _ (unit_rem_nn ht.1)) (ae_of_all _ fun x => ?_)
  have hp : 0 ≤ SPDE.M t x pointInitial := by rw [point_heat]; exact (Heat.K_pos ht.1 _).le
  by_cases hx : (t,x) ∈ (box 1)ᶜ
  · simp only [unitRemainder,indicator_of_mem hx]
    exact le_mul_of_one_le_right hp (outside_unit ⟨ht.1,ht.2.trans hT⟩ hx)
  simp only [unitRemainder,indicator_of_notMem hx]
  exact mul_nonneg hp (by positivity)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.outside_unit
#print axioms Manuscript.Mesh.unit_rem_meas
#print axioms Manuscript.Mesh.unit_rem_nn
#print axioms Manuscript.Mesh.unit_slice

