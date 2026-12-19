import checks.PointHeatTail
import checks.WindowScaleLimit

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

lemma point_short (ha : a ∈ Ioo (1:ℝ) 2) (hT : T ∈ Ioc (0:ℝ) (1/1000000)) :
    ShortWindow a pointInitial T := by
  refine ⟨ha,point_initial_ne,⟨hT.1,hT.2.trans (by norm_num)⟩,?_⟩
  rw [risk,mass_point_initial,Real.one_rpow,mul_one,mul_one]
  have hh : (8:ℝ)^a ≤ 64 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) ha.2.le).trans ?_
    norm_num [Real.rpow_two]
  exact (mul_le_mul hh hT.2 hT.1.le (by norm_num)).trans (by norm_num)

lemma point_tail_small (hT : T ∈ Ioc (0:ℝ) (1/1000000)) (ht : t ∈ Ioc (0:ℝ) T) :
    tail (box 1) (heatBox t pointInitial) ≤ T / 200000000 := by
  have hv := ht.2.trans hT.2
  refine (point_heat_tail ⟨ht.1.le,hv.trans (by norm_num)⟩).trans ?_
  have hu : 3*t^2 ≤ 1 / 200000000 := by
    nlinarith only [pow_le_pow_left₀ ht.1.le hv 2]
  exact (mul_le_mul ht.2 hu (by positivity) hT.1.le).trans_eq (by ring)

theorem point_covers (hT : T ∈ Ioc (0:ℝ) (1/1000000)) :
    CoversBoth 1 T pointInitial := by
  have hs : earlyTime T ∈ Ioc (0:ℝ) T := by
    unfold earlyTime
    constructor <;> linarith only [hT.1]
  rw [CoversBoth,mass_point_initial]
  exact (add_le_add (point_tail_small hT hs)
    (point_tail_small hT ⟨hT.1,le_rfl⟩)).trans_eq (by ring)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.point_short
#print axioms Manuscript.Mesh.point_tail_small
#print axioms Manuscript.Mesh.point_covers

