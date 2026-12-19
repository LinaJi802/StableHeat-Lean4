import checks.GridSource

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Joint
variable {a h x y τ T s t r C B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ} {Z : Ω → ℝ}
open SPDE.Grid

theorem curve_test (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hc : SPDE.Curve T f d) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    LocalIntegral N₀ s t (movingSource a u f s t)
      (fun w => movingI (SPDE.path X w) T f d s t) := by
  obtain ⟨B,_,hb⟩ := hc.base.bound
  have he : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht
  refine moving_closed hx ha hs hst (B := B) (F := leftField f s t)
    (X' := fun k w => approxI (SPDE.path X w) T T f d s t k)
    (grid_source hx ha hc hs hst ht) ?_ ?_ ?_
  · exact fun n r hr => hb _ (he (cells n hr).1)
  · intro r hr y
    exact (((hc.base.time y).mono he) r (Ioc_subset_Icc_self hr)).tendsto.comp
      (converges hr).1
  filter_upwards [hx.cadlag] with w hw
  exact hc.limitI (q := SPDE.path X w) hw hs hst ht (hs.trans (hst.trans ht))

lemma movingI_zero {p : ℝ → State} (hst : s ≤ t)
    (hd : ∀ r, d r = fun y => -(1/2:ℝ) * lap (f r) y) :
    movingI p t f d s t = SPDE.eval (p t) (f t) - SPDE.eval (p s) (f s) := by
  have he : (∫ r in Ioc s t, SPDE.eval (p (min r t)) (d r)) =
      -(1/2:ℝ) * ∫ r in Ioc s t, SPDE.eval (p r) (Lap f r) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    rw [min_eq_left hr.2,hd,SPDE.eval,integral_const_mul]
    rfl
  rw [movingI,he,change,min_self,min_eq_left hst]
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.curve_test
#print axioms Manuscript.Details.movingI_zero

