import StableHeat.Strong.Layer
import StableHeat.Strong.Fee

/-! Pathwise space-time L¹ convergence along the joint coupling. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {X : Path Ω}
  {u v : Density Ω} {P : Measure Ω} [IsProbabilityMeasure P]

lemma portion_error (ha : a ∈ Ioo (1:ℝ) 2)
    (hu : Predictable ℱ u) (hn : ∀ t w x, 0 ≤ u t w x)
    (hm : Measurable (uncurry (portion ha μ j k X)))
    (hb : Budget (spanTime T) (fee ha μ j k) ε)
    (he : ∀ t > 0, Budget (volume.prod P) (fun z => u t z.2 z.1) (mass μ))
    (hg : ∀ t > 0, Budget (volume.prod P) (loss u (forecast ha μ j X) t) (meter μ j t)) :
    Budget ((strip T).prod P) (fun z => |panel u z.2 z.1 - portion ha μ j k X z.2 z.1|) ε := by
  refine layer (continuous_abs.measurable.comp (((mpanel hu).comp measurable_swap).sub
    (hm.comp measurable_swap))) (fun _ => abs_nonneg _) hb (fun t ht => ?_)
  by_cases h : index ha μ j t < k
  · simp only [portion,fee,ite_eq_left h]
    exact hg t ht
  · simp only [portion,fee,ite_eq_right h,panel,sub_zero,abs_of_nonneg (hn _ _ _)]
    exact he t ht

namespace Run
variable (R : Run a μ d)

theorem strong (T) : Strong (base a) (strip T)
    (fun n => panel (Cut.density a (d n) μ)) (panel R.u) := by
  refine Strong.by_prod (fun _ => mpanel (Cut.predictable _ _ _)) (mpanel R.pred_u)
    (fun n => (cut_panel R.ha (R.hd n) μ T).int.prod_left_ae)
    (R.u_panel T).int.prod_left_ae fun ε he => ?_
  obtain ⟨j,k,hk⟩ := pick_fee R.ha μ T he
  have hh := R.strong_portion T j k
  exact ⟨_,_,hh,fun n => portion_error R.ha (Cut.predictable _ _ _) (Cut.density_nn _ _ _)
    (hh.meas n) hk (fun _ => cut_slice R.ha (R.hd n) μ) (fun _ => R.approx_loss j n),
    portion_error R.ha R.pred_u R.u_nn hh.limit_meas hk
      (fun _ => R.u_slice) (fun _ => R.view_loss j)⟩

end Run
end StableHeat.Joint

