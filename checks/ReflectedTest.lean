import checks.SplitQuotient
import StableHeat.Statement.Reflection

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE
variable {a η t L : ℝ} {f : ℝ → ℝ}

theorem reflect_heat (hf : Measurable f) (y t x : ℝ) :
    Heat.P t (fun w => f (y-w)) x = Heat.P t f (y-x) := by
  have hg : MeasurePreserving (fun w : ℝ => -w) Form.m Form.m :=
    ⟨measurable_neg,by simp [Form.m,ProbabilityTheory.gaussianReal_map_neg]⟩
  let F := fun w => f (y-x + √t*w)
  have hu : (∫ w, F (-w) ∂Form.m) = ∫ w, F w ∂Form.m := by
    conv_rhs => rw [← hg.map_eq]
    exact (integral_map hg.measurable.aemeasurable
      (show AEStronglyMeasurable F _ from (by unfold F; fun_prop : Measurable F).aestronglyMeasurable)).symm
  simpa only [F,show ∀ w, y-x+√t*(-w) = y-(x+√t*w) from fun w => by ring] using! hu

theorem reflect_data (hf : Data f) (y : ℝ) : Data (fun w => f (y-w)) := by
  obtain ⟨C,h⟩ := hf.bound
  exact ⟨⟨hf.meas.comp (measurable_const.sub measurable_id),C,fun _ => h _⟩,fun _ => hf.nn _⟩

theorem reflect_solution (hf : Data f) (ha : a ∈ Ioo (1:ℝ) 2) (y t x : ℝ) :
    functionV a (fun w => f (y-w)) t x = functionV a f t (y-x) := by
  rcases lt_or_ge 0 t with ht | ht
  · have hu := hf.mild ha
    have d := reflect_data hf y
    refine congrFun (Heat.unique (v := fun s w => functionV a f s (y-w)) ha
      (Free.of_function d.toBB d.nn) (d.mild ha) ?_ ht) _
    apply Mild.of_standard
    · exact hu.meas.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
    · exact fun s hs _ => hu.nn _ hs _
    intro s hs w
    rw [hu.standard hs,datum,datum,reflect_heat hf.meas]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun r _ =>
      (reflect_heat (f := fun z => functionV a f r z ^ a)
        ((hf.sol ha r).meas.pow_const a) y (s-r) w).symm
  · rw [functionV_nonpos ht,functionV_nonpos ht]

theorem reflected_flow (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L)
    (hη : 0 < η) (ht : 0 < t) (y z : ℝ) :
    let u := functionV a (fun w => pointV a L η (y-w)) t z
    u ≤ functionV a (fun w => L*heatTest η y w) t z ∧
    u = functionV a (pointV a L η) t (y-z) ∧
    functionV a (pointV a L η) t (y-z) = pointV a L (t+η) (y-z) := by
  have hd := pointV_data ha hL hη
  refine ⟨(reflect_data hd y).ordered ((heatTest_data hη y).scale hL) ha ?_ t z,
      reflect_solution hd ha y t z, by rw [point_flow ha hL hη ht]⟩
  intro w
  rw [← neg_sub w y,Statement.pointV_even ha hL hη]
  exact (point_mild ha hL).within.le η hη (w-y)

end Details

end Manuscript

#print axioms Manuscript.Details.reflect_heat
#print axioms Manuscript.Details.reflect_solution
#print axioms Manuscript.Details.reflected_flow

