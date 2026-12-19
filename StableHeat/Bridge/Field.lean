import StableHeat.Bridge.Modular

/-! Predictability and integrability of the limit integrand, with uniform control of the approximation cost. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}

variable {G H : Poisson.Field Space} {Y : ℕ → Poisson.Field World}

open SPDE.Dynkin
variable {x y z b : ℝ} {U V : ℝ × ℝ → ℝ}


namespace Run
variable (R : Run a μ d)


def input (R : Run a μ d) (s t) (f : ℝ → ℝ) (w : Space) :=
  shape a s t f (panel R.u w)

lemma input_known (s t) (hf : Measurable f) :
    Known (stages a) (R.input s t f) := by
  let _ := predict (stages a)
  have hp := predict_mark (stages a)
  exact Measurable.ite (hp.fst measurableSet_Ioc) (((hf.comp hp.snd.fst).mul
    ((predict_field R.pred_u).pow measurable_const)).mul hp.snd.snd) measurable_const

lemma input_time (s t f w) (p : Mark) (hp : p.1 ∉ Ioc s t) : R.input s t f w p = 0 :=
  ite_eq_right hp

lemma input_pos (hf : ∀ x, 0 ≤ f x) (s t w) :
    ∀ᵐ p ∂intensity a, 0 ≤ R.input s t f w p := by
  have he : ∀ᵐ q ∂(volume : Measure ℝ).prod (nu a), 0 < q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)
  have hz : ∀ᵐ p ∂intensity a, 0 < p.2.2 := Measure.quasiMeasurePreserving_snd.ae he
  filter_upwards [hz] with p hp
  unfold input shape
  split
  · exact mul_nonneg (mul_nonneg (hf _) (root_nonneg _ (R.u_nn _ _ _))) hp.le
  · exact le_rfl

lemma input_int (hs : 0 ≤ s) (t) (hf : BB f) :
    Integrable (fun q => toll (uncurry (R.input s t f) q)) ((dist a).prod (intensity a)) := by
  obtain ⟨C,hC⟩ := hf.bound
  have hp := rpow_nonneg ((abs_nonneg _).trans (hC 0)) a
  have hm : Measurable (fun q => toll (uncurry (R.input s t f) q)) :=
    toll_cont.measurable.comp (R.input_known s t hf.meas).meas
  have hb : Budget (dist a) (fun w => C^a * ∫ z, panel R.u w z ∂strip t)
      (C^a*((spanTime t).real univ * mass μ)) := (R.u_panel t).integrate.scale hp
  refine (Budget.prod (ν := intensity a) hm (ae_of_all _ fun _ => toll_nn _) hb ?_).int
  filter_upwards [(R.strong t).limit_int] with w hw
  have hu : Measurable (panel R.u w) := R.pred_u.section w
  have hn : ∀ z, 0 ≤ panel R.u w z := fun z => R.u_nn z.1 w z.2
  exact shape_bound (U := panel R.u w) R.ha hs hf.meas hC hu hn hw

include R
lemma chargeUI (hs : 0 ≤ s) (hf : BB f) (h : Matched a s t G Y) :
    UI (base a) (fun n => charge a (single a (d n) μ s t f) (Y n)) := by
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨B,hB⟩ := h.bounded
  have hu := (((R.averagedUI t).mul_const (C^a)).add
    (UI.fixed (P := base a) measurable_const (integrable_const B))).mul_const 4
  refine hu.mono (fun n => charge_meas a (single_meas _ _ _ _ _ hf.meas)
    (h.plan n).measurable) (fun n => ?_)
  filter_upwards [(R.strong t).int n] with w hw
  rw [abs_of_nonneg (charge_nn _ _ _ _)]
  have hm : Measurable (single a (d n) μ s t f w) :=
    (single_meas _ _ _ _ _ hf.meas).comp (measurable_const.prodMk measurable_id')
  have hk : Measurable (Y n w) :=
    (h.plan n).measurable.comp (measurable_const.prodMk measurable_id')
  exact (mod_sub hm hk (single_bound R.ha (R.hd n) hs hf.meas hC hw)
    (toll_budget (fibre (h.plan n) w) (hB n w))).le.trans (le_abs_self _)

end Run
end StableHeat.Joint

