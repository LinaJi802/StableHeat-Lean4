import StableHeat.Bridge.Truncate

/-! Modular inequalities, for both pathwise and expected costs. -/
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


section
variable {E : Type*} [MeasurableSpace E] {m : Measure E} {X Z W : E → ℝ} {B : ℝ}

lemma toll_sub (x y : ℝ) : toll (x-y) ≤ 4*(toll x + toll y) := by
  simpa only [sub_eq_add_neg,toll,abs_neg] using κ_sum x (-y)

lemma toll_tri (x y z : ℝ) : toll (x-z) ≤ 4*(toll (x-y)+toll (y-z)) := by
  simpa only [sub_add_sub_cancel,toll] using κ_sum (x-y) (y-z)

lemma mod_sub (hx : Measurable X) (hz : Measurable Z)
    (hu : Budget m (fun w => toll (X w)) B) (hv : Budget m (fun w => toll (Z w)) C) :
    Budget m (fun w => toll (X w-Z w)) (4*(B+C)) :=
  ((hu.add hv).scale (by norm_num : (0:ℝ) ≤ 4)).mono
    (toll_cont.measurable.comp (hx.sub hz)) (ae_of_all _ fun _ => toll_nn _)
    (ae_of_all _ fun _ => toll_sub _ _)

lemma mod_tri (hx : Measurable X) (hw : Measurable W)
    (hu : Budget m (fun w => toll (X w-Z w)) B) (hv : Budget m (fun w => toll (Z w-W w)) C) :
    Budget m (fun w => toll (X w-W w)) (4*(B+C)) :=
  ((hu.add hv).scale (by norm_num : (0:ℝ) ≤ 4)).mono
    (toll_cont.measurable.comp (hx.sub hw)) (ae_of_all _ fun _ => toll_nn _)
    (ae_of_all _ fun _ => toll_tri _ _ _)

lemma toll_budget (hi : Integrable X m) (hh : (∫ w, |X w| ∂m) ≤ B) :
    Budget m (fun w => toll (X w)) B :=
  ⟨ae_of_all _ fun _ => toll_nn _,toll_int hi,
    (integral_mono (toll_int hi) hi.abs (fun _ => toll_le _)).trans hh⟩

lemma as_budget (hi : Integrable (fun w => toll (X w)) m) :
    Budget m (fun w => toll (X w)) (∫ w, toll (X w) ∂m) :=
  ⟨ae_of_all _ fun _ => toll_nn _,hi,le_rfl⟩

lemma mod_int (hx : Measurable X) (hz : Measurable Z)
    (hu : Integrable (fun w => toll (X w)) m) (hv : Integrable (fun w => toll (Z w)) m) :
    Integrable (fun w => toll (X w - Z w)) m :=
  (mod_sub hx hz (as_budget hu) (as_budget hv)).int

lemma mod_of_error (hx : Measurable X) (hz : Measurable Z) (hc : 0 ≤ C)
    (he : gap m X Z ≤ ENNReal.ofReal C) :
    Budget m (fun w => toll (X w - Z w)) C :=
  Budget.of_cap (toll_cont.measurable.comp (hx.sub hz)) (ae_of_all _ fun _ => toll_nn _) hc he

end

def charge {Ω : Type*} (a : ℝ) (F G : Poisson.Field Ω) (w : Ω) :=
  ∫ p, toll (F w p-G w p) ∂intensity a

lemma charge_nn {Ω : Type*} (a : ℝ) (F G : Poisson.Field Ω) (w) :
    0 ≤ charge a F G w := integral_nonneg fun _ => toll_nn _

lemma charge_meas {Ω : Type*} [MeasurableSpace Ω] {F G : Poisson.Field Ω}
    (a : ℝ) (hf : Measurable (uncurry F)) (hg : Measurable (uncurry G)) :
    Measurable (charge a F G) :=
  param_integral (toll_cont.measurable.comp (hf.sub hg))

lemma charge_budget {Ω : Type*} [MeasurableSpace Ω] {F G : Poisson.Field Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hb : Budget (P.prod (intensity a)) (fun q => toll (F q.1 q.2-G q.1 q.2)) C) :
    Budget P (charge a F G) C :=
  ⟨ae_of_all _ fun _ => charge_nn _ _ _ _,hb.int.integral_prod_left,
    (integral_prod _ hb.int).symm.trans_le hb.le⟩

end StableHeat.Joint

