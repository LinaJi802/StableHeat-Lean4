import StableHeat.Regularity.Potential

/-! Two levels of spatial differentiation of a mild solution. One
application of the Gaussian derivative suffices to start from Borel data.
After a positive time the derivative may be passed through the nonlinearity. -/
noncomputable section
namespace StableHeat.Smoothing
open Real Set Filter MeasureTheory Topology Heat
open Form (m)
variable {a b T s t r x C B : ℝ} {f g : ℝ → ℝ} {u F G : SpaceTime}


open SPDE (Field power lap)
def force (a : ℝ) (f : ℝ → ℝ) := power a (functionV a f)

structure RegularStart (f g : ℝ → ℝ) : Prop where
  data : Data f
  slope : BB g
  dx : ∀ x, HasDerivAt f (g x) x
  cont : Continuous g

lemma integral_form (hf : Data f) (ha : a ∈ Ioo (1:ℝ) 2) (t) :
    functionV a f t = fun x => P t f x - J (force a f) t x := funext (hf.eqn ha t)

lemma force_control (hf : Data f) (ha : a ∈ Ioo (1:ℝ) 2) : Controlled (force a f) := by
  obtain ⟨B,hb⟩ := hf.bound
  have hB := (abs_nonneg _).trans (hb 0)
  refine ⟨(hf.mild ha).meas.pow_const _,fun _ _ => ⟨B^a,rpow_nonneg hB _,fun r _ x => ?_⟩⟩
  have hn := (hf.sol ha r).nn x
  rw [force,power,abs_of_nonneg (rpow_nonneg hn _)]
  exact rpow_le_rpow hn ((le_abs_self _).trans (hf.estimate ha hb r x)) (zero_lt_one.trans ha.1).le

theorem regular_start (hf : Data f) (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 < t) :
    ∃ g, RegularStart (functionV a f t) g := by
  have hF := force_control hf ha
  obtain ⟨B,hb⟩ := hf.bound
  obtain ⟨C,_,hc⟩ := hF.gradJ_bound ht
  have hd := heat_gradient hf.toBB ht
  have he := hd.2.sub (hF.grad_space t)
  refine ⟨fun x => gradient t f x - gradJ (force a f) t x,hf.sol ha t,
    ⟨he.measurable,weightBound B t+C,fun x =>
      (abs_sub _ _).trans (add_le_add (gradient_bound hb _ _) (hc _ le_rfl x))⟩,?_,he⟩
  intro x
  rw [integral_form hf ha]
  exact (hd.1 x).sub (hF.J_gradient _ _)

def slopeV (a : ℝ) (f g : ℝ → ℝ) (r x : ℝ) := P r g x - gradJ (force a f) r x

def slopeForce (a : ℝ) (f g : ℝ → ℝ) (r x : ℝ) :=
  a * functionV a f r x ^ (a-1) * slopeV a f g r x

def curvature (a : ℝ) (f g : ℝ → ℝ) (r x : ℝ) :=
  gradient r g x - gradJ (slopeForce a f g) r x

namespace RegularStart
variable (h : RegularStart f g) (ha : a ∈ Ioo (1:ℝ) 2)
include h ha

omit ha in
lemma continuous : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.dx x).continuousAt

lemma sol_field : Field (functionV a f) := SPDE.field_function h.data ha h.continuous
lemma force_field : Field (force a f) := (h.sol_field ha).power
  (zero_lt_one.trans ha.1).le (fun _ => (h.data.sol ha _).nn)

lemma first (t x : ℝ) : HasDerivAt (functionV a f t) (slopeV a f g t x) x := by
  rw [integral_form h.data ha]
  exact (heat_follow h.data.toBB h.slope h.dx t x).sub
    ((force_control h.data ha).J_gradient t x)

lemma slope_control : Controlled (slopeV a f g) := by
  obtain ⟨B,hb⟩ := h.slope.bound
  have hB := (abs_nonneg _).trans (hb 0)
  have hF := force_control h.data ha
  refine ⟨(param_P (F := fun _ => g) measurable_fst measurable_snd
    (h.slope.meas.comp measurable_snd)).sub hF.gradJ_meas,?_⟩
  intro T hT
  obtain ⟨C,hC,hc⟩ := hF.gradJ_bound hT
  exact ⟨B+C,add_nonneg hB hC,fun t ht x =>
    (abs_sub _ _).trans (add_le_add (P_bound hb t x) (hc t ht x))⟩

lemma slope_time (x) : Continuous (fun t => slopeV a f g t x) :=
  (P_time h.slope h.cont x).sub
    ((force_control h.data ha).grad_time (h.force_field ha).time x)

lemma force_first (t x : ℝ) :
    HasDerivAt (force a f t) (slopeForce a f g t x) x :=
  (hasDerivAt_rpow_const (.inr ha.1.le)).comp x (h.first ha t x)

lemma slopeForce_control : Controlled (slopeForce a f g) := by
  have hF := h.sol_field ha
  have hG := h.slope_control ha
  obtain ⟨B,hB,hb⟩ := hF.bound
  have hp := zero_lt_one.trans ha.1
  have hd := sub_nonneg.mpr ha.1.le
  refine ⟨(measurable_const.mul (hF.meas.pow_const _)).mul hG.meas,?_⟩
  intro T hT
  obtain ⟨C,hC,hc⟩ := hG.bound T hT
  refine ⟨a*B^(a-1)*C,by positivity,fun t ht x => ?_⟩
  have hn := (h.data.sol ha t).nn x
  rw [slopeForce,abs_mul,abs_mul,abs_of_pos hp,abs_of_nonneg (rpow_nonneg hn _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hn ((le_abs_self _).trans (hb t x)) hd) hp.le)
    (hc t ht x) (abs_nonneg _) (by positivity)

lemma slopeForce_time (x) : Continuous (fun t => slopeForce a f g t x) :=
  (continuous_const.mul (((h.sol_field ha).time x).rpow_const
    (fun _ => .inr (sub_nonneg.mpr ha.1.le)))).mul (h.slope_time ha x)

lemma second (ht : 0 < t) (x) :
    HasDerivAt (slopeV a f g t) (curvature a f g t x) x := by
  have hG := h.slopeForce_control ha
  have he := (force_control h.data ha).grad_follow hG (h.force_first ha)
  unfold slopeV
  rw [he]
  exact ((heat_gradient h.slope ht).1 x).sub (hG.J_gradient t x)

lemma laplace (ht : 0 < t) : lap (functionV a f t) = curvature a f g t := by
  rw [lap,show deriv (functionV a f t) = slopeV a f g t from
    funext fun x => (h.first ha t x).deriv]
  exact funext fun x => (h.second ha ht x).deriv

lemma lap_space (ht : 0 < t) : Continuous (lap (functionV a f t)) := by
  rw [h.laplace ha ht]
  exact (heat_gradient h.slope ht).2.sub ((h.slopeForce_control ha).grad_space t)

lemma lap_time (ht : 0 < t) (x) :
    ContinuousAt (fun r => lap (functionV a f r) x) t := by
  have hc := gradient_time h.slope h.cont ht x
  refine (hc.sub ((h.slopeForce_control ha).grad_time (h.slopeForce_time ha) x).continuousAt
    ).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with r hr
  exact congrFun (h.laplace ha hr) x

lemma lap_bound (hs : 0 < s) (hst : s ≤ T) :
    ∃ B ≥ 0, ∀ t ∈ Icc s T, ∀ x, |lap (functionV a f t) x| ≤ B := by
  obtain ⟨B,hb⟩ := h.slope.bound
  have hB := (abs_nonneg _).trans (hb 0)
  obtain ⟨C,hC,hc⟩ := (h.slopeForce_control ha).gradJ_bound (hs.trans_le hst)
  refine ⟨weightBound B s+C,add_nonneg (weight_nonneg hB s) hC,fun t ht x => ?_⟩
  rw [h.laplace ha (hs.trans_le ht.1),curvature]
  refine (abs_sub _ _).trans (add_le_add ((gradient_bound hb t x).trans ?_) (hc t ht.2 x))
  have he := one_div_le_one_div_of_le (sqrt_pos_of_pos hs) (sqrt_le_sqrt ht.1)
  simp only [one_div] at he
  exact mul_le_mul_of_nonneg_right he (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hB)

end RegularStart
end StableHeat.Smoothing
