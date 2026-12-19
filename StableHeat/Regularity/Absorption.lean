import StableHeat.Regularity.TimeDerivative

/-! Pointwise, classical form of the absorption equation. For bounded Borel
initial data, restart at half of the observation time. In this way all
differentiability is derived from the mild equation. -/
noncomputable section
namespace StableHeat.Smoothing
open Real Set Filter MeasureTheory Topology Heat
open Form (m)
variable {a b T s t r x C B : ℝ} {f g : ℝ → ℝ} {u F G : SpaceTime}


open SPDE (lap)

lemma RegularStart.joint (h : RegularStart f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (ht : 0 < t) (x : ℝ) :
    ContinuousAt (Function.uncurry (functionV a f)) (t,x) := by
  obtain ⟨B,_,hb⟩ := (h.slope_control ha).bound (t+1) (by linarith)
  let U := functionV a f
  have hc : Tendsto (fun z : ℝ × ℝ => U z.1 x) (𝓝 (t,x)) (𝓝 (U t x)) :=
    ((h.sol_field ha).time x).continuousAt.tendsto.comp continuousAt_fst.tendsto
  have hv : Tendsto (fun z : ℝ × ℝ => B * |z.2-x|) (𝓝 (t,x)) (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero] using!
      (continuousAt_snd (p := (t,x))).tendsto.sub_const x |>.abs.const_mul B
  have hd : Tendsto (fun z : ℝ × ℝ => U z.1 z.2 - U z.1 x) (𝓝 (t,x)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hv
    filter_upwards [continuousAt_fst.eventually (ge_mem_nhds (by linarith : t < t+1))]
      with z hz
    rw [← Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (h.first ha z.1 y).hasDerivWithinAt)
      (fun y _ => by rw [Real.norm_eq_abs];exact hb _ hz y) (mem_univ x) (mem_univ z.2)
  simpa only [sub_add_cancel,zero_add] using! hd.add hc

/-- The derivatives in the equation are genuine derivatives at every
positive time, including for initial data which need not be continuous. -/
structure Pointwise (u F : SpaceTime) : Prop where
  cont : ∀ t > 0, ∀ x, ContinuousAt (Function.uncurry u) (t,x)
  dx : ∀ t > 0, ∀ x, DifferentiableAt ℝ (u t) x
  dxx : ∀ t > 0, ∀ x, DifferentiableAt ℝ (deriv (u t)) x
  dt : ∀ t > 0, ∀ x, HasDerivAt (fun r => u r x) (1/2 * lap (u t) x + F t x) t

def Pointwise.classical (h : Pointwise u F) (hs : 0 < s) : ClassicalHeat s u where
  X t := deriv (u t)
  XX t := lap (u t)
  T t x := 1/2 * lap (u t) x + F t x
  cont := fun _ hp => (h.cont _ (hs.trans_le hp.1) _).continuousWithinAt
  dx t ht x := (h.dx t (hs.trans ht) x).hasDerivAt
  dxx t ht x := (h.dxx t (hs.trans ht) x).hasDerivAt
  dt t ht x := h.dt t (hs.trans ht) x

lemma Pointwise.residual (h : Pointwise u F) (hs : 0 < s) (t x : ℝ) :
    (h.classical hs).residual t x = F t x := by
  simp only [ClassicalHeat.residual,classical,add_sub_cancel_left]

lemma restart (hf : Data f) (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s) (ht : s < t) :
    functionV a f t = functionV a (functionV a f s) (t-s) := by
  rw [function_flow ha hf.toBB hf.nn hs (sub_pos.mpr ht),sub_add_cancel]

/-- The absorption equation for every bounded nonnegative Borel test. -/
theorem absorption (hf : Data f) (ha : a ∈ Ioo (1:ℝ) 2) :
    functionV a f 0 = f ∧ Pointwise (functionV a f) (reaction a (functionV a f)) := by
  refine ⟨functionV_nonpos le_rfl,?_,?_,?_,?_⟩
  · intro t ht x
    have hs := half_pos ht
    have hl := half_lt_self ht
    obtain ⟨g,hg⟩ := regular_start hf ha hs
    have hh := hg.joint ha (sub_pos.mpr hl) x
    have hm : ContinuousAt (fun z : ℝ × ℝ => (z.1-t/2,z.2)) (t,x) := by fun_prop
    refine (hh.comp (f := fun z : ℝ × ℝ => (z.1-t/2,z.2)) (x := (t,x)) hm).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hl)] with z hz
    exact congrFun (restart hf ha hs hz) _
  · intro t ht x
    obtain ⟨g,hg⟩ := regular_start hf ha ht
    exact (hg.dx x).differentiableAt
  · intro t ht x
    have hs := half_pos ht
    have hl := half_lt_self ht
    obtain ⟨g,hg⟩ := regular_start hf ha hs
    rw [restart hf ha hs hl,show deriv (functionV a (functionV a f (t/2)) (t-t/2)) =
      slopeV a (functionV a f (t/2)) g (t-t/2) from funext fun z => (hg.first ha _ z).deriv]
    exact (hg.second ha (sub_pos.mpr hl) x).differentiableAt
  intro t ht x
  have hs := half_pos ht
  have hl := half_lt_self ht
  obtain ⟨g,hg⟩ := regular_start hf ha hs
  have hd := (hg.positive_time ha (sub_pos.mpr hl) x).comp t ((hasDerivAt_id' t).sub_const (t/2))
  rw [mul_one] at hd
  rw [reaction,← sub_eq_add_neg,restart hf ha hs hl]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hl] with r hr
  exact congrFun (restart hf ha hs hr) x

end StableHeat.Smoothing
