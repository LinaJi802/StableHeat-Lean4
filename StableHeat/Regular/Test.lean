import StableHeat.Picard.Expansion

/-! Tests transported along a deterministic heat segment. Both fixed smooth tests and backward heat tests fit this definition. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ} {b r : ℝ}

def trace (μ : State) (b : ℝ) (F : ℝ → ℝ → ℝ) (r : ℝ) := eval μ (P (r-b) (F r))
structure Moving (t : ℝ) (F G : ℝ → ℝ → ℝ) : Prop where
  bb : ∀ r, BB (F r)
  bb' : ∀ r, BB (G r)
  cont : ∀ μ b, ContinuousOn (trace μ b F) (Icc b t)
  cont' : ∀ μ b, ContinuousOn (trace μ b G) (Icc b t)
  deriv : ∀ μ b r, r ∈ Ioo b t → HasDerivAt (trace μ b F) (trace μ b G r) r

lemma trace_backward (hf : BB f) (μ : State) (hr : r ∈ Icc b t) :
    trace μ b (fun r => P (t-r) f) r = eval μ (P (t-b) f) := by
  have he : P (r-b) (P (t-r) f) = P (t-b) f := funext fun x => by
    rw [semigroup hf (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2),show r-b+(t-r)=t-b by ring]
  simp only [trace,he]

lemma Moving.backward (hf : BB f) (t) :
    Moving t (fun r => P (t-r) f) (fun _ _ => 0) := by
  have he (μ : State) (b) : trace μ b (fun _ _ => 0) = fun _ => 0 := by
    ext; simp [trace,eval]
  refine ⟨fun _ => hf.propagate _,fun _ => BB.const _,fun μ b =>
    continuousOn_const.congr (fun r hr => trace_backward hf μ hr),
    fun μ b => by rw [he]; exact continuousOn_const,?_⟩
  intro μ b r hr
  rw [he]
  refine (hasDerivAt_const r (eval μ (P (t-b) f))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
  exact trace_backward hf μ (Ioo_subset_Icc_self hx)

lemma trace_fixed (hf : BB f) (hc : Continuous f) (μ : State) (b) :
    Continuous (trace μ b (fun _ => f)) := by
  obtain ⟨C,hh⟩ := hf.bound
  exact continuous_of_dominated (F := fun r y => P (r-b) f y) (bound := fun _ => C)
    (fun _ => (P_meas hf.meas _).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact P_bound hh _ _)
    (integrable_const _) (ae_of_all _ fun y => (P_time hf hc y).comp (by fun_prop))

lemma Moving.static (hf : Smooth f) (t) :
    Moving t (fun _ => f) (fun _ x => 1/2 * lap f x) := by
  refine ⟨fun _ => hf.bb,fun _ => hf.lap_bb.scale _,
    fun μ b => (trace_fixed hf.bb hf.smooth.continuous μ b).continuousOn,
    fun μ b => (trace_fixed (hf.lap_bb.scale _) (continuous_const.mul hf.lap_cont) μ b).continuousOn,
    ?_⟩
  intro μ b r hr
  obtain ⟨B,hB⟩ := (hf.lap_bb.scale (1/2)).bound
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (μ : Measure ℝ))
    (F := fun s y => P (s-b) f y) (F' := fun s y => P (s-b) (fun x => 1/2 * lap f x) y)
    (lt_mem_nhds hr.1)
    (.of_forall fun _ => (P_meas hf.bb.meas _).aestronglyMeasurable)
    (hf.bb.propagate _).integrable
    (P_meas (hf.lap_bb.scale _).meas _).aestronglyMeasurable
    (.of_forall fun _ _ _ => by rw [Real.norm_eq_abs]; exact P_bound hB _ _)
    (integrable_const B) (.of_forall fun y s hs => ?_)).2
  have he := (hf.heat_deriv (sub_pos.mpr (show b < s from hs)) y).comp s
    ((hasDerivAt_id' s).sub_const b)
  simpa only [Function.comp_def,P_scale,mul_one] using he

end StableHeat.Cut
