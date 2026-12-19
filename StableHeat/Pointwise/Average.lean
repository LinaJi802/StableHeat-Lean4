import StableHeat.Pointwise.Jump

/-! A dominated convergence criterion with a bound uniform in a compact interval of heat times. -/
noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Bands Jump
open SPDE.Dynkin (root root_nonneg totals totals_int)
variable (q : Tune) {a b x y h r s t τ T C : ℝ} {f g : ℝ → ℝ}


structure ControlledAt (h : ℝ) (f : ℝ → ℝ) (C : ℝ) : Prop where
  cont : ContinuousAt f h
  bound : ∀ r ∈ Icc (h/2) 1, |f r| ≤ C

lemma ControlledAt.mul {B} (hf : ControlledAt h f C) (hg : ControlledAt h g B) :
    ControlledAt h (fun r => f r*g r) (C*B) := by
  refine ⟨hf.cont.mul hg.cont,fun r hr => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hf.bound r hr) (hg.bound r hr) (abs_nonneg _) ((abs_nonneg _).trans (hf.bound r hr))

lemma average_control {S : Type*} [MeasurableSpace S] {m : Measure S}
    {F : ℝ → S → ℝ} {B : S → ℝ} (hh : h ∈ Ioo (0:ℝ) 1)
    (hm : ∀ r, Measurable (F r))
    (he : ∀ᵐ w ∂m, ControlledAt h (fun r => F r w) (B w))
    (hb : Budget m B C) :
    ControlledAt h (fun r => ∫ w, F r w ∂m) C := by
  have hd (r) (hr : r ∈ Icc (h/2) 1) : ∀ᵐ w ∂m, ‖F r w‖ ≤ B w :=
    he.mono fun w hw => by rw [Real.norm_eq_abs]; exact hw.bound r hr
  refine ⟨continuousAt_of_dominated (F := F) (Eventually.of_forall fun r =>
    (hm r).aestronglyMeasurable) ?_ hb.int (he.mono fun _ hw => hw.cont),fun r hr => ?_⟩
  · filter_upwards [Icc_mem_nhds (show h/2 < h by linarith [hh.1]) hh.2] with r hr
    exact hd r hr
  · rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le hb.int (hd r hr)).trans hb.le

lemma constant_control {S : Type*} [MeasurableSpace S] {m : Measure S} [IsFiniteMeasure m]
    {F : ℝ → S → ℝ} (hh : h ∈ Ioo (0:ℝ) 1)
    (hm : ∀ r, Measurable (F r))
    (he : ∀ᵐ w ∂m, ControlledAt h (fun r => F r w) C) (hc : 0 ≤ C) :
    ControlledAt h (fun r => ∫ w, F r w ∂m) (m.real univ*C) :=
  average_control hh hm he (Budget.constant m hc)

lemma ratio_time (T s x h) : ContinuousAt (fun r => ratio T (s+r) x) h := by
  apply ContinuousAt.div_const
  have hm (r) : Measurable (fun y => ψ (x+√(T+1-(s+r))*y)) := by
    have := ψ_meas
    fun_prop
  refine continuousAt_of_dominated (μ := Form.m) (F := fun r y => ψ (x+√(T+1-(s+r))*y))
    (bound := fun _ => 1) (Eventually.of_forall fun r => (hm r).aestronglyMeasurable)
    (Eventually.of_forall fun r => ae_of_all _ fun y => ?_) (integrable_const _)
    (ae_of_all _ fun y => ?_)
  · rw [Real.norm_eq_abs,abs_of_pos (ψ_pos _)]
    exact ψ_le _
  · exact ψ_cont.continuousAt.comp (by fun_prop)

lemma ratio_control (hs : s ∈ Icc (0:ℝ) T) (hh : 0 < h) (x) :
    ControlledAt h (fun r => ratio T (s+r) x) (unitCap T) := by
  refine ⟨ratio_time _ _ _ _,fun r hr => ?_⟩
  rw [abs_of_pos (ratio_pos _ _ _)]
  exact ratio_bound ⟨add_nonneg hs.1 ((half_pos hh).le.trans hr.1),add_le_add hs.2 hr.2⟩ _

end StableHeat.Physical

