import StableHeat.Strong.Limit

/-! Testing the coupled density against a bounded deterministic function. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}


section
variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
  {m : Measure E} {u v b : E → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → E → ℝ} {x : Sample Ω → E → ℝ}

lemma test_int (hu : Integrable u m) (hb : Measurable b) (hc : ∀ z, |b z| ≤ C) :
    Integrable (fun z => u z*b z) m := by
  refine (hu.abs.mul_const C).mono' (hu.1.mul hb.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _)

lemma test_gap (hu : Integrable u m) (hv : Integrable v m) (hb : Measurable b)
    (hc : ∀ z, |b z| ≤ C) :
    |(∫ z, u z*b z ∂m) - ∫ z, v z*b z ∂m| ≤ C * delta m u v := by
  rw [← integral_sub (test_int hu hb hc) (test_int hv hb hc),Loeb.delta,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono ((test_int hu hb hc).sub
    (test_int hv hb hc)).abs ((hu.sub hv).abs.const_mul C) (fun z => ?_))
  rw [← sub_mul,abs_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _)

lemma strong_test (H : Strong P m X x) (hb : Measurable b) (hc : ∀ z, |b z| ≤ C) :
    Tracks P (fun n ω => ∫ z, X n ω z*b z ∂m) (fun w => ∫ z, x w z*b z ∂m) := by
  filter_upwards [H.fibres,H.limit_int,H.tends] with w hi hj hh
  have hr := hh.const_mul C
  rw [mul_zero] at hr
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hi,hr.eventually (gt_mem_nhds he)] with n hn he
  rw [Real.dist_eq]
  exact (test_gap hn hj hb hc).trans_lt he

end

def probeDrift (s t : ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) :=
  if z.1 ∈ Ioc s t then lap f z.2 else 0

lemma probe_meas (s t) (hf : Smooth f) : Measurable (probeDrift s t f) :=
  Measurable.ite (measurable_fst measurableSet_Ioc) (hf.lap_cont.measurable.comp measurable_snd)
    measurable_const

lemma probe_bnd (s t) (hf : Smooth f) : ∃ C, ∀ z, |probeDrift s t f z| ≤ C := by
  obtain ⟨C,hC,hb⟩ := hf.bounded
  refine ⟨C,fun z => ?_⟩
  unfold probeDrift
  split
  · exact (hb _).2.2
  · rwa [abs_zero]

def smoothDrift {Ω : Type*} (s t : ℝ) (f : ℝ → ℝ) (u : Density Ω) (w : Ω) :=
  (1/2:ℝ) * ∫ z, panel u w z * probeDrift s t f z ∂strip t

lemma smooth_meas {Ω : Type*} [m : MeasurableSpace Ω] {u : Density Ω}
    {ℱ : Filtration ℝ m} (s t) (hf : Smooth f) (hu : Predictable ℱ u) :
    Measurable (smoothDrift s t f u) :=
  measurable_const.mul (param_integral ((mpanel hu).mul ((probe_meas s t hf).comp measurable_snd)))

end StableHeat.Joint

