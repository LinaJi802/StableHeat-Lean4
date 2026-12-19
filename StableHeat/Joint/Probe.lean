import StableHeat.Joint.Compact

/-! Continuity of heat observations for weak convergence and varying heat time. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}


lemma heat_cont (h x) : Continuous (heatTest h x) := by
  unfold heatTest K
  simp_rw [div_eq_mul_inv]
  fun_prop

lemma M_cont (hh : 0 < h) (x) : Continuous (M h x) :=
  eval_continuous (heat_cont h x) (heatTest_data hh x).bound.choose_spec

lemma M_space (hh : 0 < h) (μ) : Continuous (fun x => M h x μ) := by
  refine continuous_of_dominated (F := fun x => heatTest h x) (μ := (μ : Measure ℝ))
    (bound := fun _ => Form.Z/√h)
    (fun x => (heatTest_data hh x).meas.aestronglyMeasurable)
    (fun x => ae_of_all _ fun y => ?_) (integrable_const _) (ae_of_all _ fun y => ?_)
  · rw [norm_eq_abs,heatTest,abs_of_pos (K_pos hh _)]; exact K_bound hh _
  · unfold heatTest K; fun_prop (disch := positivity)

def scaled (h x : ℝ) (μ : State) := √h * M h x μ

lemma scaled_mono (hs : 0 < s) (ht : s ≤ t) (x μ) : scaled s x μ ≤ scaled t x μ := by
  have hh := hs.trans_le ht
  unfold scaled M eval
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono ((heatTest_data hs x).toBB.integrable.const_mul _)
    ((heatTest_data hh x).toBB.integrable.const_mul _) fun y => ?_
  dsimp only [heatTest,K]
  rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (sqrt_pos_of_pos hs).ne',
    mul_div_cancel₀ _ (sqrt_pos_of_pos hh).ne']
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) Form.Z_pos.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg (y-x))]

lemma scaled_cont (hh : 0 < h) (x) : Continuous (scaled h x) :=
  continuous_const.mul (M_cont hh x)

lemma scaled_time (hh : 0 < h) (x μ) : ContinuousAt (fun t => scaled t x μ) h :=
  continuous_sqrt.continuousAt.mul (Cut.M_time μ hh x)

lemma M_variable {ι : Type*} {l : Filter ι} {U : ι → ℝ} {X : ι → State}
    (hh : 0 < h) (hu : Tendsto U l (𝓝 h)) (hx : Tendsto X l (𝓝 μ)) (x) :
    Tendsto (fun i => M (U i) x (X i)) l (𝓝 (M h x μ)) := by
  have hl : Tendsto (fun i => scaled (U i) x (X i)) l (𝓝 (scaled h x μ)) := by
    refine tendsto_order.mpr ⟨fun c hc => ?_,fun c hc => ?_⟩
    · have hw := ((scaled_time hh x μ).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio h))).eventually
        (lt_mem_nhds hc)
      obtain ⟨r,hr,hr',hrc⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin (s := Iio h))).and
        ((eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hh))).and hw)).exists
      filter_upwards [hu.eventually (le_mem_nhds (show r < h from hr)),
        (((scaled_cont hr' x).tendsto μ).comp hx).eventually (lt_mem_nhds hrc)] with i hi h
      exact lt_of_lt_of_le h (scaled_mono hr' hi _ _)
    · have hw := ((scaled_time hh x μ).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi h))).eventually
        (gt_mem_nhds hc)
      obtain ⟨r,hr,hrc⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin (s := Ioi h))).and hw).exists
      filter_upwards [hu.eventually (ge_mem_nhds (show h < r from hr)),hu.eventually (lt_mem_nhds hh),
        (((scaled_cont (hh.trans hr) x).tendsto μ).comp hx).eventually (gt_mem_nhds hrc)] with i hi hi' h
      exact lt_of_le_of_lt (scaled_mono hi' hi _ _) h
  have ht := hl.div hu.sqrt (sqrt_pos_of_pos hh).ne'
  rw [scaled,mul_div_cancel_left₀ _ (sqrt_pos_of_pos hh).ne'] at ht
  refine ht.congr' ?_
  filter_upwards [hu.eventually (lt_mem_nhds hh)] with i hi
  exact mul_div_cancel_left₀ _ (sqrt_pos_of_pos hi).ne'

end StableHeat.Joint
