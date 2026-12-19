import StableHeat.Regular.Stochastic

/-! Density recovery at fixed deterministic times and smoothing estimates. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

open Jump
variable {h : ℝ}

lemma density_point (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 < t) :
    ∀ᵐ x, DensityPoint (base a) (state a d μ) (density a d μ) t x := by
  have hr := represents_at ha hd μ ht
  have he : ∀ᵐ ω ∂base a, ∀ᵐ x, Tendsto (fun n => M (mesh n) x (state a d μ t ω))
        atTop (𝓝 (density a d μ t ω x)) := by
    filter_upwards [hr] with ω hw
    have h : Represents (state a d μ t ω) (density a d μ t ω) :=
      ⟨(predictable _ _ _).space _ _,density_nn _ _ _ _ _,hw⟩
    simp_rw [M_density h.meas h.nn h.rep (mesh_pos _)]
    exact (ae_P_limit h.slice.int h.meas).mono fun _ h => h.comp mesh_limit
  refine ((Measure.ae_ae_comm ?_).mp he).mono fun x hx => ⟨ht,hx⟩
  refine measurableSet_tendsto_fun ?_ (mdensity _ _ _ measurable_const measurable_fst measurable_snd)
  exact fun n => Physical.mM (mstate _ _ _ measurable_const measurable_fst) measurable_const measurable_snd

def ceiling (μ : State) (t : ℝ) := (μ : Measure ℝ).real univ * (Form.Z / √t)
lemma ceiling_nn (μ t) : 0 ≤ ceiling μ t := by
  have := Form.Z_pos
  unfold ceiling
  exact mul_nonneg measureReal_nonneg (by positivity)

lemma M_ceiling (μ : State) (ht : 0 < t) (hle : t ≤ h) (x) : M h x μ ≤ ceiling μ t := by
  rw [Physical.M_eq]
  refine (conv_bound _ (ht.trans_le hle) x).trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
  exact div_le_div_of_nonneg_left Form.Z_pos.le (sqrt_pos_of_pos ht) (sqrt_le_sqrt hle)

lemma M_time (μ : State) (ht : 0 < t) (x) : ContinuousAt (fun h => M h x μ) t := by
  refine continuousAt_of_dominated (μ := (μ : Measure ℝ)) (F := fun h => heatTest h x)
    (bound := fun _ => Form.Z / √(t/2))
    (.of_forall fun h => (show Measurable (heatTest h x) by unfold heatTest K; fun_prop).aestronglyMeasurable)
    ?_ (integrable_const _) (ae_of_all _ fun y => ?_)
  · filter_upwards [lt_mem_nhds (show t/2 < t by linarith)] with h hh
    have hp : 0 < t/2 := by linarith
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_of_pos (heat_pos (hp.trans hh) _ _)]
      exact (K_bound (hp.trans hh) _).trans (div_le_div_of_nonneg_left
        Form.Z_pos.le (sqrt_pos_of_pos hp) (sqrt_le_sqrt (le_of_lt hh)))
  · unfold heatTest K
    have he := (sqrt_pos_of_pos ht).ne'
    fun_prop (disch := positivity)

lemma heat_chain (μ : State) (ht : 0 ≤ t) (hh : 0 < h) (x) :
    eval μ (P t (heatTest h x)) = M (t+h) x μ := by
  exact integral_congr_ae (ae_of_all _ fun _ => P_K ht hh _ _)

end StableHeat.Cut
