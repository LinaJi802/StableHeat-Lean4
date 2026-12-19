import StableHeat.Strong.Finite

/-! A finite selection of forecasting times suffices in the mean. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}


def fee (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) (j k : ℕ) (t : ℝ) :=
  if index ha μ j t < k then meter μ j t else mass μ

variable (ha : a ∈ Ioo (1:ℝ) 2) (μ : State)

lemma mfee (j k) : Measurable (fee ha μ j k) :=
  Measurable.ite (measurableSet_lt (mindex ha μ j) measurable_const) (meter_meas _ _) measurable_const

lemma fee_bnd (j k) (ht : 0 < t) :
    0 ≤ fee ha μ j k t ∧ ‖fee ha μ j k t‖ ≤ 2 * mass μ := by
  unfold fee
  split
  · rw [norm_of_nonneg (meter_nn μ j ht)]
    exact ⟨meter_nn μ j ht,(cost_budget μ j ht).le⟩
  · rw [norm_of_nonneg (mass_nn μ)]
    exact ⟨mass_nn μ,by linarith [mass_nn μ]⟩

lemma pick_fee (T) (he : 0 < ε) : ∃ j k, Budget (spanTime T) (fee ha μ j k) ε := by
  have hi : Integrable (fun _ : ℝ => 2*mass μ) (spanTime T) := integrable_const _
  have hp : ∀ᵐ t ∂spanTime T, 0 < t := (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => h.1)
  have hj : Tendsto (fun j => ∫ t, meter μ j t ∂spanTime T) atTop
      (𝓝 (∫ _ : ℝ, (0:ℝ) ∂spanTime T)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun j => (meter_meas μ j).aestronglyMeasurable)
      hi (fun j => hp.mono fun t ht => ?_) (hp.mono fun _ ht => meter_zero μ ht)
    rw [norm_of_nonneg (meter_nn μ j ht)]
    exact (cost_budget μ j ht).le
  rw [integral_zero] at hj
  obtain ⟨j,hj⟩ := (hj.eventually (gt_mem_nhds he)).exists
  have hk : Tendsto (fun k => ∫ t, fee ha μ j k t ∂spanTime T) atTop
      (𝓝 (∫ t, meter μ j t ∂spanTime T)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun k => (mfee ha μ j k).aestronglyMeasurable)
      hi (fun k => hp.mono fun _ ht => (fee_bnd ha μ j k ht).2) (ae_of_all _ fun t => ?_)
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop (index ha μ j t)).mono
      (fun k h => (ite_eq_left h).symm))
  obtain ⟨k,hk⟩ := (hk.eventually (ge_mem_nhds hj)).exists
  exact ⟨j,k,hp.mono (fun _ ht => (fee_bnd ha μ j k ht).1),
    hi.mono' (mfee ha μ j k).aestronglyMeasurable
      (hp.mono (fun _ ht => (fee_bnd ha μ j k ht).2)),hk⟩

end StableHeat.Joint

