import StableHeat.Density.JointEstimate
import StableHeat.Density.Weighted

/-! The mixed exponential and heat average estimate (u:joint), including
the limit at zero smoothing time. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set Filter MeasureTheory Topology Heat Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a c τ h B s x y b : ℝ} {N : Noise a P ℱ}
  {X : Path Ω} {u : Density Ω} {μ : State}

omit [IsProbabilityMeasure P] in
lemma DensityPoint.weight_limit (hd : DensityPoint P X u s y) (hh : 0 < h)
    (hc : 0 < c)
    (he : ∀ η ∈ Ioc (0:ℝ) h, Integrable (fun ω =>
        exp (-(M η y (X s ω)/b)) * M (c*h) x (X s ω)) P ∧
        (∫ ω, exp (-(M η y (X s ω)/b)) * M (c*h) x (X s ω) ∂P) ≤ B) :
    Integrable (fun ω => exp (-(u s ω y/b)) * M (c*h) x (X s ω)) P ∧
      (∫ ω, exp (-(u s ω y/b)) * M (c*h) x (X s ω) ∂P) ≤ B := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((tendsto_nhdsWithin_iff.mp mesh_limit).1.eventually
    (gt_mem_nhds hh))
  have hh' n := he (mesh (n+k)) ⟨mesh_pos _,(show mesh (n+k) < h from
    hk _ (Nat.le_add_left k n)).le⟩
  refine fatou_bound (Y := fun n ω => exp (-(M (mesh (n+k)) y (X s ω)/b)) * M (c*h) x (X s ω))
    (fun n => (hh' n).1) (fun n => ae_of_all _ fun ω =>
      mul_nonneg (exp_pos _).le (M_nn (mul_pos hc hh) _ _)) ?_ (fun n => (hh' n).2)
  filter_upwards [hd.2] with ω hω
  have ht := (hω.comp (tendsto_add_atTop_nat k)).div_const b
  exact (Real.continuous_exp.continuousAt.tendsto.comp ht.neg).mul_const _

def JointBound (P : Measure Ω) (X : Path Ω) (a c C s h b x : ℝ) (Y : Ω → ℝ) :=
  Integrable (fun ω => exp (-(Y ω/b)) * M (c*h) x (X s ω)) P ∧
    (∫ ω, exp (-(Y ω/b)) * M (c*h) x (X s ω) ∂P) ≤ C * b^(1+q a (Lambda a))

theorem Solution.joint (hX : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hc : 0 < c) (J : ℝ) (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ≥ h^γ a, ∀ x y, |x-y| ≤ J*√h →
      (∀ η ∈ Ioc (0:ℝ) h, JointBound P X a c C s h b x (fun ω => M η y (X s ω))) ∧
      (DensityPoint P X u s y → JointBound P X a c C s h b x (fun ω => u s ω y)) := by
  obtain ⟨C,hC,he⟩ := joint_estimate ha hc J hτ
  have hm := mass_nn μ
  refine ⟨C*(mass μ+1),by positivity,?_⟩
  intro s hs h hh b hb x y hj
  suffices hi : ∀ η ∈ Ioc (0:ℝ) h, JointBound P X a c (C*(mass μ+1)) s h b x
      (fun ω => M η y (X s ω)) from ⟨hi,fun hd => hd.weight_limit hh hc hi⟩
  intro η hη
  have hp := (rpow_pos_of_pos hh _).trans_le hb
  have hf := (heatTest_data hη.1 y).scale (inv_pos.mpr hp).le
  have hg := heatTest_data (mul_pos hc hh) x
  have ht := hX.weighted ha hf hg (hτ.trans_le hs).le (he s hs h hh η hη b hb x y hj)
  have hv := ht.2.trans (show C*b^(1+q a (Lambda a))*mass μ ≤ C*(mass μ+1)*b^(1+q a (Lambda a)) by
    rw [mul_right_comm C (mass μ+1)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
  have heq (ν : State) : transform (fun w => b⁻¹*heatTest η y w) ν = exp (-(M η y ν/b)) := by
    rw [transform,eval_scale,M,inv_mul_eq_div]
  simpa only [JointBound,heq] using! And.intro ht.1 hv

end StableHeat.SPDE
