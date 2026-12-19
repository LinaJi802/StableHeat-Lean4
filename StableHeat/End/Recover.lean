import StableHeat.End.Vanishing

/-! Finite-measure recovery by testing against bounded continuous
functions and passing through a countable sequence of heat times. -/
noncomputable section
namespace StableHeat.Physical
open Real Set Filter Topology MeasureTheory SPDE Heat Bands Jump
variable {h : ℝ} {f : ℝ → ℝ}

lemma state_dual (μ : State) (hh : 0 < h) (hf : BB f) :
    (∫ x, f x * M h x μ) = eval μ (P h f) := by
  have hb : Budget (μ : Measure ℝ) (fun _ => 1) (mass μ) :=
    ⟨ae_of_all _ fun _ => zero_le_one,integrable_const _,(eval_one μ).le⟩
  have hi := propagate hb measurable_const (fun _ => zero_le_one) hh
  simp only [one_mul] at hi
  obtain ⟨C,hC⟩ := hf.bound
  have hj : Integrable (fun p : ℝ × ℝ => f p.2 * heatTest h p.2 p.1)
      ((μ : Measure ℝ).prod volume) := by
    refine (hi.int.const_mul C).mono' (((hf.meas.comp measurable_snd).mul
      ((mkernel h).comp measurable_swap)).aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (heat_pos hh _ _)]
    exact mul_le_mul_of_nonneg_right (hC _) (heat_pos hh _ _).le
  have he := integral_prod_symm _ hj
  simp only [integral_const_mul] at he
  refine he.symm.trans ((integral_prod _ hj).trans ?_)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [P_density hf.meas hh]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [heat_symm h x y,mul_comm]; rfl)

lemma recover (μ : State) (hf : BB f) (hc : Continuous f) :
    Tendsto (fun n => ∫ x, f x*M (mesh n) x μ) atTop (𝓝 (eval μ f)) := by
  simp_rw [state_dual μ (mesh_pos _) hf]
  obtain ⟨C,hC⟩ := hf.bound
  exact tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (P_meas hf.meas (mesh n)).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact P_bound hC _ _)
    (ae_of_all _ fun x => by
      have hu := ((P_time hf hc x).tendsto 0).comp (tendsto_nhds_of_tendsto_nhdsWithin mesh_limit)
      rwa [P_zero] at hu)

theorem state_eq {μ ν : State} (he : ∀ n : ℕ, ∀ᵐ x, M (mesh n) x μ = M (mesh n) x ν) :
    μ = ν := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  have hf : BB f := ⟨f.continuous.measurable,‖f‖,fun x => by
    rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x⟩
  exact tendsto_nhds_unique_of_eventuallyEq (recover μ hf f.continuous)
    (recover ν hf f.continuous) (Eventually.of_forall fun n => integral_congr_ae
      ((he n).mono fun _ h => congrArg (_ * ·) h))

end StableHeat.Physical
