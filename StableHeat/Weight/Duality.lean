import StableHeat.Weight.Base

/-! Symmetry of heat propagation between integrable data and a bounded
test, and transport of the backward weight. -/
noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
variable {T t r h : ℝ} {f g : ℝ → ℝ}

lemma heat_symm (h x y) : heatTest h x y = heatTest h y x := by
  rw [heatTest,heatTest,← neg_sub y x,K_even h]
lemma av_eq (hm : Measurable f) (hh : 0 < h) (x) :
    av h x f = P h f x := by
  rw [P_density hm hh,av,pair]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

lemma mkernel (h) : Measurable (Function.uncurry (heatTest h)) := by
  unfold Function.uncurry heatTest K; fun_prop

lemma propagate {ν : Measure ℝ} [SFinite ν] {C : ℝ} (hf : Budget ν f C)
    (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) (hh : 0 < h) :
    Budget (ν.prod volume) (fun p => f p.1 * heatTest h p.2 p.1) C := by
  have hp (y) : Budget volume (fun x => heatTest h x y) 1 := by
    simp_rw [heat_symm h _ y]
    exact ⟨ae_of_all _ fun _ => (heat_pos hh _ _).le,K_integrable hh y,(K_mass hh y).le⟩
  have hm₁ : Measurable (fun p : ℝ × ℝ => heatTest h p.2 p.1) := by unfold heatTest K; fun_prop
  exact Budget.prod (F := fun p : ℝ × ℝ => f p.1 * heatTest h p.2 p.1)
    ((hm.comp measurable_fst).mul hm₁)
    (ae_of_all _ fun _ => mul_nonneg (hn _) (heat_pos hh _ _).le) hf
      (ae_of_all _ fun y => ((hp y).scale (hn y)).bigger (mul_one _).le)

lemma av_slice (hf : Slice f) (hh : 0 < h) : Slice (fun x => av h x f) :=
  ⟨mav (Geometric.mconst hf.meas) measurable_id' measurable_const,av_nn hh hf.nn,
    (propagate (C := SPDE.total f) ⟨ae_of_all _ hf.nn,hf.int,le_rfl⟩ hf.meas hf.nn hh).integrate.int⟩

lemma av_int (hf : Slice f) (hh : 0 < h) :
    (∫ x, av h x f) = ∫ y, f y := by
  have hi := propagate (C := SPDE.total f) ⟨ae_of_all _ hf.nn,hf.int,le_rfl⟩ hf.meas hf.nn hh
  unfold av pair
  rw [← integral_integral_swap hi.int]
  exact integral_congr_ae (ae_of_all _ fun y => by
    dsimp only
    simp_rw [heat_symm h _ y]
    rw [integral_const_mul,show (∫ x, heatTest h y x) = 1 from K_mass hh y,mul_one])

lemma state_slice (hh : 0 < h) (μ : State) :
    Slice (fun x => M h x μ) ∧ SPDE.total (fun x => M h x μ) = mass μ := by
  have hb : Budget (μ : Measure ℝ) (fun _ => 1) (mass μ) :=
    ⟨ae_of_all _ fun _ => zero_le_one,integrable_const _,(eval_one μ).le⟩
  have hi := propagate hb measurable_const (fun _ => zero_le_one) hh
  have hm : Measurable (fun x => M h x μ) :=
    (mkernel h).stronglyMeasurable.integral_prod_right'.measurable
  simp only [one_mul] at hi
  refine ⟨⟨hm,fun _ => M_nn hh _ _,hi.integrate.int⟩,?_⟩
  unfold SPDE.total M eval
  rw [← integral_integral_swap hi.int,← eval_one μ,eval]
  exact integral_congr_ae (ae_of_all _ fun y => by
    dsimp only; simp_rw [heat_symm h _ y]; exact K_mass hh _)

lemma duality (hf : Slice f) (hg : BB g) (hh : 0 < h) :
    (∫ x, g x * av h x f) = ∫ y, P h g y * f y := by
  obtain ⟨C,hC⟩ := hg.bound
  have hi := propagate (C := SPDE.total f) ⟨ae_of_all _ hf.nn,hf.int,le_rfl⟩ hf.meas hf.nn hh
  have hj : Integrable (fun p : ℝ × ℝ => g p.2 * (f p.1 * heatTest h p.2 p.1))
      (volume.prod volume) := by
    refine (hi.int.const_mul C).mono' (((hg.meas.comp measurable_snd).mul
      ((hf.meas.comp measurable_fst).mul ((mkernel h).comp measurable_swap))).aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (hf.nn _) (heat_pos hh _ _).le)]
    exact mul_le_mul_of_nonneg_right (hC _) (mul_nonneg (hf.nn _) (heat_pos hh _ _).le)
  have he := integral_prod_symm _ hj
  simp only [integral_const_mul] at he
  refine he.symm.trans ((integral_prod _ hj).trans ?_)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [P_density hg.meas hh,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [heat_symm h x y,heatTest]; ring

lemma dual_weight (hf : Slice f) (hh : 0 < h) (hr : r+h ≤ T+1) :
    (∫ x, ratio T (r+h) x * av h x f ∂spatialWeight) =
    ∫ x, ratio T r x * f x ∂spatialWeight := by
  rw [weighted,weighted,duality hf (omega_bb _ _) hh,omega_back hh.le hr]

lemma slice_budget (hf : Slice f) (T r) :
    Budget spatialWeight (fun x => ratio T r x*f x) (SPDE.total f) := by
  have hi : Integrable (fun x => omega T r x*f x) := by
    simpa only [mul_comm] using hf.integral (omega_bb T r)
  refine ⟨ae_of_all _ fun x => mul_nonneg (ratio_pos _ _ _).le (hf.nn _),
    (weight_int T r f).mpr hi,?_⟩
  rw [weighted]
  exact integral_mono hi hf.int fun _ => mul_le_of_le_one_left (hf.nn _) (omega_le _ _ _)

end StableHeat.Physical
