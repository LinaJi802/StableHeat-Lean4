import StableHeat.Stop.Grid

/-! Pointwise convergence at stopping times, including jumps exactly at the stopping time. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open SPDE.Grid Function
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {P : Measure Ω} {N₀ : Noise a P ℱ}
  {X : Path Ω} {u : Density Ω} {σ : Ω → ℝ} {v b : ℝ}


omit m in
lemma upper_output_limit (hc : ∀ w, IsCadlag (fun r => X (max r 0) w)) (hf : Test f)
    (hs : 0 ≤ s) (hst : s ≤ t) (σ : Ω → ℝ) (w : Ω) :
    Tendsto (fun n => upperOutput X f σ n s t w) atTop (𝓝 (innovation X f σ s t w)) := by
  rcases le_total (σ w) s with h|h
  · simp only [upperOutput,upper_early _ hst h,innovation,min_eq_right h,
      min_eq_right (h.trans hst),output_void,Ioc_self,drift,setIntegral_empty,mul_zero,sub_self]
    exact tendsto_const_nhds
  · have hb : max s (min t (σ w)) ∈ Icc s t :=
      ⟨le_max_left _ _,max_le hst (min_le_left _ _)⟩
    have hh := output_right hf (hc w) hs hb (fun n => upper_mem n hst (σ w))
      (upper_limit hst (σ w))
    rw [max_eq_right (le_min hst h)] at hh
    rw [innovation,min_eq_left h]
    exact hh

omit m in
lemma upper_field_limit (a u f) (hst : s ≤ t) (σ : Ω → ℝ) (w : Ω) (p : Mark) :
    Tendsto (fun n => upperField a u f σ n s t w p) atTop (𝓝 (integrand a u f σ s t w p)) := by
  have he : p.1 ∈ Ioc (min s (σ w)) (min t (σ w)) ↔
      s < p.1 ∧ p.1 ≤ max s (min t (σ w)) := by rw [mem_Ioc]; grind
  have hl := upper_limit hst (σ w)
  apply tendsto_const_nhds.congr'
  by_cases h : p.1 ≤ max s (min t (σ w))
  · filter_upwards [hl.eventually self_mem_nhdsWithin] with n hn
    have hh := h.trans hn
    simp only [integrand,he,h,and_true,upperField,source,shape,mem_Ioc,hh,panel,Dynkin.root]
  · filter_upwards [(hl.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (not_le.mp h))]
      with n hn
    simp [integrand,he,h,upperField,source,shape,not_le.mpr hn]

omit m in
lemma upper_mask (a u f) (σ : Ω → ℝ) (n) (hst : s ≤ t) (w : Ω) (p : Mark) :
    upperField a u f σ n s t w p =
      if p.1 ≤ upperTime n s t (σ w) then source a u f s t w p else 0 := by
  have ht := (upper_mem n hst (σ w)).2
  unfold upperField source shape
  simp only [mem_Ioc]
  split_ifs <;> grind

lemma upper_meas (hσ : Measurable σ) (hst : s ≤ t) (hm : Measurable (uncurry (source a u f s t)))
    (n) : Measurable (uncurry (upperField a u f σ n s t)) := by
  have he : uncurry (upperField a u f σ n s t) = fun q =>
      if q.2.1 ≤ upperTime n s t (σ q.1) then uncurry (source a u f s t) q else 0 :=
    funext fun _ => upper_mask _ _ _ _ _ hst _ _
  rw [he]
  exact Measurable.ite (measurableSet_le measurable_snd.fst
    ((mupper n s t).comp (hσ.comp measurable_fst))) hm measurable_const

theorem stopped [IsProbabilityMeasure P]
    (hc : ∀ w, IsCadlag (fun r => X (max r 0) w)) (hf : Test f)
    (hσ : IsStoppingTime ℱ (fun w => (σ w : WithTop ℝ)))
    (he : ∀ s ≥ 0, ∀ t ≥ s, IsIntegral N₀ (∀ x, 0 ≤ f x) s t (source a u f s t)
      (output X f s t)) (hs : 0 ≤ s) (hst : s ≤ t)
    (hm : Measurable (uncurry (source a u f s t)))
    (hi : Integrable (fun q => toll (uncurry (source a u f s t) q)) (P.prod (intensity a))) :
    IsIntegral N₀ (∀ x, 0 ≤ f x) s t (integrand a u f σ s t) (innovation X f σ s t) := by
  have hu := upper_meas (stop_meas hσ) hst hm
  refine Graph.closed ⟨fun n => stop_grid hc hf hσ he n hs hst,?_,hu,hi,?_,
    ae_of_all _ (fun _ => upper_field_limit _ _ _ hst _ _ _),
    ae_of_all _ (upper_output_limit hc hf hs hst _)⟩ hst
  · exact measurable_of_tendsto_metrizable hu (tendsto_pi_nhds.mpr fun q =>
      upper_field_limit a u f hst σ q.1 q.2)
  · intro n
    refine ae_of_all _ fun q => ?_
    rw [upper_mask _ _ _ _ _ hst]
    split
    · exact le_rfl
    · simpa only [toll,abs_zero,κ_zero] using toll_nn (uncurry (source a u f s t) q)

end StableHeat.Joint

