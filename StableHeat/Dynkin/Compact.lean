import StableHeat.Dynkin.Observable

/-! The generator identity for pairs of nonnegative compact smooth tests. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a B s t T : ℝ} {N : Noise a P ℱ}
  {φ ψ f : ℝ → ℝ} {X Y : Path Ω} {μ η : State} {u v : Density Ω}
  {σ τ : ℕ → Ω → ℝ}

def Formula (P : Measure Ω) (X Y : Path Ω) (u v : Density Ω) (a s t : ℝ)
    (φ ψ d e : ℝ → ℝ) :=
  (∫ ω, obs φ ψ (X t ω) (Y t ω) ∂P) - (∫ ω, obs φ ψ (X s ω) (Y s ω) ∂P) =
    ∫ w, full a φ ψ d e u v w ∂clock P s t

def partialRate (a : ℝ) (φ ψ : ℝ → ℝ) (X Y : Path Ω) (u v : Density Ω)
    (σ τ : Ω → ℝ) (s t : ℝ) (ω : Ω) :=
  ∫ r in Ioc s t, stoppedY φ ψ X Y σ τ ω r * stoppedD a φ ψ u v σ τ ω r

omit m in
lemma frozen_total {ω : Ω} {r} (h : Slice (u r ω)) (σ : Ω → ℝ) :
    total (frozen u σ ω r) ≤ total (u r ω) := by
  unfold frozen clip
  split
  · exact le_rfl
  · simpa [total] using h.pos

lemma partial_bound (h : Segment N μ X u t) (k : Segment N η Y v t)
    (ha : 0 < a) (hp : Plus B φ) (hq : Plus B ψ)
    (hd : Bounded B (halfLap φ)) (he : Bounded B (halfLap ψ)) (hs : 0 ≤ s)
    (σ τ : Ω → ℝ) :
    ∀ᵐ ω ∂P, ‖partialRate a φ ψ X Y u v σ τ s t ω‖ ≤
      ∫ r in Ioc s t, (factor a B+B)*totals u v (ω,r) := by
  have hi : Integrable (fun w => (factor a B+B)*totals u v w)
      (P.prod (volume.restrict (Ioc s t))) := (totals_int_segment h k hs).const_mul _
  filter_upwards [hi.prod_right_ae,Measure.ae_ae_of_ae_prod (h.slices hs),
    Measure.ae_ae_of_ae_prod (k.slices hs)] with ω hw hu hv
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) hw ?_)
  filter_upwards [hu,hv] with r h₁ h₂
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (obs_bound hp.nn hq.nn _ _)).trans
    ((rate_bound ha hp hq hd he
      (clip_slice (f := sectionAt u ω) (σ ω) h₁.slice)
      (clip_slice (f := sectionAt v ω) (τ ω) h₂.slice)).trans ?_)
  apply mul_le_mul_of_nonneg_left (add_le_add (frozen_total h₁.slice σ) (frozen_total h₂.slice τ))
  have := hp.nonneg; unfold factor; positivity

omit [IsProbabilityMeasure P] in
lemma partial_limit (h : Segment N μ X u t) (k : Segment N η Y v t)
    (hl : Localization P ℱ X σ) (hk : Localization P ℱ Y τ)
    (hs : 0 ≤ s) (φ ψ : ℝ → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => partialRate a φ ψ X Y u v (σ n) (τ n) s t ω)
      atTop (𝓝 (∫ r in Ioc s t, full a φ ψ (halfLap φ) (halfLap ψ) u v (ω,r))) := by
  filter_upwards [hl.exhaust,hk.exhaust,Measure.ae_ae_of_ae_prod (h.slices hs),
    Measure.ae_ae_of_ae_prod (k.slices hs)] with ω hx hy hu hv
  apply tendsto_const_nhds.congr'
  filter_upwards [hx.eventually (eventually_ge_atTop t),hy.eventually (eventually_ge_atTop t)]
    with n hn hm
  apply integral_congr_ae
  filter_upwards [hu,hv,ae_restrict_mem measurableSet_Ioc] with r h₁ h₂ hr
  have h₃ := hr.2.trans hn
  have h₄ := hr.2.trans hm
  change Represents (X r ω) (u r ω) at h₁
  change Represents (Y r ω) (v r ω) at h₂
  simp only [full,force,weight,stoppedY,obs,stoppedD,frozen,clip,min_eq_left h₃,min_eq_left h₄,
    ite_eq_left h₃,ite_eq_left h₄,sectionAt,h₁.eval,h₂.eval]

theorem compact (h : Segment N μ X u t) (k : Segment N η Y v t) (ha : a ∈ Ioo (1:ℝ) 2)
    (hφ : Test φ) (hψ : Test ψ) (hp : Plus B φ) (hq : Plus B ψ)
    (hd : Bounded B (halfLap φ)) (he : Bounded B (halfLap ψ)) (hs : 0 ≤ s) (hst : s ≤ t) :
    Formula P X Y u v a s t φ ψ (halfLap φ) (halfLap ψ) := by
  obtain ⟨σ,hl,hx⟩ := h.equation
  obtain ⟨τ,hk,hy⟩ := k.equation
  have ha' := zero_lt_one.trans ha.1
  have hi n := (local_rule h k hl hk hx hy ha hφ hψ hp hq hd he n).integrate hs hst le_rfl
  have hj : Integrable (fun w => (factor a B+B)*totals u v w) (P.prod (volume.restrict (Ioc s t))) :=
    (totals_int_segment h k hs).const_mul _
  have hu {r : ℝ} (hr : 0 ≤ r) := obs_limit h k hl hk hφ hψ hp hq hr
  have hm n : Integrable (partialRate a φ ψ X Y u v (σ n) (τ n) s t) P := (hi n).1
  have ht := tendsto_integral_of_dominated_convergence _ (fun n => (hm n).aestronglyMeasurable)
    hj.integral_prod_left (fun n => partial_bound h k ha' hp hq hd he hs (σ n) (τ n))
    (partial_limit h k hl hk hs φ ψ)
  have hf := full_int h k ha' hp hq hd he hs
  unfold Formula clock
  rw [integral_prod _ hf]
  exact tendsto_nhds_unique (((hu (hs.trans hst)).sub (hu hs)).congr'
    (.of_forall fun n => (hi n).2)) ht

end StableHeat.SPDE.Dynkin
