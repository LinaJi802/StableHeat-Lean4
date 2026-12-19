import StableHeat.Past.Rule

/-! The exponential identity on an arbitrary event from the past. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat Grid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a B s t T : ℝ} {N : Noise a P ℱ}
  {φ ψ : ℝ → ℝ} {X Y : Path Ω} {μ η : State} {u v : Density Ω}
  {σ τ : ℕ → Ω → ℝ} {A : Set Ω}


omit [IsProbabilityMeasure P] in
lemma clock_le {Q : Measure Ω} (h : Q ≤ P) {s t : ℝ} :
    clock Q s t ≤ clock P s t := Measure.prod_mono h le_rfl

lemma obs_limit_on {H : ℝ} (A : Set Ω) (h : Segment N μ X u H) (k : Segment N η Y v H)
    (hl : Localization P ℱ X σ) (hk : Localization P ℱ Y τ)
    (hφ : Test φ) (hψ : Test ψ) (hp : Plus B φ) (hq : Plus B ψ) (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ ω, stoppedY φ ψ X Y (σ n) (τ n) ω t ∂P.restrict A) atTop
      (𝓝 (∫ ω, obs φ ψ (X t ω) (Y t ω) ∂P.restrict A)) := by
  have hm n := (h.stopped_meas hl n hφ.eval_cont (eval_meas_nn hp.meas hp.nn) ht).add
    (k.stopped_meas hk n hψ.eval_cont (eval_meas_nn hq.meas hq.nn) ht)
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((hm n).neg.exp.mono (ℱ.le _) le_rfl).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs]; exact obs_bound hp.nn hq.nn _ _) ?_
  filter_upwards [ae_restrict_of_ae hl.exhaust,ae_restrict_of_ae hk.exhaust] with ω hs hr
  apply tendsto_const_nhds.congr'
  filter_upwards [hs.eventually (eventually_ge_atTop t),hr.eventually (eventually_ge_atTop t)]
    with n hu hv
  simp only [stoppedY,min_eq_left hu,min_eq_left hv]


theorem compact_on (hA : MeasurableSet[ℱ s] A) (h : Segment N μ X u t) (k : Segment N η Y v t) (ha : a ∈ Ioo (1:ℝ) 2)
    (hφ : Test φ) (hψ : Test ψ) (hp : Plus B φ) (hq : Plus B ψ)
    (hd : Bounded B (halfLap φ)) (he : Bounded B (halfLap ψ)) (hs : 0 ≤ s) (hst : s ≤ t) :
    Formula (P.restrict A) X Y u v a s t φ ψ (halfLap φ) (halfLap ψ) := by
  obtain ⟨σ,hl,hx⟩ := h.equation
  obtain ⟨τ,hk,hy⟩ := k.equation
  have ha' := zero_lt_one.trans ha.1
  have hi n := (local_rule h k hl hk hx hy ha hφ hψ hp hq hd he n).integrate_on hs hst le_rfl hA
  have hj : Integrable (fun w => (factor a B+B)*totals u v w) (P.prod (volume.restrict (Ioc s t))) :=
    (totals_int_segment h k hs).const_mul _
  have hu {r : ℝ} (hr : 0 ≤ r) := obs_limit_on A h k hl hk hφ hψ hp hq hr
  have hm n : Integrable (partialRate a φ ψ X Y u v (σ n) (τ n) s t) (P.restrict A) := (hi n).1
  have ht := tendsto_integral_of_dominated_convergence _ (fun n => (hm n).aestronglyMeasurable)
    hj.integral_prod_left.integrableOn (fun n => ae_restrict_of_ae <| partial_bound h k ha' hp hq hd he hs (σ n) (τ n))
    (ae_restrict_of_ae <| partial_limit h k hl hk hs φ ψ)
  have hf := full_int h k ha' hp hq hd he hs
  unfold Formula clock
  rw [integral_prod _ (hf.mono_measure (clock_le Measure.restrict_le_self))]
  exact tendsto_nhds_unique (((hu (hs.trans hst)).sub (hu hs)).congr'
    (.of_forall fun n => (hi n).2)) ht

end StableHeat.SPDE.Dynkin

