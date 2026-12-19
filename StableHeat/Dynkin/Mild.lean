import StableHeat.Dynkin.Moving

/-! The two-solution formula for bounded mild backward heat equations. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Heat
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a B C s t T : ℝ} {N : Poisson.Noise a P ℱ}
  {f g d e : Surface} {X Y : Path Ω} {μ η : State} {u v : Density Ω}

structure Flow (f d : Surface) : Prop where
  base : Field f
  term : Field d
  nn : ∀ r y, 0 ≤ f r y
  eqn : Duhamel f d

def smear (T : ℝ) (f : Surface) (n : ℕ) := reverse T (smoothen (eta n) f)

lemma smear_approx (T : ℝ) (h : Field f) :
    ∃ B, ∀ r, Approx B (fun n => smear T f n r) (reverse T f r) := by
  obtain ⟨B,hB,hb⟩ := h.bound
  refine ⟨B,fun r => ⟨fun n => ⟨((h.smooth (eta_test n)).space _).measurable,fun y => ?_⟩,
    fun y => eta_limit (h.space (T-r)) y⟩⟩
  simpa only [eta_one,one_mul] using! (eta_test n).bound_mollify (hb (T-r)) y

lemma Flow.smooth (h : Flow f d) (T : ℝ) (n : ℕ) :
    Curve T (smear T f n)
      (reverse T (forcing (smoothen (eta n) f) (smoothen (eta n) d))) :=
  h.eqn.to_curve h.base h.term h.nn _ _

lemma Flow.nn_smear (h : Flow f d) (T : ℝ) (r n y) : 0 ≤ smear T f n r y :=
  integral_nonneg fun _ => mul_nonneg (eta_nn _ _) (h.nn _ _)

lemma Flow.sequence (h : Flow f d) (T : ℝ) :
    ∃ B, ∀ r, Positive B (fun n => smear T f n r) (reverse T f r) ∧
      Approx B (fun n => smear T d n r) (reverse T d r) := by
  obtain ⟨C,hC⟩ := smear_approx T h.base
  obtain ⟨D,hD⟩ := smear_approx T h.term
  exact ⟨max C D,fun r => ⟨⟨(hC r).mono (le_max_left _ _),h.nn_smear T r⟩,
    (hD r).mono (le_max_right _ _)⟩⟩

lemma regularized (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Flow f d) (hg : Flow g e)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (n) :
    Identity P X Y u v a s t (smear T f n) (smear T g n) (smear T d n) (smear T e n) := by
  have key (f d : Surface) : heatOp (smear T f n)
      (reverse T (forcing (smoothen (eta n) f) (smoothen (eta n) d))) =
      smear T d n := by
    ext r y; simp only [heatOp,halfLap,reverse,smear,forcing,Lap,sub_add_cancel]
  have h := moving hx hy ha (hf.smooth T n) (hg.smooth T n) hs hst ht
  rwa [key,key] at h

theorem mild (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Flow f d) (hg : Flow g e)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Identity P X Y u v a s t (reverse T f) (reverse T g) (reverse T d) (reverse T e) := by
  obtain ⟨B,hB⟩ := hf.sequence T
  obtain ⟨C,hC⟩ := hg.sequence T
  let K := max B C
  have hp r := (hB r).1.mono (le_max_left _ C)
  have hq r := (hC r).1.mono (le_max_right B _)
  have hj r := (hB r).2.mono (le_max_left _ C)
  have hk r := (hC r).2.mono (le_max_right B _)
  have hi := regularized hx hy ha hf hg hs hst ht
  have hm n := (hi n).int.aestronglyMeasurable
  have hd := (totals_int_segment hx hy hs).const_mul (factor a K+K)
  have hb n : ∀ᵐ w ∂clock P s t, ‖source a (smear T f n) (smear T g n)
      (smear T d n) (smear T e n) u v w‖ ≤ (factor a K+K)*totals u v w := by
    filter_upwards [hx.slices hs,hy.slices hs] with w hu hv
    rw [Real.norm_eq_abs]
    exact force_bound (zero_lt_one.trans ha.1) ((hp w.2).plus n) ((hq w.2).plus n)
      ((hj w.2).bound n) ((hk w.2).bound n) hu.slice hv.slice
  have hl : ∀ᵐ w ∂clock P s t, Tendsto (fun n =>
      source a (smear T f n) (smear T g n) (smear T d n) (smear T e n) u v w)
        atTop (𝓝 (source a (reverse T f) (reverse T g) (reverse T d) (reverse T e) u v w)) := by
    filter_upwards [hx.slices hs,hy.slices hs] with w hu hv
    exact force_limit (zero_lt_one.trans ha.1) (hp _) (hq _) (hj _) (hk _) hu.slice hv.slice
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop hm hl,
    hasFiniteIntegral_of_dominated_convergence hd.hasFiniteIntegral hb hl⟩,?_⟩
  have h₁ := tendsto_integral_of_dominated_convergence _ hm hd hb hl
  have h₂ := (obs_converges hx hy (hp t) (hq t) (hs.trans hst)).sub
    (obs_converges hx hy (hp s) (hq s) hs)
  exact tendsto_nhds_unique (h₁.congr' (.of_forall fun n => (hi n).value)) h₂

end StableHeat.SPDE.Dynkin
