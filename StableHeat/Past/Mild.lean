import StableHeat.Past.Moving

/-! Conditional version of the common-noise formula. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat Grid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a B s t T : ℝ} {N : Noise a P ℱ}
  {φ ψ : ℝ → ℝ} {X Y : Path Ω} {μ η : State} {u v : Density Ω}
  {σ τ : ℕ → Ω → ℝ} {A : Set Ω}

variable {f g d e : Surface}

lemma regularized_on (hA : MeasurableSet[ℱ s] A) (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Flow f d) (hg : Flow g e)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (n) :
    Identity (P.restrict A) X Y u v a s t (smear T f n) (smear T g n) (smear T d n) (smear T e n) := by
  have key (f d : Surface) : heatOp (smear T f n)
      (reverse T (forcing (smoothen (eta n) f) (smoothen (eta n) d))) =
      smear T d n := by
    ext r y; simp only [heatOp,halfLap,reverse,smear,forcing,Lap,sub_add_cancel]
  have h := moving_on hA hx hy ha (hf.smooth T n) (hg.smooth T n) hs hst ht
  rwa [key,key] at h

theorem mild_on (hA : MeasurableSet[ℱ s] A) (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Flow f d) (hg : Flow g e)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Identity (P.restrict A) X Y u v a s t (reverse T f) (reverse T g) (reverse T d) (reverse T e) := by
  obtain ⟨B,hB⟩ := hf.sequence T
  obtain ⟨C,hC⟩ := hg.sequence T
  let K := max B C
  have hp r := (hB r).1.mono (le_max_left _ C)
  have hq r := (hC r).1.mono (le_max_right B _)
  have hj r := (hB r).2.mono (le_max_left _ C)
  have hk r := (hC r).2.mono (le_max_right B _)
  have hi := regularized_on hA hx hy ha hf hg hs hst ht
  have hm n := (hi n).int.aestronglyMeasurable
  have hd := ((totals_int_segment hx hy hs).mono_measure (clock_le (Measure.restrict_le_self (s := A)))).const_mul (factor a K+K)
  have hb n : ∀ᵐ w ∂clock (P.restrict A) s t, ‖source a (smear T f n) (smear T g n)
      (smear T d n) (smear T e n) u v w‖ ≤ (factor a K+K)*totals u v w := by
    apply ae_mono (clock_le Measure.restrict_le_self)
    filter_upwards [hx.slices hs,hy.slices hs] with w hu hv
    rw [Real.norm_eq_abs]
    exact force_bound (zero_lt_one.trans ha.1) ((hp w.2).plus n) ((hq w.2).plus n)
      ((hj w.2).bound n) ((hk w.2).bound n) hu.slice hv.slice
  have hl : ∀ᵐ w ∂clock (P.restrict A) s t, Tendsto (fun n =>
      source a (smear T f n) (smear T g n) (smear T d n) (smear T e n) u v w)
        atTop (𝓝 (source a (reverse T f) (reverse T g) (reverse T d) (reverse T e) u v w)) := by
    apply ae_mono (clock_le Measure.restrict_le_self)
    filter_upwards [hx.slices hs,hy.slices hs] with w hu hv
    exact force_limit (zero_lt_one.trans ha.1) (hp _) (hq _) (hj _) (hk _) hu.slice hv.slice
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop hm hl,
    hasFiniteIntegral_of_dominated_convergence hd.hasFiniteIntegral hb hl⟩,?_⟩
  have h₁ := tendsto_integral_of_dominated_convergence _ hm hd hb hl
  have h₂ := (obs_converges_on A hx hy (hp t) (hq t) (hs.trans hst)).sub
    (obs_converges_on A hx hy (hp s) (hq s) hs)
  exact tendsto_nhds_unique (h₁.congr' (.of_forall fun n => (hi n).value)) h₂

end StableHeat.SPDE.Dynkin

