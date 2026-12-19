import StableHeat.SPDE.Action

/-! The conditional exponential formula for compact smooth spatial tests. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set MeasureTheory Filter Topology Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a B s t : ℝ} {N : Noise a P ℱ} {X : Path Ω} {μ : State}
  {u : Density Ω} {τ : ℕ → Ω → ℝ} {φ : ℝ → ℝ}

lemma Test.scale (h : Test φ) (c : ℝ) : Test (fun y => c*φ y) :=
  ⟨contDiff_const.mul h.1,HasCompactSupport.mul_left (f := fun _ => c) h.2⟩

omit m in
lemma innovation_scale (X : Path Ω) (φ : ℝ → ℝ) (σ : Ω → ℝ) (s t c : ℝ) (ω) :
    innovation X (fun y => c*φ y) σ s t ω = c * innovation X φ σ s t ω := by
  have e : lap (fun y => c*φ y) = fun y => c*lap φ y := by
    have e₁ : deriv (fun y => c*φ y) = fun y => c * deriv φ y :=
      funext fun _ => deriv_const_mul_field c
    rw [lap,e₁]
    exact funext fun _ => deriv_const_mul_field c
  simp only [innovation,drift,e,eval,integral_const_mul]
  ring

omit m in
lemma compensator_scale (X : Path Ω) (hp : ∀ y, 0 ≤ φ y) (σ : Ω → ℝ) (s t : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (ω) :
    compensator a X (fun y => c*φ y) σ s t ω = c^a * compensator a X φ σ s t ω := by
  simp only [compensator,eval,mul_rpow hc (hp _),integral_const_mul]

lemma Segment.exp_compact (h : Segment N μ X u t) (ha : a ∈ Ioo (1:ℝ) 2)
    (hl : Localization P ℱ X τ) (he : TestedUntil N X u τ t) (n : ℕ)
    (hf : Test φ) (hp : ∀ y, 0 ≤ φ y) (hs : 0 ≤ s) (ht : s ≤ t) :
    Measurable[ℱ t] (tilt a 1 (innovation X φ (τ n) s t) (compensator a X φ (τ n) s t)) ∧
    UnitMean P (ℱ s) (tilt a 1 (innovation X φ (τ n) s t) (compensator a X φ (τ n) s t)) := by
  let _ := N.complete
  have hI := he n φ hf _ hs _ ht le_rfl
  have hh := h.action_eq ha (fun ω => (hl.bounds n ω).1) hs hp hI
  obtain ⟨C,hC⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hb := compensator_bound (zero_lt_one.trans ha.1).le hf hp hc
    (fun y => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC y))
    hs hl h.cadlag n t
  have hx := hI.exponential hp (K := C^a*(n:ℝ)) (by positivity)
    (by filter_upwards [hh,hb] with ω heq hle; exact heq.le.trans hle)
  obtain ⟨h₁,h₂⟩ := hI.adapted ht
  unfold tilt
  simp only [one_rpow,one_mul]
  refine ⟨(h₁.neg.sub (measurable_ae hh.symm h₂)).exp,
    fun _ => (exp_pos _).le,fun A hA => ?_⟩
  rw [← hx.2 A hA]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hh] with ω heq
  simp only [heq]

theorem Segment.fixed (h : Segment N μ X u t) (ha : a ∈ Ioo (1:ℝ) 2)
    (hl : Localization P ℱ X τ) (he : TestedUntil N X u τ t) (n : ℕ)
    (hf : Test φ) (hp : ∀ y, 0 ≤ φ y) (hs : 0 ≤ s) (ht : s ≤ t) :
    Exponential a P ℱ s t (innovation X φ (τ n) s t) (compensator a X φ (τ n) s t) := by
  have hz (c : ℝ) (hc : 0 < c) := h.exp_compact ha hl he n (hf.scale c)
    (fun y => mul_nonneg hc.le (hp y)) hs ht
  have e (c : ℝ) (hc : 0 < c) :
      tilt a 1 (innovation X (fun y => c*φ y) (τ n) s t)
        (compensator a X (fun y => c*φ y) (τ n) s t) =
      tilt a c (innovation X φ (τ n) s t) (compensator a X φ (τ n) s t) := by
    ext ω
    simp only [tilt,innovation_scale,compensator_scale X hp _ _ _ hc.le,one_rpow,one_mul]
  refine ⟨?_,fun c hc => (e c hc) ▸ (hz c hc).1,fun c hc => (e c hc) ▸ (hz c hc).2⟩
  exact ae_of_all _ fun _ => integral_nonneg fun _ =>
    eval_nn _ fun y => rpow_nonneg (hp y) _

end StableHeat.SPDE
