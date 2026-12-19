import StableHeat.Dynkin.Common

/-! Absolute variation on the localization interval. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a B s t T : ℝ} {N : Noise a P ℱ}
  {φ ψ d e : ℝ → ℝ} {X Y : Path Ω} {μ η : State} {u v : Density Ω}
  {σ τ : Ω → ℝ} {ω : Ω} {n : ℕ}

def varSum (u v : Density Ω) (σ τ : Ω → ℝ) (ω : Ω) (r : ℝ) :=
  total (frozen u σ ω r) + total (frozen v τ ω r)

def stoppedE (a : ℝ) (φ ψ : ℝ → ℝ) (u v : Density Ω) (σ τ : Ω → ℝ) (ω : Ω) (r : ℝ) :=
  energy a φ ψ (frozen u σ ω r) (frozen v τ ω r)

def stoppedD (a : ℝ) (φ ψ : ℝ → ℝ) (u v : Density Ω) (σ τ : Ω → ℝ) (ω : Ω) (r : ℝ) :=
  rate a φ ψ (halfLap φ) (halfLap ψ) (frozen u σ ω r) (frozen v τ ω r)

structure Limited (X : Path Ω) (u : Density Ω) (σ : Ω → ℝ) (ω : Ω) (T : ℝ) (n : ℕ)
    : Prop extends Valid X u ω T where
  nn : 0 ≤ σ ω
  variation : (∫ r in Ioc 0 (σ ω), mass (X r ω)) ≤ n

lemma limited (h : Segment N μ X u T) {ρ : ℕ → Ω → ℝ}
    (hl : Localization P ℱ X ρ) (n : ℕ) : ∀ᵐ ω ∂P, Limited X u (ρ n) ω T n := by
  filter_upwards [valid h,hl.control n] with ω hv hc
  exact ⟨hv,(hl.bounds _ _).1,hc⟩

omit m in
lemma Limited.slice (h : Limited X u σ ω T n) :
    ∀ᵐ r ∂volume.restrict (Ioc 0 T), Slice (frozen u σ ω r) :=
  h.rep.mono fun _ hr => clip_slice (f := sectionAt u ω) _ hr.slice

omit m in
lemma Limited.majorant (h : Limited X u σ ω T n) (k : Limited Y v τ ω T n)
    {C : ℝ} (hc : 0 ≤ C) {f : ℝ → ℝ} (hm : Measurable f)
    (hb : ∀ᵐ r ∂volume.restrict (Ioc 0 T), |f r| ≤ C * varSum u v σ τ ω r) :
    IntegrableOn f (Ioc 0 T) ∧ (∫ r in Ioc 0 T, |f r|) ≤ C * (n+n:ℝ) := by
  have hi := h.clip_total (σ ω)
  have hj := k.clip_total (τ ω)
  have hl := (hi.add hj).const_mul C
  have hf := hl.mono' hm.aestronglyMeasurable (hb.mono fun r hr => by
    rw [Real.norm_eq_abs]; exact hr)
  refine ⟨hf,(integral_mono_ae hf.abs hl hb).trans ?_⟩
  rw [integral_const_mul,integral_add' hi hj]
  exact mul_le_mul_of_nonneg_left (add_le_add (h.control h.nn h.variation)
    (k.control k.nn k.variation)) hc

lemma Limited.energy (h : Limited X u σ ω T n) (k : Limited Y v τ ω T n)
    (hu : Predictable ℱ u) (hv : Predictable ℱ v)
    (ha : 0 < a) (hφ : Plus B φ) (hψ : Plus B ψ) :
    IntegrableOn (stoppedE a φ ψ u v σ τ ω) (Ioc 0 T) ∧
    (∫ r in Ioc 0 T, |stoppedE a φ ψ u v σ τ ω r|) ≤ factor a B * (n+n:ℝ) := by
  apply h.majorant k (by have := hφ.nonneg; unfold factor; positivity)
    (energy_meas a (clip_meas (hu.section ω) _) (clip_meas (hv.section ω) _) hφ.meas hψ.meas)
  filter_upwards [h.slice,k.slice] with r hr hr'
  exact energy_bound ha hφ hψ hr hr'

lemma Limited.rate (h : Limited X u σ ω T n) (k : Limited Y v τ ω T n)
    (hu : Predictable ℱ u) (hv : Predictable ℱ v)
    (ha : 0 < a) (hφ : Plus B φ) (hψ : Plus B ψ)
    (hd : Bounded B (halfLap φ)) (he : Bounded B (halfLap ψ)) :
    IntegrableOn (stoppedD a φ ψ u v σ τ ω) (Ioc 0 T) ∧
    (∫ r in Ioc 0 T, |stoppedD a φ ψ u v σ τ ω r|) ≤ (factor a B+B) * (n+n:ℝ) := by
  apply h.majorant k (by have := hφ.nonneg; unfold factor; positivity)
    (rate_meas a (clip_meas (hu.section ω) _) (clip_meas (hv.section ω) _)
      hφ.meas hψ.meas hd.meas he.meas)
  filter_upwards [h.slice,k.slice] with r hr hr'
  exact rate_bound ha hφ hψ hd he hr hr'

lemma Limited.expand (h : Limited X u σ ω T n) (k : Limited Y v τ ω T n)
    (hu : Predictable ℱ u) (hv : Predictable ℱ v)
    (ha : 0 < a) (hφ : Plus B φ) (hψ : Plus B ψ)
    (hd : Bounded B (halfLap φ)) (he : Bounded B (halfLap ψ)) (hs : 0 ≤ s) (ht : t ≤ T) :
    (∫ r in Ioc s t, stoppedD a φ ψ u v σ τ ω r) =
      (∫ r in Ioc s t, stoppedE a φ ψ u v σ τ ω r) -
      (drift X φ ω (min s (σ ω)) (min t (σ ω)) + drift Y ψ ω (min s (τ ω)) (min t (τ ω))) := by
  have hi := (h.energy k hu hv ha hφ hψ).1.mono_set (Ioc_subset_Ioc hs ht)
  have hj := (h.pair hu (σ ω) hd).mono_set (Ioc_subset_Ioc hs ht)
  have hk := (k.pair hv (τ ω) he).mono_set (Ioc_subset_Ioc hs ht)
  rw [← h.drift hs ht,← k.drift hs ht,← integral_add' hj hk,← integral_sub' hi (hj.add hk)]
  rfl

end StableHeat.SPDE.Dynkin
