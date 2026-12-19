import StableHeat.Past.Fixed
import StableHeat.Past.Split

/-! Transport of tests conditional on a fixed event. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat Grid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a B s t T : ℝ} {N : Noise a P ℱ}
  {φ ψ : ℝ → ℝ} {X Y : Path Ω} {μ η : State} {u v : Density Ω}
  {σ τ : ℕ → Ω → ℝ} {A : Set Ω}

variable {f g d e : Surface}

theorem time_on (A : Set Ω) (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (hf : Row T B f d) (hg : Row T B g e) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Increment (P.restrict A) s t (timeCell f g d e X Y s t)
      (meanObs (P.restrict A) X Y f g s t - meanObs (P.restrict A) X Y f g t t) := by
  have h₁ : s ∈ Icc 0 T := ⟨hs,hst.trans ht⟩
  have h₂ : t ∈ Icc 0 T := ⟨hs.trans hst,ht⟩
  have hi : Integrable (timeCell f g d e X Y s t) (clock P s t) := by
    refine (((((hx.mass_bound h₂.1).1.add (hy.mass_bound h₂.1).1).comp_fst
      (volume.restrict (Ioc s t)))).const_mul B).mono' (time_meas hx hy hf hg hs hst ht) ?_
    filter_upwards [clock_time P s t] with w hw
    rw [Real.norm_eq_abs]
    exact time_bound hf hg X Y h₁ h₂ (w := w) (Icc_subset_Icc hs ht (Ioc_subset_Icc_self hw))
  have hh := hi.mono_measure (clock_le (Measure.restrict_le_self (s := A)))
  refine ⟨hh,?_⟩
  unfold clock meanObs
  rw [integral_prod _ hh,← integral_sub (obs_int hx hy (hf.data h₁) (hg.data h₁) h₂.1).integrableOn
    (obs_int hx hy (hf.data h₂) (hg.data h₂) h₂.1).integrableOn]
  apply integral_congr_ae
  filter_upwards with ω
  exact temporal_value hf.toCurve hg.toCurve hs hst ht (X t ω) (Y t ω)


theorem mesh_on (hA : MeasurableSet[ℱ s] A) (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Row T B f d) (hg : Row T B g e)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (n) :
    Increment (P.restrict A) s t (inspect (bothCell a f g d e X Y u v) n s t)
      (meanObs (P.restrict A) X Y f g t t - meanObs (P.restrict A) X Y f g s s) := by
  refine telescope_from (c := s) (G := fun r => meanObs (P.restrict A) X Y f g r r) (fun l hl r hr hz => ?_) le_rfl hst le_rfl n
  have hb := ℱ.mono hl _ hA
  replace hl := hs.trans hl
  have h₁ : l ∈ Icc 0 T := ⟨hl,hr.trans (hz.trans ht)⟩
  have h₂ : Increment (P.restrict A) l r (spaceCell a f g u v l r)
      (meanObs (P.restrict A) X Y f g l r - meanObs (P.restrict A) X Y f g l l) :=
    ⟨(full_int (hx.shrink hz) (hy.shrink hz) (zero_lt_one.trans ha.1) (hf.first _ h₁) (hg.first _ h₁)
      (hf.half _ h₁) (hg.half _ h₁) hl).mono_measure (clock_le Measure.restrict_le_self),
      Eq.symm (fixed_on hb (hx.shrink hz) (hy.shrink hz) ha (hf.smooth _ h₁) (hg.smooth _ h₁)
        (hf.nonneg _ h₁) (hg.nonneg _ h₁) hl hr)⟩
  exact (h₂.sub (time_on A (hx.shrink hz) (hy.shrink hz) hf hg hl hr (hz.trans ht))).congr .rfl (by ring)

end StableHeat.SPDE.Dynkin

