import StableHeat.Dynkin.Row

/-! Integral of the temporal term for one dyadic cell. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat Grid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a B s t T : ℝ} {N : Noise a P ℱ}
  {f g d e : Surface} {X Y : Path Ω} {μ η : State} {u v : Density Ω}

def timeCell (f g d e : Surface) (X Y : Path Ω) : Cell Ω := fun s t w =>
  secant f g s t (X t w.1) (Y t w.1) * sumEval d e w.2 (X t w.1) (Y t w.1)

def meanObs (P : Measure Ω) (X Y : Path Ω) (f g : Surface) (s t : ℝ) :=
  ∫ ω, obs (f s) (g s) (X t ω) (Y t ω) ∂P

omit m in
lemma time_bound (hf : Row T B f d) (hg : Row T B g e) (X Y : Path Ω) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) {w : Ω × ℝ} (hr : w.2 ∈ Icc 0 T) :
    |timeCell f g d e X Y s t w| ≤ B*(mass (X t w.1)+mass (Y t w.1)) := by
  rw [timeCell,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (secant_bound hf.toCurve hg.toCurve hs ht _ _)).trans
    (sumEval_bound hf hg hr _ _)

omit [IsProbabilityMeasure P] in
lemma time_meas (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (hf : Row T B f d) (hg : Row T B g e) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    AEStronglyMeasurable (timeCell f g d e X Y s t) (clock P s t) := by
  have h₁ := (hx.adapted t (hs.trans hst)).mono (ℱ.le _) le_rfl
  have h₂ := (hy.adapted t (hs.trans hst)).mono (ℱ.le _) le_rfl
  have hm (r) (hr : r ∈ Icc 0 T) : Measurable (fun w : Ω × ℝ => sumEval f g r (X t w.1) (Y t w.1)) :=
    ((eval_meas (hf.base.bb hr)).comp (h₁.comp measurable_fst)).add
      ((eval_meas (hg.base.bb hr)).comp (h₂.comp measurable_fst))
  have he := slopeE_cont.measurable.comp ((hm s ⟨hs,hst.trans ht⟩).prodMk (hm t ⟨hs.trans hst,ht⟩))
  exact he.aestronglyMeasurable.mul ((hf.time.moving_eval h₁ hs hst ht).add
    (hg.time.moving_eval h₂ hs hst ht))

theorem time_increment (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (hf : Row T B f d) (hg : Row T B g e) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Increment P s t (timeCell f g d e X Y s t)
      (meanObs P X Y f g s t - meanObs P X Y f g t t) := by
  have h₁ : s ∈ Icc 0 T := ⟨hs,hst.trans ht⟩
  have h₂ : t ∈ Icc 0 T := ⟨hs.trans hst,ht⟩
  have hi : Integrable (timeCell f g d e X Y s t) (clock P s t) := by
    refine (((((hx.mass_bound h₂.1).1.add (hy.mass_bound h₂.1).1).comp_fst
      (volume.restrict (Ioc s t)))).const_mul B).mono' (time_meas hx hy hf hg hs hst ht) ?_
    filter_upwards [clock_time P s t] with w hw
    rw [Real.norm_eq_abs]
    exact time_bound hf hg X Y h₁ h₂ (w := w) (Icc_subset_Icc hs ht (Ioc_subset_Icc_self hw))
  refine ⟨hi,?_⟩
  unfold clock meanObs
  rw [integral_prod _ hi,← integral_sub (obs_int hx hy (hf.data h₁) (hg.data h₁) h₂.1)
    (obs_int hx hy (hf.data h₂) (hg.data h₂) h₂.1)]
  apply integral_congr_ae
  filter_upwards with ω
  exact temporal_value hf.toCurve hg.toCurve hs hst ht (X t ω) (Y t ω)

def spaceCell (a : ℝ) (f g : Surface) (u v : Density Ω) : Cell Ω :=
  fun s _ => full a (f s) (g s) (halfLap (f s)) (halfLap (g s)) u v
def bothCell (a : ℝ) (f g d e : Surface) (X Y : Path Ω) (u v : Density Ω) : Cell Ω :=
  fun s t w => spaceCell a f g u v s t w - timeCell f g d e X Y s t w

theorem mesh_increment (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Row T B f d) (hg : Row T B g e)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (n) :
    Increment P s t (inspect (bothCell a f g d e X Y u v) n s t)
      (meanObs P X Y f g t t - meanObs P X Y f g s s) := by
  refine telescope (G := fun r => meanObs P X Y f g r r) (fun l hl r hr hz => ?_) hs hst le_rfl n
  have h₁ : l ∈ Icc 0 T := ⟨hl,hr.trans (hz.trans ht)⟩
  have h₂ : Increment P l r (spaceCell a f g u v l r)
      (meanObs P X Y f g l r - meanObs P X Y f g l l) :=
    ⟨full_int (hx.shrink hz) (hy.shrink hz) (zero_lt_one.trans ha.1) (hf.first _ h₁) (hg.first _ h₁)
      (hf.half _ h₁) (hg.half _ h₁) hl,
      Eq.symm (fixed (hx.shrink hz) (hy.shrink hz) ha (hf.smooth _ h₁) (hg.smooth _ h₁)
        (hf.nonneg _ h₁) (hg.nonneg _ h₁) hl hr)⟩
  exact (h₂.sub (time_increment (hx.shrink hz) (hy.shrink hz) hf hg hl hr (hz.trans ht))).congr .rfl (by ring)

end StableHeat.SPDE.Dynkin
