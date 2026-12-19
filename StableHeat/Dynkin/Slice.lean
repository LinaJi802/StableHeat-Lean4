import StableHeat.SPDE.Density
import StableHeat.Dynkin.Stopped

/-! Density-time evaluations. These are ordinary Lebesgue integrals, so
the time-space maps needed later can be obtained directly from the
predictable densities. -/
noncomputable section
namespace StableHeat.SPDE
open Set Real Filter Topology MeasureTheory Poisson Heat
variable {a s t : ℝ} {f g φ : ℝ → ℝ} {μ : State}

structure Slice (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ x, 0 ≤ f x
  int : Integrable f

def total (f : ℝ → ℝ) := ∫ x, f x
def pair (f φ : ℝ → ℝ) := ∫ x, f x * φ x

lemma Slice.pos (h : Slice f) : 0 ≤ total f := integral_nonneg h.nn
lemma Slice.integral (h : Slice f) (k : BB φ) : Integrable (fun y => f y * φ y) := by
  obtain ⟨C,hC⟩ := k.bound
  refine (h.int.mul_const C).mono' (h.meas.mul k.meas).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.nn _)]
  exact mul_le_mul_of_nonneg_left (hC _) (h.nn _)

lemma Slice.bound (h : Slice f) (k : BB φ) {B : ℝ} (hb : ∀ y, |φ y| ≤ B) :
    |pair f φ| ≤ B * total f := by
  refine abs_integral_le_integral_abs.trans ((integral_mono (h.integral k).abs
    (h.int.const_mul B) fun y => ?_).trans_eq (integral_const_mul _ _))
  rw [abs_mul,abs_of_nonneg (h.nn _),mul_comm]
  exact mul_le_mul_of_nonneg_right (hb _) (h.nn _)

lemma Slice.pair_nn (h : Slice f) (hn : ∀ y, 0 ≤ φ y) : 0 ≤ pair f φ :=
  integral_nonneg fun y => mul_nonneg (h.nn y) (hn y)

lemma Slice.zero : Slice (fun _ => 0) := ⟨measurable_const,fun _ => le_rfl,integrable_zero _ _ _⟩

structure Represents (μ : State) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ x, 0 ≤ f x
  rep : (μ : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (f y))

lemma Represents.slice (h : Represents μ f) : Slice f :=
  ⟨h.meas,h.nn,density_int h.meas h.nn h.rep⟩

lemma Represents.eval (h : Represents μ f) (φ) : SPDE.eval μ φ = pair f φ := by
  rw [SPDE.eval,h.rep,integral_withDensity_eq_integral_toReal_smul h.meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [pair,smul_eq_mul,ENNReal.toReal_ofReal (h.nn _)]

lemma Represents.total (h : Represents μ f) : SPDE.total f = mass μ := by
  simpa only [SPDE.total,eval_one,pair,mul_one] using (h.eval (fun _ => 1)).symm

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}

def clock (P : Measure Ω) (s t : ℝ) := P.prod (volume.restrict (Ioc s t))
instance [IsFiniteMeasure P] : IsFiniteMeasure (clock P s t) := by unfold clock; infer_instance

lemma Segment.slices (h : Segment N μ X u t) (hs : 0 ≤ s) :
    ∀ᵐ w ∂clock P s t, Represents (X w.2 w.1) (u w.2 w.1) := by
  have hh : Ioc s t ⊆ Ioi 0 := fun _ hr => hs.trans_lt hr.1
  have ht : ∀ᵐ w ∂clock P s t, w.2 ∈ Ioc s t :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht,ae_mono (Measure.prod_mono le_rfl
    (Measure.restrict_mono_set volume hh)) h.represents] with w hr hw
  exact ⟨h.predictable.space _ _,h.nonneg _ _,hw hr.2⟩

lemma Predictable.section (h : Predictable ℱ u) (ω : Ω) :
    Measurable (Function.uncurry (fun s y => u s ω y)) :=
  h.meas.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

lemma Predictable.total (h : Predictable ℱ u) :
    Measurable (fun w : Ω × ℝ => SPDE.total (u w.2 w.1)) := by
  have hh : Measurable (fun w : (Ω × ℝ) × ℝ => u w.1.2 w.1.1 w.2) :=
    h.meas.comp (((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

variable [IsProbabilityMeasure P]
lemma Segment.total_integrable (h : Segment N μ X u t) (hs : 0 ≤ s) :
    Integrable (fun w => total (u w.2 w.1)) (clock P s t) := by
  rw [clock,integrable_prod_iff' h.predictable.total.aestronglyMeasurable]
  have hh := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (show ∀ᵐ w ∂P.prod (volume.restrict (Ioc s t)), Represents (X w.2 w.1) (u w.2 w.1)
      from h.slices hs))
  have hi : ∀ᵐ r ∂volume.restrict (Ioc s t),
      Integrable (fun ω => total (u r ω)) P ∧ (∫ ω, ‖total (u r ω)‖ ∂P) ≤ mass μ := by
    filter_upwards [hh,ae_restrict_mem measurableSet_Ioc] with r hr he
    have hm := (h.shrink he.2).mass_bound (hs.trans he.1.le)
    constructor
    · exact hm.1.congr (hr.mono fun _ hw => hw.total.symm)
    · refine le_trans (le_of_eq (integral_congr_ae ?_)) hm.2
      filter_upwards [hr] with ω hw
      change Represents (X r ω) (u r ω) at hw
      rw [Real.norm_eq_abs,abs_of_nonneg hw.slice.pos,hw.total]
  refine ⟨hi.mono (fun _ he => he.1),IntegrableOn.of_bound (by finiteness)
    (h.predictable.total.norm.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable (mass μ) ?_⟩
  filter_upwards [hi] with r he
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact he.2

omit [IsProbabilityMeasure P] in
lemma Solution.slices (h : Solution N μ X u) (hs : 0 ≤ s) (t) :
    ∀ᵐ w ∂clock P s t, Represents (X w.2 w.1) (u w.2 w.1) :=
  (h.segment t).slices hs

lemma Solution.total_integrable (h : Solution N μ X u) (hs : 0 ≤ s) (t) :
    Integrable (fun w => total (u w.2 w.1)) (clock P s t) :=
  (h.segment t).total_integrable hs

end StableHeat.SPDE
