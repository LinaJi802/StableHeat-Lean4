import StableHeat.Shift.Bins

/-! A determining family on the full configuration space, including the allocation to finite bins. -/
noncomputable section
namespace StableHeat.Cloud
open Real Set MeasureTheory Filter Topology Function Poisson
open scoped ENNReal
variable {a s t r : ℝ} {A : Set World} {f g : Mark → ℝ} {F G : World → ℝ} {ω : World} {p : Mark}


open Laws

structure Reads (a t : ℝ) (F : World → ℝ) : Prop extends Observable F where
  linear : ∃ f, Probe a f ∧
    (∀ᵐ ω ∂base a, F ω = exp (-raw N f ω)) ∧
    (∀ᵐ ω ∂base a, F (future a t ω) = exp (-raw N (delay t f) ω))

lemma reads_one (a t) : Reads a t (fun _ => 1) := by
  refine ⟨Observable.one,fun _ => 0,⟨measurable_const,⟨0,fun _ => by simp⟩,by simp⟩,?_,?_⟩
  · simp [raw]
  have he : delay t (fun _ => 0) = fun _ => 0 := by
    funext p; by_cases hp : p ∈ later t <;> simp [delay,hp]
  simp [he,raw]

lemma Reads.mul (h : Reads a t F) (k : Reads a t G) (ht : 0 ≤ t) :
    Reads a t (fun ω => F ω*G ω) := by
  obtain ⟨f,hf,h₁,h₂⟩ := h.linear
  obtain ⟨g,hg,h₃,h₄⟩ := k.linear
  refine ⟨h.toObservable.mul k.toObservable,fun p => f p+g p,hf.add hg,?_,?_⟩
  · filter_upwards [h₁,h₃,(raw_int _ hf.meas hf.integrable).1,
      (raw_int _ hg.meas hg.integrable).1] with ω hi hj h₅ h₆
    rw [hi,hj,raw,raw,raw,integral_add h₅ h₆,neg_add,exp_add]
  · have he : delay t (fun p => f p+g p) = fun p => delay t f p+delay t g p := by
      funext p
      by_cases hp : p ∈ later t <;> simp [delay,hp]
    have hu := hf.delay ht
    have hv := hg.delay ht
    filter_upwards [h₂,h₄,(raw_int _ hu.meas hu.integrable).1,
      (raw_int _ hv.meas hv.integrable).1] with ω hi hj h₅ h₆
    rw [hi,hj,he,raw,raw,raw,integral_add h₅ h₆,neg_add,exp_add]

def viewBin (i : ℕ) (B : Set Mark) (ω : World) := exp (-(ω i : Measure Mark).real B)
lemma reads_bin (a) (ht : 0 ≤ t) (i : ℕ) {B : Set Mark} (hB : MeasurableSet B) :
    Reads a t (viewBin i B) := by
  let D := B ∩ area (intensity a) i
  have hm := hB.inter (marea (intensity a) i)
  let f := D.indicator fun _ => (1:ℝ)
  have hf : Probe a f := by
    refine ⟨measurable_const.indicator hm,⟨1,fun p => by by_cases h : p ∈ D <;> simp [f,h]⟩,?_⟩
    apply lt_of_le_of_lt (measure_mono (t := area (intensity a) i) ?_)
    · simpa only [part,Measure.restrict_apply_univ] using measure_lt_top (part (intensity a) i) univ
    intro p hp
    exact (show p ∈ D from by by_contra h; exact hp (Set.indicator_of_notMem h _)).2
  have he (m : Measure Mark) :
      (∫ p, f p ∂m) = (m.restrict (area (intensity a) i)).real B := by
    rw [show f = D.indicator (fun _ => (1:ℝ)) from rfl,
      integral_indicator_const _ hm,smul_eq_mul,mul_one,Measure.real,Measure.real,
      Measure.restrict_apply hB]
  have hu : Observable (viewBin i B) := by
    refine ⟨(((Measure.measurable_coe hB).comp
      (measurable_subtypeVal.comp (measurable_pi_apply i))).ennreal_toReal).neg.exp,
      fun _ => ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)⟩⟩
  refine ⟨hu,f,hf,?_,?_⟩
  · filter_upwards [proper_bins a] with ω hw
    rw [viewBin,raw,he,hw]
  · filter_upwards [recent_finite a ht] with ω hw
    rw [viewBin,raw,delay_int _ hf.meas,he,future,bin_eq (hw i)]

lemma reads_ext {μ ν : Measure World} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ht : 0 ≤ t) (he : ∀ F, Reads a t F → (∫ ω, F ω ∂μ) = ∫ ω, F ω ∂ν) : μ = ν := by
  refine Agree.ext (T := {F | Reads a t F}) he (reads_one ..) (fun F h => h.toObservable) ?_
  intro M hm
  have hv (i : ℕ) {B : Set Mark} (hB : MeasurableSet B) : Measurable[M] (viewBin i B) :=
    hm _ ⟨(reads_bin a ht i hB).toObservable,fun _ h => Reads.mul h (reads_bin a ht i hB) ht⟩
  have h : @Measurable World World M MeasurableSpace.pi id := by
    refine @Measurable.of_eval World ℕ (fun _ => Bin Mark) M _ id (fun i => ?_)
    have h' : Measurable[M] (fun ω : World => (ω i : Measure Mark)) := by
      apply Measure.measurable_of_measurable_coe
      intro B hB
      have hi : (fun ω : World => (ω i : Measure Mark) B) =
        (fun ω => ENNReal.ofReal (-log (viewBin i B ω))) := by
        funext ω
        rw [viewBin,log_exp,neg_neg,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hi]
      exact (hv _ hB).log.neg.ennreal_ofReal
    exact h'.subtype_mk
  exact fun _ hA => h hA

end StableHeat.Cloud
