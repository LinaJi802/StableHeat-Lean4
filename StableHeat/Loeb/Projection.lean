import StableHeat.Loeb.Constant

/-! Preserving the entire original noise and its measurable functionals. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]


structure Projection (P : Measure Ω) [IsProbabilityMeasure P] (p : Sample Ω → Ω) : Prop where
  meas : Measurable p
  consistent : m ≤ compatible P p

namespace Projection

variable {p : Sample Ω → Ω}

lemma event (h : Projection P p) {A : Set Ω} (hA : MeasurableSet A) :
    p ⁻¹' A =ᵐ[law P] diag A := (h.consistent A hA).2

lemma preserving (h : Projection P p) : MeasurePreserving p (law P) P := by
  refine ⟨h.meas,Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply h.meas hA,measure_congr (h.event hA),diag_prob P hA]

lemma lower (h : Projection P p) {g : Ω → ℝ} (hg : Measurable g) :
    ∀ᵐ w ∂law P, ∀ c < g (p w), ∀ᶠ n in L, c < g (w.get n) := by
  have hu := ae_all_iff.mpr (fun q : ℚ => h.event (hg (measurableSet_Ioi (a := (q:ℝ)))))
  filter_upwards [hu] with w hw c hc
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hc
  exact Eventually.mono ((hw q).mp hq') fun n hh => hq.trans hh

lemma tracks (h : Projection P p) {g : Ω → ℝ} (hg : Measurable g) :
    Tracks P (fun _ => g) (g ∘ p) := by
  filter_upwards [h.lower hg,h.lower hg.neg] with w hw hw'
  refine tendsto_order.mpr ⟨hw,fun c hc => ?_⟩
  exact (hw' (-c) (neg_lt_neg hc)).mono fun n hn => neg_lt_neg_iff.mp hn

lemma integrate (h : Projection P p) {g : Ω → ℝ} (hg : Measurable g) :
    (∫ w, g (p w) ∂law P) = ∫ ω, g ω ∂P := by
  rw [← integral_map h.meas.aemeasurable hg.aestronglyMeasurable,h.preserving.map_eq]

end Projection

open Cloud

lemma bin_mean {E : Type*} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    (i : ℕ) {A : Set E} (hA : MeasurableSet A) :
    (∫⁻ ω, (ω i : Measure E) A ∂Cloud.prob ν) = Cloud.part ν i A := by
  have h := one_bin ν (F := fun _ => A.indicator (fun _ => (1 : ℝ≥0∞)))
    ((measurable_const.indicator hA).comp measurable_snd) i
  simpa only [lintegral_indicator hA,setLIntegral_const,one_mul,lintegral_const,
    measure_univ,mul_one,Measure.restrict_apply_univ] using h

theorem projection {E : Type*} [MetricSpace E] [ProperSpace E] [Nonempty E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [SigmaFinite ν] :
    ∃ p : Sample (Config E) → Config E, Projection (Cloud.prob ν) p := by
  have hu (i : ℕ) := Loeb.part (ν := Cloud.part ν i) (P := Cloud.prob ν)
    (X := fun _ ω => ω i) (m := inferInstance) le_rfl
    (fun _ => measurable_pi_apply i) (fun _ _ hA => (bin_mean ν i hA).le)
  choose f hm ht using hu
  let p : Sample (Config E) → Config E := fun w i => f i w
  refine ⟨p,Measurable.of_eval hm,?_⟩
  have hi : Measurable[compatible (Cloud.prob ν) p] (fun x : Config E => x) := by
    have he (i : ℕ) : Measurable[compatible (Cloud.prob ν) p] (fun x : Config E => x i) := by
      refine measure_meas (m := compatible (Cloud.prob ν) p) fun g => ?_
      exact compatible_test (p := p) ((meval g).comp (measurable_pi_apply i)) ((ht i).read g)
    exact @Measurable.of_eval (Config E) ℕ (fun _ => FiniteMeasure E)
      (compatible (Cloud.prob ν) p) _ id he
  exact fun _ hA => hi hA

end StableHeat.Loeb
