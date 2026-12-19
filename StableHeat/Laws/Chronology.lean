import StableHeat.Laws.Determining
import StableHeat.SPDE.FirstMoment

/-! Ordered products of time coordinates generate the process
σ-algebra. No independence of the coordinate random variables is assumed. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set Filter MeasureTheory Topology Laws Heat
open scoped NNReal

abbrev Sample := ℝ≥0 → State
def coord (t : ℝ≥0) (g : ℝ → ℝ) (w : Sample) := transform g (w t)

lemma coord_obs (t : ℝ≥0) {g} (hg : Data g) : Observable (coord t g) :=
  ⟨(transform_meas hg.meas hg.nn).comp (measurable_pi_apply _),
    fun _ => ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (eval_nn _ hg.nn))⟩⟩

lemma meas_of_transforms {Ω : Type*} [m : MeasurableSpace Ω] {X : Ω → State}
    (h : ∀ g, Data g → Measurable fun ω => transform g (X ω)) : Measurable X := by
  have hm : Measurable (fun ω => (X ω : Measure ℝ)) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    let f := s.indicator fun _ => (1:ℝ)
    have hf : Data f := ⟨⟨measurable_const.indicator hs,1,fun x => by
      by_cases hx : x ∈ s <;> simp [f,hx]⟩,indicator_nonneg (fun _ _ => zero_le_one)⟩
    have e (ω) : (X ω : Measure ℝ) s = ENNReal.ofReal (-log (transform f (X ω))) := by
      simp only [transform,log_exp,neg_neg,eval,f,integral_indicator_const _ hs,
        smul_eq_mul,mul_one,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [e]
    exact (h _ hf).log.neg.ennreal_ofReal
  exact hm.subtype_mk (h := fun ω => (X ω).2)

inductive History : ℝ≥0 → (Sample → ℝ) → Prop
  | one (t) : History t (fun _ => 1)
  | push {s t : ℝ≥0} {F : Sample → ℝ} {f : ℝ → ℝ} (h : History s F)
      (hst : s ≤ t) (hf : Data f) : History t (fun w => F w * coord s f w)

namespace History
variable {F : Sample → ℝ} {s t u : ℝ≥0}

lemma obs (h : History t F) : Observable F := by
  induction h with
  | one _ => exact Observable.one
  | push _ _ hf ih => exact ih.mul (coord_obs _ hf)

lemma extend (h : History s F) (hst : s ≤ t) : History t F := by
  cases h with
  | one => exact .one _
  | push h₀ h₁ h₂ => exact .push h₀ (h₁.trans hst) h₂

lemma insert (h : History t F) {g : ℝ → ℝ} (hg : Data g) (hut : u ≤ t) :
    History t (fun w => F w * coord u g w) := by
  induction h with
  | one _ => exact .push (.one _) hut hg
  | @push s t F f h₀ hst hf ih =>
    rcases le_total u s with hus | hsu
    · simpa only [mul_right_comm (F _) (coord u g _)] using (ih hus).push hst hf
    · exact (h₀.push hsu hf).push hut hg

end History

def histories : Set (Sample → ℝ) := {F | ∃ t, History t F}

lemma histories_coord (s : ℝ≥0) {g : ℝ → ℝ} (hg : Data g) : Multiplier histories (coord s g) := by
  refine ⟨coord_obs _ hg,?_⟩
  rintro F ⟨t,ht⟩
  exact ⟨max s t,(ht.extend (le_max_right _ _)).insert hg (le_max_left _ _)⟩

theorem histories_ext {μ ν : Measure Sample} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Agree histories μ ν) : μ = ν := by
  apply h.ext ⟨0,.one _⟩ (fun _ ⟨_,h⟩ => h.obs)
  intro M hM
  suffices hm : @Measurable Sample Sample M MeasurableSpace.pi id from
    fun _ hs => hm hs
  exact Measurable.of_eval fun t => meas_of_transforms fun _ hg => hM _ (histories_coord t hg)

end StableHeat.SPDE
