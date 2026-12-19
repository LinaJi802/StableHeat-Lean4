import StableHeat.Selection.Compact

/-! Removing the time slice of a marked configuration. This gives a measurable pre-jump evaluation at every point. -/
noncomputable section
namespace StableHeat.Cloud
open Real Set MeasureTheory Filter Topology Function Poisson
open scoped ENNReal

def wipe (t : ℝ) (ω : World) : World := fun i =>
  ⟨(ω i : Measure Mark).restrict (level t)ᶜ,inferInstance⟩

lemma mwipe {E : Type*} [MeasurableSpace E] {v : E → ℝ} {w : E → World}
    (hv : Measurable v) (hw : Measurable w) :
    Measurable fun e => wipe (v e) (w e) := by
  refine Measurable.of_eval fun i => Measurable.subtype_mk
    (Measure.measurable_of_measurable_coe _ fun A hA => ?_)
  change Measurable (fun e => (w e i : Measure Mark).restrict (level (v e))ᶜ A)
  simp_rw [Measure.restrict_apply hA,← lintegral_indicator_one (hA.inter (mlevel (v _)).compl)]
  refine mbin ((measurable_pi_apply i).comp hw)
    (F := fun e => (A ∩ (level (v e))ᶜ).indicator 1) ?_
  exact measurable_const.indicator ((measurable_snd hA).inter
    (measurableSet_eq_fun measurable_snd.fst (hv.comp measurable_fst)).compl)

lemma wipe_ae (a t) : ∀ᵐ ω ∂base a, wipe t ω = ω := by
  filter_upwards [absence (mlevel t) (level_zero a t)] with ω hw
  funext i
  apply FiniteMeasure.toMeasure_injective
  have hi : (ω i : Measure Mark) (level t) = 0 :=
    by
      rw [N,Measure.sum_apply_of_countable,tsum_eq_zero_iff] at hw
      exact hw i
  exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa))

lemma wipe_insert (a t ω) (p : Mark) :
    wipe t (mark a ω p) = if p.1 = t then wipe t ω else mark a (wipe t ω) p := by
  funext i
  apply FiniteMeasure.toMeasure_injective
  ext A hA
  by_cases hi : i = spanningSetsIndex (intensity a) p
  · subst i
    have hc (b : Bin Mark) : (put b p : Measure Mark) = (b : Measure Mark) + Measure.dirac p := rfl
    by_cases he : p.1 = t
    · simp [wipe,mark,add,injectAt,hc,Measure.restrict_apply hA,he,
        Measure.dirac_apply,indicator,level]
    · rw [ite_eq_right he]
      let j := spanningSetsIndex (intensity a) p
      have hf (v : World) : (mark a v p j : Measure Mark) = (v j : Measure Mark) + Measure.dirac p := by
        simp only [mark,add,injectAt,j,update_self,hc]
      change (mark a ω p j : Measure Mark).restrict (level t)ᶜ A =
        (mark a (wipe t ω) p j : Measure Mark) A
      rw [hf,hf]
      by_cases hm : p ∈ A <;> simp [wipe,Measure.restrict_apply hA,he,hm,
        Measure.dirac_apply,indicator,level]
  · split <;> simp [wipe,mark,add,injectAt,Function.update_of_ne hi]

@[simp] lemma wipe_current (a ω p) : wipe p.1 (mark a ω p) = wipe p.1 ω := by simp [wipe_insert]

end StableHeat.Cloud
