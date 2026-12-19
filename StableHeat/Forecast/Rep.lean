import StableHeat.Forecast.Realize

/-! Countable determining tests also make the joint representation event measurable. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {X : Path Ω}


lemma state_equal {Y Z : Ω → State} (hy : Measurable Y) (hz : Measurable Z) :
    MeasurableSet {w | Y w = Z w} := by
  have he : {w | Y w = Z w} =
      ⋂ n : ℕ, ⋂ q : ℚ, {w | M (mesh n) q (Y w) = M (mesh n) q (Z w)} := by
    ext w
    simp only [mem_iInter,mem_ofPred_eq]
    exact ⟨fun h _ _ => by rw [h],identify⟩
  rw [he]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_eq_fun
    (Physical.mM hy measurable_const measurable_const)
    (Physical.mM hz measurable_const measurable_const)

lemma state_matches {Y : Ω → State} {m : Ω → Measure ℝ} (hy : Measurable Y) (hm : Measurable m) :
    MeasurableSet {w | (Y w : Measure ℝ) = m w} := by
  have he : {w | (Y w : Measure ℝ) = m w} =
      {w | m w univ < ∞} ∩ {w | Y w = Cut.trimState (m w)} := by
    ext w
    constructor
    · intro hw
      change (Y w : Measure ℝ) = m w at hw
      have hh : m w univ < ∞ := by rw [← hw]; exact measure_lt_top _ _
      exact ⟨hh,FiniteMeasure.toMeasure_injective (hw.trans (Cut.trimState_eq _ hh).symm)⟩
    · rintro ⟨hw,hh⟩
      change Y w = Cut.trimState (m w) at hh
      exact (congrArg (fun m : State => (m : Measure ℝ)) hh).trans (Cut.trimState_eq _ hw)
  rw [he]
  exact (measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp hm)
    measurable_const).inter (state_equal hy (Cut.mtrimState.comp hm))

lemma mdensity_measure {u : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry u)) :
    Measurable (fun w => volume.withDensity (fun x => ENNReal.ofReal (u w x))) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp_rw [withDensity_apply _ hA]
  exact Measurable.lintegral_prod_right (f := fun w x => ENNReal.ofReal (u w x)) hm.ennreal_ofReal

lemma all_rep {P : Measure Ω} [IsProbabilityMeasure P] {u : Density Ω} (hp : Predictable ℱ u)
    (hm : Measurable (fun z : Ω × ℝ => X z.2 z.1))
    (hr : ∀ t > 0, ∀ᵐ w ∂P, Represents (X t w) (u t w)) :
    ∀ᵐ z ∂P.prod (volume.restrict (Ioi (0:ℝ))),
      (X z.2 z.1 : Measure ℝ) = volume.withDensity fun x => ENNReal.ofReal (u z.2 z.1 x) := by
  have hu : Measurable (Function.uncurry (fun z : Ω × ℝ => u z.2 z.1)) :=
    hp.meas.comp (f := fun z : (Ω × ℝ) × ℝ => ((z.1.2,z.1.1),z.2))
      ((measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd)
  have he := state_matches hm (mdensity_measure hu)
  refine (Measure.ae_prod_iff_ae_ae he).mpr ((Measure.ae_ae_comm he).mpr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (hr t ht).mono fun _ hw => hw.rep

lemma Run.rep (R : Run a μ d) :
    ∀ᵐ z ∂(Q a).prod (volume.restrict (Ioi (0:ℝ))),
      (R.state z.2 z.1 : Measure ℝ) =
        volume.withDensity fun x => ENNReal.ofReal (R.field z.2 z.1 x) :=
  all_rep (X := R.state) R.field_pred R.state_joint (fun _ => R.state_rep)

end StableHeat.Joint
