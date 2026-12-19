import checks.CodeDensity

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

open Classical

def asState (ν : Measure ℝ) : State :=
  ⟨if ν univ < ∞ then ν else 0,by
    split
    · exact ⟨by assumption⟩
    infer_instance⟩

lemma masState : Measurable asState :=
  Measurable.subtype_mk (Measurable.ite
    (measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const)
    measurable_id' measurable_const)

lemma mstate_eq {F : Ω → State} {G : Ω → Measure ℝ} (hf : Measurable F) (hg : Measurable G) :
    MeasurableSet {w | (F w : Measure ℝ) = G w} := by
  have he : {w | (F w : Measure ℝ) = G w} =
      {w | G w univ < ∞} ∩ {w | F w = asState (G w)} := by
    ext w
    simp only [mem_ofPred_eq,mem_inter_iff]
    constructor
    · intro h
      rw [←h]
      refine ⟨measure_lt_top _ _,Subtype.ext ?_⟩
      simp only [asState,ite_eq_left (measure_lt_top _ _)]
      rfl
    rintro ⟨h,h'⟩
    rw [h']
    simp only [asState,ite_eq_left h]
    rfl
  rw [he]
  exact (measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp hg)
    measurable_const).inter (measurableSet_eq_fun hf (masState.comp hg))

def slice (u : Density Ω) (p : Ω × ℝ) :=
  volume.withDensity fun y => ENNReal.ofReal (u p.2 p.1 y)

lemma mslice (hu : Predictable ℱ u) : Measurable (slice u) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp only [slice,withDensity_apply _ hS]
  exact (hu.meas.comp (f := fun p : (Ω × ℝ) × ℝ => ((p.1.2,p.1.1),p.2))
    ((measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd)).ennreal_ofReal.lintegral_prod_right'

def Represents (T : ℝ) (X : Path Ω) (u : Density Ω) (p : Ω × ℝ) :=
  p.2 ≤ T → (X p.2 p.1 : Measure ℝ) = slice u p

lemma mrepresents (T : ℝ) (hx : Measurable (fun p : Ω × ℝ => X p.2 p.1)) (hu : Predictable ℱ u) :
    MeasurableSet {p | Represents T X u p} := by
  simp only [Represents,imp_iff_not_or,Set.ofPred_or]
  exact (measurableSet_le measurable_snd measurable_const).compl.union (mstate_eq hx (mslice hu))

end StableHeat.Restart

#print axioms StableHeat.Restart.mstate_eq
#print axioms StableHeat.Restart.mslice
#print axioms StableHeat.Restart.mrepresents

