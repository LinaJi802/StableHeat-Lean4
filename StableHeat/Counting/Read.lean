import StableHeat.Counting.Future

/-! Measurability of deterministic integration against random measures and adaptedness from the corresponding count condition. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}

def read (f : Mark → ℝ) (ν : Measure Mark) := ∫ p, f p ∂ν
lemma measurable_integrable (hm : Measurable f) :
    MeasurableSet {ν : Measure Mark | Integrable f ν} := by
  have he : {ν : Measure Mark | Integrable f ν} = {ν | (∫⁻ p, ‖f p‖ₑ ∂ν) < ∞} := by
    ext ν
    exact ⟨fun h => hasFiniteIntegral_iff_eNorm.mp h.2,
      fun h => ⟨hm.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr h⟩⟩
  rw [he]
  exact measurableSet_lt (Measure.measurable_lintegral hm.eNorm) measurable_const

lemma mread (hm : Measurable f) : Measurable (read f) := by
  let x := fun ν : Measure Mark => ∫⁻ p, ENNReal.ofReal (f p) ∂ν
  let y := fun ν : Measure Mark => ∫⁻ p, ENNReal.ofReal (-f p) ∂ν
  classical
  have he : read f = fun ν => if Integrable f ν then (x ν).toReal-(y ν).toReal else 0 := by
    funext ν
    split
    · exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (by assumption)
    exact integral_undef (by assumption)
  rw [he]
  exact Measurable.ite (measurable_integrable hm)
    ((Measure.measurable_lintegral hm.ennreal_ofReal).ennreal_toReal.sub
     (Measure.measurable_lintegral hm.neg.ennreal_ofReal).ennreal_toReal) measurable_const

lemma read_later (h : Slab a s t f) (ν) : read f (later s ν) = read f ν :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (s := after s)
    fun p hp => h.time p fun hq => hp hq.1

lemma Rain.adapted_raw (R : Rain a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t) (h : Slab a s t f) :
    Measurable[ℱ t] (raw R.N f) := by
  let D := {p : Mark | p.1 ∈ Ioc 0 t}
  have hd : MeasurableSet D := measurable_fst measurableSet_Ioc
  have hm : Measurable[ℱ t] (fun ω => (R.N ω).restrict D) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [Measure.restrict_apply hB]
    exact R.adapted (hs.trans ht) _ (hB.inter hd) fun _ hp => hp.2
  have he : raw R.N f = fun ω => read f ((R.N ω).restrict D) := by
    funext ω
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
      (μ := R.N ω) (f := f) (fun p hp => h.time p fun hq => hp ⟨hs.trans_lt hq.1,hq.2⟩)).symm
  rw [he]
  exact (mread h.meas).comp hm

lemma Rain.integrable [IsProbabilityMeasure P] (R : Rain a P ℱ) (h : Slab a s t f) :
    ∀ᵐ ω ∂P, Integrable f (R.N ω) := by
  rw [← ae_map_iff R.measurable.aemeasurable (p := fun ν => Integrable f ν)
      (measurable_integrable h.meas),R.shared_law,shared,
    ae_map_iff cloud_meas.aemeasurable (measurable_integrable h.meas)]
  exact (Cloud.raw_int _ h.meas h.integrable).1

end StableHeat.Counting

