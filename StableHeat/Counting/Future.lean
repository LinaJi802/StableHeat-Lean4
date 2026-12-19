import StableHeat.Counting.Gauge

/-! Conditional laws of the entire future random measure and independence of the past. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}

lemma indep_law {Ω : Type*} (M : MeasurableSpace Ω) [m : MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {X : Ω → E}
    (hx : Measurable X) :
    Indep M (MeasurableSpace.comap X inferInstance) P ↔
    ∀ A, MeasurableSet[M] A → (P.restrict A).map X = P A • P.map X := by
  rw [Indep_iff]
  constructor
  · intro h A ha
    ext B hb
    rw [Measure.map_apply hx hb,Measure.restrict_apply (hx hb),inter_comm,
      h A _ ha (MeasurableSpace.measurableSet_comap.mpr ⟨B,hb,rfl⟩),smul_apply,
      smul_eq_mul,Measure.map_apply hx hb]
  intro h A D ha hd
  obtain ⟨B,hb,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hd
  rw [inter_comm,← Measure.restrict_apply (hx hb),← Measure.map_apply hx hb,h A ha,
    smul_apply,smul_eq_mul,Measure.map_apply hx hb]

variable [IsProbabilityMeasure P]

lemma conditional_law (R : Noise a P ℱ) (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s] A) :
    (P.restrict A).map (later s ∘ R.N) = P A • (Cloud.base a).map (later s ∘ Cloud.N) := by
  let hfin : IsFiniteMeasure (P A • (Cloud.base a).map (later s ∘ Cloud.N)) := by
    constructor
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)
  refine determine (a := a) ?_
  rintro _ ⟨ι,hι,C,r,hc,_,rfl⟩
  obtain ⟨t,ht,hi⟩ := cells hc s
  have hf := slab_gauge hc hi r
  have hn := (later_meas s).comp (noise_meas R)
  have hz := (later_meas s).comp cloud_meas
  rw [integral_map hn.aemeasurable (product_meas hc r).aestronglyMeasurable,integral_smul_measure,integral_map hz.aemeasurable
    (product_meas hc r).aestronglyMeasurable]
  simp only [comp_apply]
  have he := Cloud.law_slab hf MeasurableSet.univ (ae_of_all _ fun _ _ _ => Iff.rfl)
  rw [setIntegral_univ,probReal_univ,one_mul] at he
  rw [integral_congr_ae (ae_restrict_of_ae (gauge_transform R hs hc r)),
    integral_congr_ae (cloud_transform hc s r),he,R.law hs ht hf A hA,smul_eq_mul,measureReal_def]

lemma noise_shared (R : Noise a P ℱ) : P.map R.N = shared a := by
  have he := conditional_law R le_rfl (MeasurableSet.univ : MeasurableSet[ℱ 0] univ)
  rw [Measure.restrict_univ,measure_univ,one_smul,Measure.map_congr (after_zero R.support),
    Measure.map_congr (after_zero (Cloud.support a))] at he
  exact he

theorem independent_future (R : Noise a P ℱ) (hs : 0 ≤ s) :
    Indep (ℱ s) (MeasurableSpace.comap (later s ∘ R.N) inferInstance) P := by
  rw [indep_law _ ((later_meas _).comp (noise_meas R))]
  intro A hA
  rw [conditional_law R hs hA,← Measure.map_map (later_meas _) (noise_meas R),
    noise_shared R,shared,Measure.map_map (later_meas _) cloud_meas]

def toRain (R : Noise a P ℱ) : Rain a P ℱ where
  N := R.N
  usual := R.usual
  complete := R.complete
  measurable := noise_meas R
  support := R.support
  adapted := fun ht _ hB hi => count_adapted R ht hB hi
  counts := (shared_ordinary (noise_meas R) (noise_shared R)).1
  disjoint := (shared_ordinary (noise_meas R) (noise_shared R)).2
  future := fun _ hs => independent_future R hs

end StableHeat.Counting

