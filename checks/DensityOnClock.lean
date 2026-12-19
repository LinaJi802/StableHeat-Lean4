import checks.SquareImpulse

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

lemma pred_below (ℱ : Filtration ℝ m) : pred ℱ ≤ inferInstanceAs (MeasurableSpace (ℝ × Ω)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨s,A,hA,rfl⟩
  exact measurableSet_Ioi.prod (ℱ.le s _ hA)

variable [IsProbabilityMeasure P]
lemma equality_at_time (H : Segment N μ X ξ T) (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∀ᵐ q ∂clock P 0 T,
      (preState X (q.2,q.1) : Measure ℝ) B =
        (volume.withDensity fun y => ENNReal.ofReal (ξ q.2 q.1 y)) B := by
  let S := {q : ℝ × Ω | (preState X q : Measure ℝ) B =
        (volume.withDensity fun y => ENNReal.ofReal (ξ q.1 q.2 y)) B}
  have hs : MeasurableSet[pred ℱ] S := by
    let _ := pred ℱ
    apply measurableSet_eq_fun
    · exact (Measure.measurable_coe hB).comp (measurable_subtypeVal.comp
        (predictable_state H ha))
    · have hu : Measurable (fun q : (ℝ × Ω) × ℝ => ξ q.1.1 q.1.2 q.2) := H.predictable
      simp_rw [withDensity_apply _ hB]
      exact hu.ennreal_ofReal.lintegral_prod_right' (ν := volume.restrict B)
  refine (Measure.ae_prod_iff_ae_ae (measurable_swap (pred_below ℱ _ hs))).mpr ?_
  filter_upwards [pre_represents H hT] with w hw
  filter_upwards [hw] with t ht
  exact congrArg (fun m : Measure ℝ => m B) ht.rep


lemma clock_represents (H : Segment N μ X ξ T) (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T) :
    ∀ᵐ q ∂clock P 0 T, Represents (preState X (q.2,q.1)) (ξ q.2 q.1) := by
  have hr := ae_all_iff.mpr fun i : ℚ =>
    equality_at_time H ha hT (B := Iio (i:ℝ)) measurableSet_Iio
  filter_upwards [hr] with q he
  exact ⟨H.predictable.space _ _,H.nonneg _ _,ext_rat fun i => he i⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.pred_below
#print axioms StableHeat.Growth.Sampling.Quadratic.clock_represents

