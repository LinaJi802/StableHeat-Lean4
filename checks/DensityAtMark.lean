import checks.PredictableNull

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {τ : ℕ → Ω → ℝ} {n : ℕ} {w₀ : Ω}
open Joint Paper


lemma equality_at_marks (H : Segment N μ X u T) (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∀ᵐ w ∂P, ∀ p : Mark, p.1 ≤ T → N.N w {p} ≠ 0 →
      (preState X (p.1,w) : Measure ℝ) B =
        (volume.withDensity fun y => ENNReal.ofReal (u p.1 w y)) B := by
  let S := {q : ℝ × Ω | (preState X q : Measure ℝ) B =
        (volume.withDensity fun y => ENNReal.ofReal (u q.1 q.2 y)) B}
  have hs : MeasurableSet[pred ℱ] S := by
    let _ := pred ℱ
    apply measurableSet_eq_fun
    · exact (Measure.measurable_coe hB).comp (measurable_subtypeVal.comp
        (predictable_state H ha))
    · have hu : Measurable (fun q : (ℝ × Ω) × ℝ => u q.1.1 q.1.2 q.2) := H.predictable
      simp_rw [withDensity_apply _ hB]
      exact hu.ennreal_ofReal.lintegral_prod_right' (ν := volume.restrict B)
  refine held_at_marks hs ?_ N
  filter_upwards [pre_represents H hT] with w hw
  filter_upwards [hw] with t ht
  exact congrArg (fun m : Measure ℝ => m B) ht.rep

theorem represents_at_marks (H : Segment N μ X u T) (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ p : Mark, p.1 ≤ T → N.N w {p} ≠ 0 →
      Represents (Paper.prior X w p.1) (u p.1 w) := by
  have hr := ae_all_iff.mpr fun i : ℚ =>
    equality_at_marks H ha hT (B := Iio (i:ℝ)) measurableSet_Iio
  filter_upwards [H.cadlag,N.simple_marks,hr] with w hc hw he p ht hp
  rw [← pre_eq hc (hw.atom hp).1.1]
  exact ⟨H.predictable.space _ _,H.nonneg _ _,ext_rat fun i => he i _ ht hp⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.represents_at_marks

